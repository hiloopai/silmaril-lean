//! Bounded, untrusted search for pure SSA equalities.
mod request;

use egg::{
    define_language, rewrite as rw, AstSize, Extractor, FlatTerm, Id, Language, Pattern, RecExpr,
    Rewrite, Runner, SimpleScheduler, StopReason, TreeTerm,
};
use serde_json::{json, Value};
use std::time::Duration;

define_language! {
    enum Op {
        "zero" = Zero,
        "+" = Add([Id; 2]),
        "^" = Xor([Id; 2]),
        Input(u8),
        Unary(u8, Id),
        Binary(u8, [Id; 2]),
    }
}

type Flat = FlatTerm<Op>;
type Result<T> = std::result::Result<T, &'static str>;

#[derive(Default)]
struct Dag {
    nodes: Vec<Value>,
    steps: Vec<Value>,
}

// Both tables use array positions as stable, zero-based IDs.
fn intern(table: &mut Vec<Value>, value: Value, limit: usize) -> Result<usize> {
    if let Some(id) = table.iter().position(|v| *v == value) {
        return Ok(id);
    }
    if table.len() >= limit {
        return Err("certificate table limit exceeded");
    }
    table.push(value);
    Ok(table.len() - 1)
}

impl Dag {
    fn insert(&mut self, op: &Op, args: &[usize]) -> Result<usize> {
        let node = match op {
            Op::Input(i) => json!({"input":{"slot":i}}),
            Op::Zero => json!("zero"),
            Op::Unary(i, _) => json!({"unary":{"slot":i,"arg":args[0]}}),
            Op::Binary(i, _) => json!({"binary":{"slot":i,"left":args[0],"right":args[1]}}),
            Op::Add(_) => json!({"add":{"left":args[0],"right":args[1]}}),
            Op::Xor(_) => json!({"xor":{"left":args[0],"right":args[1]}}),
        };
        intern(&mut self.nodes, node, 64)
    }

    fn endpoint(&mut self, expr: &RecExpr<Op>) -> Result<usize> {
        let mut ids = vec![];
        for op in expr {
            let args: Vec<_> = op.children().iter().map(|i| ids[usize::from(*i)]).collect();
            ids.push(self.insert(op, &args)?);
        }
        ids.last().copied().ok_or("missing endpoint")
    }

    fn node(&mut self, t: &Flat) -> Result<usize> {
        let args = t
            .children
            .iter()
            .map(|child| self.node(child))
            .collect::<Result<Vec<_>>>()?;
        self.insert(&t.node, &args)
    }

    fn step(&mut self, lhs: usize, rhs: usize, reverse: bool, reason: Value) -> Result<usize> {
        intern(
            &mut self.steps,
            json!({"lhs":lhs,"rhs":rhs,"reverse":reverse,"reason":reason}),
            128,
        )
    }

    // Read the annotation on the *next* term. Lift each change through
    // the enclosing operators, retaining proofs of unchanged operands.
    fn change(&mut self, before: &Flat, after: &Flat) -> Result<usize> {
        let lhs = self.node(before)?;
        let rhs = self.node(after)?;
        let reverse = after.backward_rule.is_some();
        let reason = if let Some(rule) = after.forward_rule.or(after.backward_rule) {
            let name = rule.as_str();
            if let Some(id) = name.strip_prefix("premise-") {
                let id: usize = id.parse().map_err(|_| "unknown premise ID")?;
                json!({"premise":{"id":id}})
            } else {
                let lemma = match name {
                    "xor-self" => "BitVec.xor_self",
                    "add-zero" => "BitVec.add_zero",
                    _ => return Err("unknown egg rule"),
                };
                let pattern = if reverse { after } else { before };
                let x = self.node(pattern.children.first().ok_or("missing law argument")?)?;
                json!({"law":{"rule":name,"lemma":lemma,"x":x}})
            }
        } else if lhs == rhs {
            json!("refl")
        } else {
            if !before.node.matches(&after.node) {
                return Err("mismatched congruence");
            }
            let children = before
                .children
                .iter()
                .zip(&after.children)
                .map(|(a, b)| self.change(a, b))
                .collect::<Result<Vec<_>>>()?;
            json!({"cong":{"children":children}})
        };
        self.step(lhs, rhs, reverse, reason)
    }

    fn chain(&mut self, flat: &[Flat]) -> Result<()> {
        if flat.is_empty() || flat.len() > 32 {
            return Err("unsupported explanation length");
        }
        let lhs = self.node(&flat[0])?;
        let mut root = None;
        for pair in flat.windows(2) {
            let second = self.change(&pair[0], &pair[1])?;
            let rhs = self.node(&pair[1])?;
            root = Some(match root {
                None => second,
                Some(first) => self.step(
                    lhs,
                    rhs,
                    false,
                    json!({"trans":{"first":first,"second":second}}),
                )?,
            });
        }
        if root.is_none() {
            self.step(lhs, lhs, false, json!("refl"))?;
        }
        Ok(())
    }
}

// Count occurrences, including repeated uses of shared children, *before*
// asking egg to expand its explanation into a sequence of full trees.
fn budget(t: &TreeTerm<Op>, remaining: &mut usize) -> Result<()> {
    *remaining = remaining.checked_sub(1).ok_or("explanation too large")?;
    for child in t.child_proofs.iter().flatten() {
        budget(child, remaining)?;
    }
    Ok(())
}

fn search(
    signature: Value,
    left: RecExpr<Op>,
    target: Option<RecExpr<Op>>,
    pairs: &[(u8, u8)],
    mut dag: Dag,
) -> Result<Value> {
    let mut rules = vec![
        rw!("xor-self"; "(^ ?x ?x)" => "zero"),
        rw!("add-zero"; "(+ ?x zero)" => "?x"),
    ];
    let mut runner = Runner::<Op, ()>::default()
        .with_explanations_enabled()
        .with_scheduler(SimpleScheduler)
        .with_iter_limit(8)
        .with_node_limit(128)
        .with_time_limit(Duration::from_secs(2))
        .with_expr(&left);
    if let Some(t) = &target {
        runner = runner.with_expr(t);
    }
    for (id, &(a, b)) in pairs.iter().enumerate() {
        // Only ground slot equalities. Labels never enter egg's parser.
        let a = RecExpr::from(vec![Op::Input(a)]);
        let b = RecExpr::from(vec![Op::Input(b)]);
        runner = runner.with_expr(&a).with_expr(&b);
        rules.push(
            Rewrite::new(format!("premise-{id}"), Pattern::from(a), Pattern::from(b))
                .map_err(|_| "invalid ground equality")?,
        );
    }
    let mut runner = runner.run(&rules);
    if !matches!(runner.stop_reason, Some(StopReason::Saturated)) {
        return Err("search limit reached");
    }
    let right = target.unwrap_or_else(|| {
        Extractor::new(&runner.egraph, AstSize)
            .find_best(runner.roots[0])
            .1
    });
    let class = |t: &RecExpr<Op>| runner.egraph.lookup_expr(t).ok_or("missing endpoint");
    let hit = class(&left)? == class(&right)?;
    if hit {
        let mut proof = runner.explain_equivalence(&left, &right);
        let mut remaining = 128;
        for t in &proof.explanation_trees {
            budget(t, &mut remaining)?;
        }
        dag.chain(proof.make_flat_explanation())?;
    }
    // Use the original terms even on a miss. Never use an arbitrary class member.
    let lhs = dag.endpoint(&left)?;
    let rhs = dag.endpoint(&right)?;
    if hit
        && !dag
            .steps
            .last()
            .is_some_and(|p| p["lhs"] == lhs && p["rhs"] == rhs)
    {
        return Err("disconnected explanation");
    }
    let mut premises = Vec::new();
    for &(a, b) in pairs {
        let x = dag.insert(&Op::Input(a), &[])?;
        let y = dag.insert(&Op::Input(b), &[])?;
        premises.push(json!({"lhs":x,"rhs":y}));
    }
    let applications: usize = runner
        .iterations
        .iter()
        .flat_map(|it| it.applied.values())
        .sum();
    Ok(json!({
        "format":"silmaril.ssa.pure-eq.v1",
        "search":{"attempts":1,"hits":usize::from(hit),"iterations":runner.iterations.len(),
            "ruleSearches":runner.iterations.len()*rules.len(),"applications":applications},
        "certificate":{
            "signature":signature,"nodes":dag.nodes,"premises":premises,
            "lhs":lhs,"rhs":rhs,"steps":dag.steps
        }
    }))
}

fn example(name: &str) -> Result<Value> {
    let signature = json!({"width":8,"inputs":["x","y"],"unary":["f"],"binary":["mix"]});
    let f = |slot| RecExpr::from(vec![Op::Input(slot), Op::Unary(0, 0.into())]);
    let (left, right, premises): (_, _, &[(u8, u8)]) = match name {
        "optimize" => {
            let mut e = RecExpr::default();
            let x = e.add(Op::Input(0));
            let y = e.add(Op::Input(1));
            let zero = e.add(Op::Xor([y, y]));
            let sum = e.add(Op::Add([x, zero]));
            let a = e.add(Op::Unary(0, sum));
            e.add(Op::Binary(0, [a, a]));
            (e, None, &[])
        }
        "congruence" => (f(1), Some(f(0)), &[(0, 1)]),
        "open" => (f(1), Some(f(0)), &[]),
        _ => return Err("expected optimize, congruence or open"),
    };
    search(signature, left, right, premises, Dag::default())
}

fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1);
    let mode = args
        .next()
        .ok_or("expected request, optimize, congruence or open")?;
    if args.next().is_some() {
        return Err("expected a single mode argument");
    }
    let doc = match mode.to_str() {
        Some("request") => request::read(std::io::stdin().lock())?,
        Some(name) => example(name)?,
        None => return Err("invalid mode"),
    };
    let printed = serde_json::to_string_pretty(&doc).map_err(|_| "cannot encode certificate")?;
    if printed.len() >= 65536 {
        return Err("document too large");
    }
    println!("{printed}");
    Ok(())
}

#[test]
fn reproduces_public_fixtures() {
    for (name, expected) in [
        (
            "optimize",
            include_str!("../../../examples/ssa/pure-eq/optimize.json"),
        ),
        (
            "congruence",
            include_str!("../../../examples/ssa/pure-eq/congruence.json"),
        ),
        (
            "open",
            include_str!("../../../examples/ssa/pure-eq/open.json"),
        ),
    ] {
        let printed = serde_json::to_string_pretty(&example(name).unwrap()).unwrap();
        assert_eq!(printed + "\n", expected, "{name}");
    }
}
