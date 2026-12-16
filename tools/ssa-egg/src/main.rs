//! Bounded, untrusted search over three fixed pure SSA obligations.
use egg::{
    define_language, rewrite as rw, AstSize, Extractor, FlatTerm, Id, RecExpr, Runner,
    SimpleScheduler, StopReason,
};
use serde_json::{json, Value};
use std::time::Duration;

define_language! {
    enum Op {
        "x" = X,
        "y" = Y,
        "0" = Zero,
        "f" = F(Id),
        "mix" = Mix([Id; 2]),
        "+" = Add([Id; 2]),
        "^" = Xor([Id; 2]),
    }
}

type Flat = FlatTerm<Op>;

#[derive(Default)]
struct Dag {
    nodes: Vec<Value>,
    steps: Vec<Value>,
}

// Both tables use array positions as stable, zero-based IDs.
fn intern(table: &mut Vec<Value>, value: Value, limit: usize) -> usize {
    if let Some(id) = table.iter().position(|v| *v == value) {
        return id;
    }
    assert!(table.len() < limit);
    table.push(value);
    table.len() - 1
}

impl Dag {
    fn node(&mut self, t: &Flat) -> usize {
        let args: Vec<_> = t.children.iter().map(|child| self.node(child)).collect();
        let node = match t.node {
            Op::X => json!({"input":{"slot":0}}),
            Op::Y => json!({"input":{"slot":1}}),
            Op::Zero => json!("zero"),
            Op::F(_) => json!({"unary":{"slot":0,"arg":args[0]}}),
            Op::Mix(_) => json!({"binary":{"slot":0,"left":args[0],"right":args[1]}}),
            Op::Add(_) => json!({"add":{"left":args[0],"right":args[1]}}),
            Op::Xor(_) => json!({"xor":{"left":args[0],"right":args[1]}}),
        };
        intern(&mut self.nodes, node, 64)
    }

    fn step(&mut self, lhs: usize, rhs: usize, reverse: bool, reason: Value) -> usize {
        intern(
            &mut self.steps,
            json!({"lhs":lhs,"rhs":rhs,"reverse":reverse,"reason":reason}),
            128,
        )
    }

    // Read the annotation on the *next* term. Lift each change through
    // the enclosing operators, retaining proofs of unchanged operands.
    fn change(&mut self, before: &Flat, after: &Flat) -> usize {
        let lhs = self.node(before);
        let rhs = self.node(after);
        let reverse = after.backward_rule.is_some();
        let reason = if let Some(rule) = after.forward_rule.or(after.backward_rule) {
            let pattern = if reverse { after } else { before };
            match rule.as_str() {
                "input-equality" => json!({"premise":{"id":0}}),
                name => {
                    let lemma = match name {
                        "xor-self" => "BitVec.xor_self",
                        "add-zero" => "BitVec.add_zero",
                        _ => panic!("unknown egg rule"),
                    };
                    let x = self.node(&pattern.children[0]);
                    json!({"law":{"rule":name,"lemma":lemma,"x":x}})
                }
            }
        } else if lhs == rhs {
            json!("refl")
        } else {
            assert_eq!(before.children.len(), after.children.len());
            let children: Vec<_> = before
                .children
                .iter()
                .zip(&after.children)
                .map(|(a, b)| self.change(a, b))
                .collect();
            json!({"cong":{"children":children}})
        };
        self.step(lhs, rhs, reverse, reason)
    }

    fn chain(&mut self, flat: &[Flat]) {
        assert!(!flat.is_empty() && flat.len() <= 32);
        let lhs = self.node(&flat[0]);
        let mut root = None;
        for pair in flat.windows(2) {
            let second = self.change(&pair[0], &pair[1]);
            let rhs = self.node(&pair[1]);
            root = Some(match root {
                None => second,
                Some(first) => self.step(
                    lhs,
                    rhs,
                    false,
                    json!({"trans":{"first":first,"second":second}}),
                ),
            });
        }
        let last = root.unwrap_or_else(|| self.step(lhs, lhs, false, json!("refl")));
        assert_eq!(last + 1, self.steps.len());
    }
}

fn search(start: &str, target: Option<&str>, premise: bool) -> Value {
    let left: RecExpr<Op> = start.parse().unwrap();
    let mut rules = vec![
        rw!("xor-self"; "(^ ?x ?x)" => "0"),
        rw!("add-zero"; "(+ ?x 0)" => "?x"),
    ];
    if premise {
        rules.push(rw!("input-equality"; "x" => "y"));
    }
    let mut runner = Runner::<Op, ()>::default()
        .with_explanations_enabled()
        .with_scheduler(SimpleScheduler)
        .with_iter_limit(8)
        .with_node_limit(128)
        .with_time_limit(Duration::from_secs(2))
        .with_expr(&left);
    let right = target.map(|s| s.parse::<RecExpr<Op>>().unwrap());
    if let Some(t) = &right {
        runner = runner.with_expr(t);
    }
    let mut runner = runner.run(&rules);
    assert!(matches!(runner.stop_reason, Some(StopReason::Saturated)));
    let right = right.unwrap_or_else(|| {
        Extractor::new(&runner.egraph, AstSize)
            .find_best(runner.roots[0])
            .1
    });
    let hit =
        runner.egraph.lookup_expr(&left).unwrap() == runner.egraph.lookup_expr(&right).unwrap();
    let mut dag = Dag::default();
    let (lhs, rhs) = if hit {
        let mut proof = runner.explain_equivalence(&left, &right);
        let flat = proof.make_flat_explanation();
        dag.chain(flat);
        (dag.node(&flat[0]), dag.node(flat.last().unwrap()))
    } else {
        // Obtain the term shapes without manufacturing an equality edge.
        let mut endpoint = |expr| {
            let mut identity = runner.explain_equivalence(expr, expr);
            dag.node(&identity.make_flat_explanation()[0])
        };
        (endpoint(&left), endpoint(&right))
    };
    let mut premises = Vec::new();
    if premise {
        let x = intern(&mut dag.nodes, json!({"input":{"slot":0}}), 64);
        let y = intern(&mut dag.nodes, json!({"input":{"slot":1}}), 64);
        premises.push(json!({"lhs":x,"rhs":y}));
    }
    let applications: usize = runner
        .iterations
        .iter()
        .flat_map(|it| it.applied.values())
        .sum();
    json!({
        "format":"silmaril.ssa.pure-eq.v1",
        "search":{"attempts":1,"hits":usize::from(hit),"iterations":runner.iterations.len(),
            "ruleSearches":runner.iterations.len()*rules.len(),"applications":applications},
        "certificate":{
            "signature":{"width":8,"inputs":["x","y"],"unary":["f"],"binary":["mix"]},
            "nodes":dag.nodes,"premises":premises,"lhs":lhs,"rhs":rhs,"steps":dag.steps
        }
    })
}

fn example(name: &str) -> Value {
    match name {
        "optimize" => search("(mix (f (+ x (^ y y))) (f (+ x (^ y y))))", None, false),
        "congruence" => search("(f y)", Some("(f x)"), true),
        "open" => search("(f y)", Some("(f x)"), false),
        _ => panic!("expected optimize, congruence or open"),
    }
}

fn main() {
    let name = std::env::args().nth(1).expect("missing example name");
    println!("{}", serde_json::to_string_pretty(&example(&name)).unwrap());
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
        let printed = serde_json::to_string_pretty(&example(name)).unwrap();
        assert_eq!(printed + "\n", expected, "{name}");
    }
}
