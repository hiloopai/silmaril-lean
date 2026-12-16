//! Read one bounded, closed-vocabulary request. Array positions bind SSA values.
use super::{search, Dag, Op, Result};
use egg::{Id, Language, RecExpr};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::HashSet, io::Read};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Signature {
    width: u8,
    inputs: Vec<String>,
    unary: Vec<String>,
    binary: Vec<String>,
}

impl Signature {
    fn validate(&self) -> Result<()> {
        if !(1..=64).contains(&self.width) {
            return Err("width must be between 1 and 64");
        }
        let mut names = HashSet::new();
        for name in self.inputs.iter().chain(&self.unary).chain(&self.binary) {
            if !(1..=32).contains(&name.len())
                || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                || !names.insert(name)
                || names.len() > 16
            {
                return Err("invalid, duplicate or excessive binding names");
            }
        }
        Ok(())
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields, rename_all = "lowercase")]
enum Node {
    Input { slot: u8 },
    Zero,
    Unary { slot: u8, arg: u8 },
    Binary { slot: u8, left: u8, right: u8 },
    Add { left: u8, right: u8 },
    Xor { left: u8, right: u8 },
}

impl Node {
    fn operator(&self, s: &Signature) -> Result<Op> {
        let id = |n: u8| Id::from(n as usize);
        Ok(match *self {
            Self::Input { slot } if (slot as usize) < s.inputs.len() => Op::Input(slot),
            Self::Zero => Op::Zero,
            Self::Unary { slot, arg } if (slot as usize) < s.unary.len() => {
                Op::Unary(slot, id(arg))
            }
            Self::Binary { slot, left, right } if (slot as usize) < s.binary.len() => {
                Op::Binary(slot, [id(left), id(right)])
            }
            Self::Add { left, right } => Op::Add([id(left), id(right)]),
            Self::Xor { left, right } => Op::Xor([id(left), id(right)]),
            _ => return Err("unbound slot"),
        })
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Pair {
    lhs: usize,
    rhs: usize,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Request {
    format: String,
    signature: Signature,
    nodes: Vec<Node>,
    premises: Vec<Pair>,
    lhs: usize,
    rhs: usize,
}

impl Request {
    fn run(self) -> Result<Value> {
        if self.format != "silmaril.ssa.pure-eq.request.v1" {
            return Err("unsupported request format");
        }
        self.signature.validate()?;
        if !(1..=32).contains(&self.nodes.len()) || self.premises.len() > 4 {
            return Err("expected 1 to 32 nodes and at most 4 premises");
        }
        let mut ops = Vec::new();
        let mut sizes = Vec::new();
        let mut dag = Dag::default();
        for node in &self.nodes {
            let op = node.operator(&self.signature)?;
            let mut size = 1usize;
            for &child in op.children() {
                size += sizes
                    .get(usize::from(child))
                    .ok_or("operand must precede its use")?;
            }
            if size > 32 || ops.contains(&op) {
                return Err("oversized or duplicate term");
            }
            sizes.push(size);
            ops.push(op);
            // Preserve the whole validated input prefix and its node IDs.
            dag.nodes.push(json!(node));
        }
        let input = |i: usize| match ops.get(i) {
            Some(Op::Input(slot)) => Ok(*slot),
            _ => Err("premises must refer to input nodes"),
        };
        let mut pairs = vec![];
        for p in &self.premises {
            let (a, b) = (input(p.lhs)?, input(p.rhs)?);
            if a == b || pairs.contains(&(a, b)) || pairs.contains(&(b, a)) {
                return Err("redundant premise");
            }
            pairs.push((a, b));
        }
        let expr = |root: usize| -> Result<RecExpr<Op>> {
            let top = ops.get(root).ok_or("output out of range")?;
            Ok(top.build_recexpr(|i| ops[usize::from(i)].clone()))
        };
        let doc = search(
            json!(self.signature),
            expr(self.lhs)?,
            Some(expr(self.rhs)?),
            &pairs,
            dag,
        )?;
        let c = &doc["certificate"];
        if c["lhs"] != self.lhs || c["rhs"] != self.rhs || c["premises"] != json!(self.premises) {
            return Err("export did not preserve request IDs");
        }
        Ok(doc)
    }
}

pub(super) fn read(reader: impl Read) -> Result<Value> {
    const LIMIT: usize = 16_384;
    let mut data = Vec::new();
    reader
        .take((LIMIT + 1) as u64)
        .read_to_end(&mut data)
        .map_err(|_| "read failed")?;
    if data.len() > LIMIT {
        return Err("request too large");
    }
    // Typed deserialization rejects duplicate fields. The comparison also
    // rejects positional arrays where serde would accept them as structs.
    let req: Request = serde_json::from_slice(&data).map_err(|_| "invalid request JSON")?;
    let wire: Value = serde_json::from_slice(&data).map_err(|_| "invalid JSON")?;
    if json!(req) != wire {
        return Err("unexpected request shape");
    }
    req.run()
}
