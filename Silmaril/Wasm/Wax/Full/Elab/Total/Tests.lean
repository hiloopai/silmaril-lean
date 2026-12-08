module

import Silmaril.Wasm.Wax.Full.Elab.Total.Defs
import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Elab.Total.Defs
meta import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Parse.Defs

/-! # Executable regression tests: the dispatcher without a nesting cap

These `#guard`s run in the interpreter. They are executable evidence on samples only, not proofs.

* **Fuel independence on real programs.** Every function of a few parsed modules (the
  handlers lane's `on`/`resume`/`switch`, `try`/`catch` arms, labelled blocks and loops,
  `while`, `br_table`, statement-level `#[if]` annotations, compound assignment, calls, and
  rejected bodies) is elaborated as `elabFuncWith` does, with the dispatcher's hooks at a
  fixed fuel `k ∈ {0, 1, 2, 3, 5}`. Fuel this small runs out at almost every nesting level, so
  `elabAt` keeps continuing at its syntax-derived budget. Each result, a typed body and store
  or the exact diagnostic, is compared with production `elabFuncWith` (`sameAll`). The harness at
  production hooks reproduces `elabFuncWith` exactly (`harnessExact`), and most functions
  elaborate successfully, so the comparison is not between two errors.
* **No cap.** On a chain of 300 nested additions, the fuel loop at fuel 50 reports
  `instructions nested too deeply`, while `elabAt` at the same fuel gives the production result.
* **Budget.** `nestDepth` and `elabBudget` on small terms.

Trees deeper than `dispatchFuel` are covered by the kernel-checked
`OpTreeElabEntry.elabWith_shaped`, not executed here. -/

namespace Silmaril.Wasm.Wax.Full.Elab.TotalTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

def cfg : Config := configWith [] true

/-- `elabFuncWith`, with the body's hooks at fuel `k` (`none`: production `mkHooks`). -/
def elabFuncAt (k : Option Nat) (params : List (Option Ident × ValType))
    (results : List ValType) (body : List (Instr Loc)) (loc : Loc) (label : Option Label) :
    ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
  let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  modify fun s => { s with returns := rets.toArray }
  let single ← match results with
    | [r] => some <$> resolveValType loc r
    | _ => pure none
  let h := match k with
    | some k => hooksOf cfg (elabAt cfg k) (elabCheckedAt cfg k)
    | none => mkHooks cfg
  let ((body', stack, reach), _) ← withLabel (label.map (·.desc)) (some rets.toArray) do
    h.elabSeqAt single body
  finishFunc cfg loc results rets.toArray body' stack reach

def showRun (r : Except Diag (List TypedInstr × Store)) : String :=
  match r with
  | .ok (b, st) => s!"ok {reprStr b} {st.nodes.size} {reprStr st.nodes.toList}"
  | .error d => s!"error {reprStr d}"

/-- The functions of a module, with their parameters, results, body and label. -/
def funcs (src : String) :
    List (List (Option Ident × ValType) × List ValType × List (Instr Loc) × Loc × Option Label) :=
  match parseString src with
  | .error _ => []
  | .ok m => m.filterMap fun f => match f.desc with
    | .func _ _ (some sg) (label, body) _ =>
      some (sg.params.map (·.desc), sg.results, body, f.loc, label)
    | _ => none

def envOf (src : String) : ModuleEnv :=
  match parseString src with
  | .error _ => {}
  | .ok m => match Lower.collectEnv m with
    | .ok (_, e) => e
    | .error _ => {}

/-- Results per function at fuel `k` (`none`: production). -/
def runs (src : String) (k : Option Nat) : List String :=
  (funcs src).map fun (ps, rs, b, loc, lab) =>
    showRun (Elab.run (envOf src) (elabFuncAt k ps rs b loc lab))

def production (src : String) : List String :=
  (funcs src).map fun (ps, rs, b, loc, lab) =>
    showRun (Elab.run (envOf src) (elabFuncWith cfg ps rs b loc lab))

def sameAll (src : String) : Bool :=
  let p := production src
  [0, 1, 2, 3, 5].all fun k => runs src (some k) == p

def harnessExact (src : String) : Bool := runs src none == production src

def okCount (src : String) : Nat := (production src).countP (·.startsWith "ok")
def errCount (src : String) : Nat := (production src).countP (·.startsWith "error")

def handlers : String := "type ft0 = fn() -> i32;
type k0 = cont ft0;
type ft1 = fn(i32) -> i32;
type k1 = cont ft1;
rec {
  type fsw = fn(&k2) -> i32;
  type k2 = cont fsw;
}
tag yield(i32) -> i32;
tag myexn(i32);
tag e0();
tag sw() -> i32;
fn t_suspend(x: i32) -> i32 { suspend yield(x); }
fn t_new(f: &ft1) -> &k1 { k1::new(f); }
fn t_bind(c: &k1) -> &k0 { k0::bind(7, c); }
fn t_resume(c: &k0) -> i32 { c.resume(); }
fn t_resume_throw(c: &k0) -> i32 { c.resume_throw(myexn(8)); }
fn t_on(c: &k0) -> (i32, &k1) {
  'h: do () -> (i32, &k1) { c.resume() on [yield -> 'h, sw -> switch]; throw e0(); }
}
fn t_switch(c: &k2) -> &k2 { c.switch(tag: sw); }
fn t_throw(x: i32) { throw myexn(x); }
fn t_try(x: i32) -> i32 {
  'h: do i32 { try { throw myexn(x); } catch [myexn -> 'h]; 0; }
}
fn t_try_all(x: i32) -> i32 {
  'h: do { try i32 { x; } catch [e0 -> 'h, _ -> 'h]; throw e0(); }
  1;
}
fn t_bad_resume(c: &k1) -> i32 { c.resume(); }
fn t_bad_tag(x: i32) { throw nosuch(x); }
"

def control : String := "fn sum(n: i32) -> i32 {
  let acc: i32 = 0;
  let i: i32 = 0;
  'outer: loop {
    if i >=s n { br 'outer; }
    'inner: do {
      if (i & 1) == 0 { br 'inner; }
      acc += i * ((i + 1) * (i + 2));
    }
    i += 1;
  }
  acc;
}
fn pick(k: i32, a: i64, b: i64) -> i64 {
  'b: do i64 {
    'a: do {
      br_table ['a, else 'b] k;
    }
    a + b;
  }
}
fn nested(x: i32) -> i32 {
  if x >s 0 { if x >s 1 { if x >s 2 { if x >s 3 { x - 4; } else { 3; } } else { 2; } } else { 1; } }
  else { 0; }
}
fn calls(x: i32) -> i32 { nested(sum(x)) + nested(nested(x)); }
fn whiles(n: i32) -> i32 {
  let r: i32 = 1;
  let i: i32 = 0;
  while i <s n : (i += 1) { r *= 2; }
  r;
}
fn annotated(x: i32) -> i32 {
  let r: i32;
  #[if(portable_int)]
  { r = x + 1; }
  #[else]
  { r = x - 1; }
  r;
}
fn bad_branch(x: i32) -> i32 { if x { 1; } else { 2.0; } }
fn bad_label(x: i32) -> i32 { br 'nowhere; }
fn bad_local() -> i32 { y + 1; }
"

#guard (funcs handlers).length == 12
#guard (funcs control).length == 9
#guard harnessExact handlers
#guard harnessExact control
#guard sameAll handlers
#guard sameAll control
#guard okCount handlers == 10 && errCount handlers == 2
#guard okCount control == 5 && errCount control == 4

/-! ## No cap: a chain of nested additions, deeper than the fuel -/

def l : Loc := ⟨0, 0⟩
def ex (d : InstrDesc Loc) : Instr Loc := .mk d l {}

/-- `((1 + 1) + 1) + …`, `n` levels of `+`. -/
def chain : Nat → Instr Loc
  | 0 => ex (.int "1")
  | n + 1 => ex (.binOp ⟨.add, l⟩ (chain n) (ex (.int "1")))

def runI (m : ElabM TypedInstr) : String :=
  match Elab.run {} m with
  | .ok (i, st) => s!"ok {reprStr i} {st.nodes.size}"
  | .error d => s!"error {d.message}"

#guard nestDepth (chain 300) == 301
#guard elabBudget (chain 300) == 1206
#guard runI (elabFuel cfg 50 (chain 300)) == "error elaboration: instructions nested too deeply"
#guard (runI (elabWith cfg (chain 300))).startsWith "ok"
#guard runI (elabAt cfg 50 (chain 300)) == runI (elabWith cfg (chain 300))
#guard runI (elabAt cfg 0 (chain 300)) == runI (elabWith cfg (chain 300))
#guard runI (elabCheckedAt cfg 7 ⟨.i32, none⟩ (chain 300)) ==
  runI (elabCheckedWith cfg ⟨.i32, none⟩ (chain 300))

/-! ## Budget on small terms -/

#guard nestDepth (ex .nop) == 1
#guard elabBudget (ex .nop) == 6
#guard nestDepth (ex (.block none ⟨[], []⟩ ⟨[ex .nop, ex (.sequence [ex .nop, chain 2])], l⟩)) == 5

end

end Silmaril.Wasm.Wax.Full.Elab.TotalTests
