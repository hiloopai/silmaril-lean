module

public import Silmaril.Cerberus.Bmc.Cat.Program.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Cat.Cached

-- Keep the materialized rows outside the query closure. In this toolchain
-- the ordinary function-returning tabulate is compiled with the query
-- arguments, so nested applications can rebuild the rows at every lookup.
@[noinline] def freeze {n : Nat} (r : Matrix n) : Matrix n × Unit :=
  let rows := Vector.ofFn (fun a => Vector.ofFn (r a))
  (fun a b => rows[a.val][b.val], ())

def close {n : Nat} (r : Matrix n) : List (Fin n) → Matrix n × Unit
  | [] => freeze r
  | k :: ks => freeze ((close r ks).1.through k)

def expr {n : Nat} (η : Env n) (e : Expr (Matrix n)) : Matrix n × Unit :=
  match e with
  | .simple s => freeze ((s.eval η id).guard η.active)
  | .plus s => close ((s.eval η id).guard η.active) (vertices n)
  | .star s =>
    let p := (close ((s.eval η id).guard η.active) (vertices n)).1
    freeze (fun a b => (η.active a && decide (a = b)) || p a b)

def binding {n : Nat} (η : Env n) (e : Expr (Matrix n)) : Matrix n × Unit :=
  let ((hd, tl), body) := e.prepare
  let raw := (expr η body).1
  freeze fun a b => hd.eval η a && tl.eval η b && raw a b

def check {n : Nat} (η : Env n) (k : CheckKind) (e : SimpleExpr (Matrix n)) : Bool :=
  let r := (freeze ((e.eval η id).guard η.active)).1
  match k with
  | .acyclic => let p := (close r (vertices n)).1; (vertices n).all fun i => !(p i i)
  | k => k.test r

def extend {n : Nat} (η : Env n) (bs : Bindings n) (b : Binding) : Except Error (Bindings n) := do
  if b.name == .ordinary "__bmc_hb" then throw .reservedName
  if (bs.lookup b.name).isSome then throw (.duplicateBinding b.name)
  let body ← b.body.resolve bs
  let snapshot := binding η body
  return (b.name, snapshot.1) :: bs

/-- Materialize the named matrices in source order using the same resolver. -/
def evalBindings {n : Nat} (η : Env n) (p : Program) : Except Error (Bindings n) := do
  let bs ← p.bindings.foldlM (extend η) []
  if (bs.lookup .hb).isNone then throw .missingHb
  return bs

/-- Same ordered ordinary checks (including errors), with eagerly cached matrices. -/
def evalChecks {n : Nat} (η : Env n) (p : Program) : Except Error (List Bool) := do
  let bs ← evalBindings η p
  p.constraints.mapM fun c => c.checkWith bs (check η)

/-- Reuse the existing report assembly, including UB observations, named
outputs and `hb`. Only matrix evaluation is refined. -/
def run {n : Nat} (η : Env n) (p : Program) : Except Error (Report n) := do
  let bs ← evalBindings η p
  p.reportWith η bs (check η)

end Silmaril.Cerberus.Bmc.Cat.Cached
