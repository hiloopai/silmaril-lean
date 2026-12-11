module

public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Machine.Thms

/-! # Validate machine substitution with the dictionary instances it actually uses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution
open Core Elaboration Machine

abbrev Table : Ty 0 := Library.Collections.mapTy .nat V
abbrev Opt : Ty 0 := Indreln.Source.Adapter.maybeTy V
abbrev OpTy (a : Ty 0) := Ty.arr .nat (.arr Table a)
abbrev l : Locals 0 := [("v", V), ("soln", Table)]
abbrev scope : Locals 0 := ("c", .nat) :: l

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}

/-- A closed global application can carry the original ordered
dictionaries. Decline local dependencies and anonymous lambdas. -/
def closed? {d} : Core.Linked F 0 d → Option (Core.Linked F 0 0)
  | .global r => some (.global r)
  | .app f x => do return .app (← closed? f) (← closed? x)
  | .bool b => some (.bool b)
  | _ => none

def head? {d} : Core.Linked F 0 d → Option (Ref F 0)
  | .global r => some r
  | .app f _ => head? f
  | _ => none

/-- Propose a typed dictionary application. Every use, including
repeated lookup, is checked against the whole saved term afterwards. -/
def findCall? (w : World) (r : Ref w.frag 0) (a : Ty 0) {d} :
    Core.Linked w.frag 0 d → Option (Closed w.frag a)
  | .lam _ t => findCall? w r a t
  | .app f x =>
    let here := do
      let u ← closed? (.app f x)
      let fn ← head? u
      let _ ← Directives.Linker.sameRef w.symbolEq fn r
      u.check Fin.elim0 a
    here <|> findCall? w r a f <|> findCall? w r a x
  | _ => none

def call? (w : World) (name : String) (a : Ty 0) (src : Core.Linked w.frag 0 0) :
    Option (Closed w.frag (OpTy a)) := do
  let ⟨s, z⟩ ← w.lookup ["Map", name]
  guard (s.arity == 2)
  findCall? w ⟨s, z, fun j => if j.val == 0 then .nat else V⟩ (OpTy a) src

structure Imports (M : Model F) where
  just : Unary (O := O) M V Opt
  member : Closed F (OpTy .bool)
  lookup : Closed F (OpTy Opt)

def applyTo {a} (f : Closed F (OpTy a)) : Term F scope.ctx a :=
  .app (.app (Indreln.Binders.rename (fun j => j.elim0) f) (.var 0)) (.var 2)

variable (m : Machine.Inputs (O := O) M 0) (i : Imports (O := O) M)

def payload : Clause M scope Opt V :=
  ⟨.via i.just.2 (.bind "x"), by simp [Pat.Linear, Pat.scope], (.var 0 : Term F (scope.ctx.push V) V)⟩

def rigid : Clause M l V V :=
  ⟨.via m.outer.2 .wild, by simp [Pat.Linear, Pat.scope], (.var 0 : Term F l.ctx V)⟩

def replace : Term F scope.ctx V :=
  branch m.resolver.data (applyTo i.member) (atInput m.resolver m.lists (applyTo i.lookup) [payload i]) (.var 1)

def flex : Clause M l V V :=
  ⟨.via m.flex.2 (.bind "c"), by simp [Pat.Linear, Pat.scope], replace m i⟩

def body : Body F MachineValue.substitute :=
  .lam (.lam (atInput m.resolver m.lists (.var 0) [rigid m, flex m i]))

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs} (c : Machine.Certificate p inc b)

def imports? (p : Standard.Prepared t) (inc : Component p.rules r p.types) (b : DevelopmentWith r p.types fs) :
    Option (@Imports b.world.types (views p inc b).2.observations _ b.world.runtime) :=
  let v := views p inc b
  letI := b.world.types
  letI := v.2.observations
  do
  let just ← branch? v.2 ["Maybe", "Just"] Opt >>= unary? V
  let u ← Shallow.value? b (key "subst_var") MachineValue.substitute
  if h : (b.world.bodyAt u.key).isSome then
    let src := (u.saved h).erase
    return ⟨just, ← call? b.world "member" .bool src, ← call? b.world "lookup" Opt src⟩
  none

def verify? : Option (Σ i : {i // imports? p inc b = some i}, Checked b (key "subst_var") (body c.mono.val i.val)) := do
  let i ← (imports? p inc b).attach
  return ⟨i, ← check? b _ _⟩

end Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution
