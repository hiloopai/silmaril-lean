module

public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Thms
public import Silmaril.Logic.Lem.Pattern.Partial.MachineValue.Defs

/-! # Check the original nested and paired constructor selectors in a linked world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Linked.Machine
open Core Elaboration MachineValue

def key (name : String) : Key := ["MachineDefValue", name]

abbrev W {n} := Library.Numbers.FixedTypes.int32 (n := n)
abbrev C {n} := Library.Scalar.atom (n := n) ["MachineDefValue"] "cst"
abbrev V {n} := vTy (n := n)

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F} {n : Nat}

abbrev Instance (F : Fragment) (a : Ty n) := {r : Ref F n // r.type = a}

/-- Look up the expression constructor at the empty substitution. A
different key or type will fail the saved body comparison. -/
def at? (w : World) (name : String) (a : Ty n) : Option (Instance w.frag a) := do
  let ⟨s, z⟩ ← w.lookup (key name)
  if k : s.arity = 0 then
    let u : Ref w.frag n := ⟨s, z, rigidArgs (fun i => (Fin.cast k i).elim0)⟩
    if h : u.type = a then some ⟨u, h⟩ else none
  else none

structure Inputs (M : Model F) (n : Nat) where
  resolver : Resolver M n
  lists : Includes M Lists.model
  inner : Unary (O := O) M (W (n := n)) C
  outer : Unary (O := O) M (C (n := n)) V
  flex : Unary (O := O) M (.nat : Ty n) V
  concrete : Instance F (.arr (W (n := n)) C)
  rigid : Instance F (.arr (C (n := n)) V)

variable (u : Inputs (O := O) M n)

def pattern (x : String) : Pat M (V (n := n)) :=
  .via u.outer.2 (.via u.inner.2 (.bind x))

/-- The domain is the range of the nested introduction at the pattern site. -/
def input (δ : TyEnv n) (w : Val δ W) : Val δ V :=
  u.outer.1.value M δ (u.inner.1.value M δ w)

/-- Evaluate the named constructors used on the right, independently
of the matcher. -/
def wrap {d} {Γ : Ctx n d} (x : Term F Γ W) : Term F Γ V :=
  .app (u.rigid.val.term u.rigid.property) (.app (u.concrete.val.term u.concrete.property) x)

def injection : Closed F (.arr (W (n := n)) V) := .lam (wrap u (.var 0))

variable (m : Inputs (O := O) M 0) (p : Inputs (O := O) M 1)

abbrev one : Locals 0 := [("v", V), ("op", .arr W W)]
abbrev two : Locals 1 := [("v2", V), ("v1", V), ("op", .arr W (.arr W W)), ("tag", .param 0)]

def unRow : Clause M one V V :=
  let rhs : Term F (one.ctx.push W) W := .app (a := W) (.var 2) (.var 0)
  ⟨pattern m "i", by simp [pattern, Pat.Linear, Pat.scope], wrap m rhs⟩

def binRow : Clause M two (.prod V V) V :=
  let rhs : Term F ((two.ctx.push W).push W) W := .app (a := W) (.app (a := W) (.var 4) (.var 1)) (.var 0)
  ⟨.pair p.resolver.data (pattern p "i") (pattern p "j"),
    by simp [Pat.Linear, Pat.pair, pattern, Pat.scope], wrap p rhs⟩

def pair : Term F two.ctx (.prod V V) :=
  .app (.app ((Data.pair V V).map p.resolver.data.hom) (.var 1)) (.var 0)

def unBody : Body F unary :=
  .lam (.lam (atInput m.resolver m.lists (.var 0) [unRow m]))

def binBody : Body F binary :=
  .lam (.lam (.lam (.lam (atInput p.resolver p.lists (pair p) [binRow p]))))

abbrev det : Scheme := ⟨0, .arr V .bool⟩
abbrev wrapScheme : Scheme := ⟨0, .arr W V⟩
abbrev valScope : Locals 0 := [("v", V)]

def detRows : List (Clause M valScope V .bool) :=
  [⟨.via m.outer.2 .wild, by simp [Pat.Linear, Pat.scope], .bool true⟩,
   ⟨.via m.flex.2 .wild, by simp [Pat.Linear, Pat.scope], .bool false⟩]

def detBody : Body F det := .lam (atInput m.resolver m.lists (.var 0) (detRows m))

variable {t : Surface.Target} (plan : Standard.Prepared t) {r : Rules} (inc : Component plan.rules r plan.types)
  {fs : List Surface.File} (b : DevelopmentWith r plan.types fs)

def inputs? (ps : List String) :
    Option (@Inputs b.world.types (views plan inc b).2.observations _ b.world.runtime ps.length) :=
  let v := views plan inc b
  letI := b.world.types
  letI := v.2.observations
  do
  let inner ← branch? v.2 (key "Concrete") C >>= unary? W
  let outer ← branch? v.2 (key "Rigid") V >>= unary? C
  let flex ← branch? v.2 (key "Flexible") V >>= unary? .nat
  let concrete ← at? b.world "Concrete" (.arr W C)
  let rigid ← at? b.world "Rigid" (.arr C V)
  return ⟨v.1.resolver (.mk [] [] []) ps v.2.observations,
    b.world.listsIncludes b.files.extension.rules_eq rfl, inner, outer, flex, concrete, rigid⟩

structure Certificate where
  mono : {i // inputs? plan inc b [] = some i}
  poly : {i // inputs? plan inc b ["tag"] = some i}
  intToV : Checked b (key "intToV") (s := wrapScheme) (injection mono.val)
  unop : Checked b (key "unop") (unBody mono.val)
  binop : Checked b (key "binop") (binBody poly.val)
  determined : Checked b (key "is_determined") (detBody mono.val)

def verify? : Option (Certificate plan inc b) := do
  let m ← (inputs? plan inc b []).attach
  let p ← (inputs? plan inc b ["tag"]).attach
  return ⟨m, p, ← check? b _ _, ← check? b _ _, ← check? b _ _, ← check? b _ _⟩

end Silmaril.Logic.Lem.Pattern.Partial.Linked.Machine
