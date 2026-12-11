module

public import Silmaril.Logic.Lem.Numeric.Shallow.Thms
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Thms

/-! # Native dictionary arguments of a complete numeric family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Core (TypeModel TyEnv)
variable {T : TypeModel}

/-- No factory choice is frozen into the polymorphic export. Each
caller supplies a dictionary for each declared requirement. -/
abbrev Signature.Values (q : Signature) (T : TypeModel) :=
  letI := T
  (ν : Assignment q.plain.params.sizes.length) → Satisfies q.plain.scheme.ranges ν →
    (δ : TyEnv q.plain.params.types.length) → Arguments (T := T) δ q.needs →
      (q.plain.scheme.body.denote ν δ).carrier

def Signature.uncurry (q : Signature) (v : q.lower.scheme.Values T) : q.Values T :=
  letI := T
  fun ν ok δ ds =>
    let fn := (q.lower.scheme.valuesEquiv T).symm v _ (.mk ν ok) δ
    let a := q.plain.scheme.body
    cast (congrArg HOL.Pointed.carrier (a.denote_erase ν δ))
      (Core.Curried.uncurry δ (fun i => (q.needs.get i).goal.dict) (a.erase ν)
        (erase_arrows q.needs a ν ▸ fn) ds)

variable {w : Elaboration.World} {i : Site w} {s : Elaboration.Scope} {x : String} {rhs : Surface.Expr}
  (b : Body i s x rhs) (hd : w.types = Vector.types T)

def Body.denote : b.sig.Values (Vector.types T) :=
  letI := Vector.types T
  fun ν ok δ ds => cast (congrArg HOL.Pointed.carrier (b.sig.plain.scheme.body.denote_erase ν δ))
    (b.checked.term.eval (w.runtimeAt hd) ν ok δ (supply ν δ [] (fun j => j.elim0) b.sig.needs ds))

/-- The dictionary prefix of the public presentation can be removed
pointwise without changing the interpretation of the source body. -/
theorem Body.uncurry_denote :
    b.sig.uncurry (b.sig.lower.scheme.denote (w.runtimeAt hd) b.term) = b.denote hd := by
  let _ := Vector.types T
  funext ν ok δ ds
  simp only [Signature.uncurry, Scheme.denote, Equiv.symm_apply_apply]
  exact congrArg _ (eval_abstract (w.runtimeAt hd) ν ok δ [] (fun j => j.elim0) _ b.sig.needs b.checked.term ds)

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
