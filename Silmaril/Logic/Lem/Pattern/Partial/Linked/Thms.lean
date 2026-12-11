module

public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.Linked

/-! # Guarded membership and both induced readings after linking -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Linked
open Core Elaboration

variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
  {b : Build t reg w fs} {key : Key} {s : Scheme} {code : Body b.world.frag s}

private theorem transport {v : World} {D : TypeModel} (h : v.types = D)
    (u : Body v.frag s) (δ : TyEnv s.arity) :
    HEq (@Term.value _ D _ _ (v.runtimeAt h) u δ) (@Term.value _ v.types _ _ v.runtime u δ) := by
  cases h; rfl

/-- The initial and final type tables are propositionally equal. Transport
the entire exported function, including its inputs, along that equality. -/
theorem Checked.value (c : Checked b key code) (δ : TyEnv s.arity) :
    HEq (c.ref.apply δ) (@Term.value _ b.world.types _ _ b.world.runtime code δ) :=
  ((c.ref.saved_eq c.saved δ).symm.trans (congrFun (c.agrees _ _) δ)).heq.trans
    (transport b.files.extension.types_eq code δ)

theorem Checked.targets (c : Checked b key code) (V : HOL4.FromLem.Family.Vocabulary s.arity)
    (stem : String) (δ : TyEnv s.arity) :
    let y := @Term.value _ b.world.types _ _ b.world.runtime code δ
    HEq (c.ref.readHOL4 c.saved V stem δ) y ∧ HEq (c.ref.readIsabelle c.saved δ) y :=
  ⟨(c.ref.readHOL4_eq ..).heq.trans (c.value δ), (c.ref.readIsabelle_eq ..).heq.trans (c.value δ)⟩

/-- The false second arm and the default Boolean point cannot add a hit. -/
theorem accepts {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}
    {n : Nat} {a b : Ty n} {l : Locals n} (R : Resolver M n) (L : Includes M Lists.model)
    (v : Unary (O := O) M a b) (e : Term F l.ctx b) (q : Pat M b) (hq : q.Linear)
    (δ : TyEnv n) (σ : Env δ l.ctx) :
    (atInput R L e [⟨.via v.2 .wild, by simp [Pat.Linear, Pat.scope], .bool true⟩,
      ⟨q, hq, .bool false⟩]).eval M δ σ = true ↔ ∃ y, e.eval M δ σ = v.1.value M δ y :=
  Image.Proofs.accepts R L v e q hq δ σ

namespace Image
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}
  (i : Inputs (O := O) M) (δ : TyEnv 2)

/-- No enumeration and no assumption about an unvisited projection.
The result uses the very introduction tested by the nominal pattern. -/
theorem mem (f : Val δ A → Val δ Opt) (xs : Val δ (Sugar.Sets.ty A)) (y : Val δ B) :
    i.codec.members δ B ((body i).value M δ f xs) y = true ↔
      ∃ x, i.codec.members δ A xs x = true ∧ f x = i.just.1.value M δ y :=
  Proofs.mem i δ f xs y

end Image
end Silmaril.Logic.Lem.Pattern.Partial.Linked
