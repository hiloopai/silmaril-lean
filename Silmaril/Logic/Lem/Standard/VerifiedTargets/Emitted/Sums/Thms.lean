module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums

/-! # The linked operation and the law required of another model -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
open Core
open Comparison (V O assign)

variable {w : Elaboration.World} (L : Inputs w) (δ : TyEnv 4)

theorem bijective (i j : Fin 4) : Function.Bijective (encode L δ i j) :=
  Proofs.bijective L δ i j

theorem equations (ok : w.rules.isSome) (z : Saved L) : Equations L δ (w.runtime _ z.sym δ) :=
  Proofs.equations L δ ok z

/-- In shared coordinates the four constructor equations are necessary
and sufficient. No ordering law on either payload comparator is used. -/
theorem determined (ok : w.rules.isSome) (z : Saved L) (other : @Val _ w.types δ sig.body) :
    Equations L δ other ↔ other = w.runtime _ z.sym δ :=
  Proofs.determined L δ ok z other

/-- The law uses the source injections and LT/GT. An independent model
must align those operations to apply its own constructor equations here. -/
theorem instance_iff (ok : w.rules.isSome) (z : Saved L) (K : @Model w.types w.frag)
    (σ : Fin 4 → Ty 0) :
    Equations L (assign w σ) (K _ z.sym (assign w σ)) ↔
      AgreesAt K w.runtime ⟨sig, z.sym, σ⟩ := by
  rw [determined L _ ok z]
  unfold AgreesAt Ref.eval
  exact ⟨congrArg (cast _), fun e => eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq e).trans (cast_heq _ _)))⟩

/-- Specialization preserves the equations, including the casts for both parameter vectors. -/
theorem ground (z : Saved L) (ok : w.rules.isSome) (a b c d : Ty 0)
    (f : V w a → V w b → O w) (g : V w c → V w d → O w)
    (x : V w a ⊕ V w c) (y : V w b ⊕ V w d) :
    sumAt L z a b c d f g (packAt L a c x) (packAt L b d y) =
      compareSum (@Term.value _ w.types _ _ w.runtime (Order.tag L.order .lt) Fin.elim0)
        (@Term.value _ w.types _ _ w.runtime (Order.tag L.order .gt) Fin.elim0) f g x y :=
  Proofs.ground L z ok a b c d f g x y


/-- Every specialized sum value is a published Left or Right. -/
theorem packAt_surjective (a c : Ty 0) : Function.Surjective (packAt L a c) :=
  Proofs.packAt_surjective L a c

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
