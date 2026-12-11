module

public import Silmaril.Logic.Isabelle.HOL.Native.Optional.Domain
public import Silmaril.Logic.Lem.ToIsabelle.Maybe
public import Mathlib.Logic.Equiv.Option

/-! # Transporting a nominal option and its higher-order operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Maybe

open Isabelle.HOL.Native.Optional (carrier)
open HOLLight (Carrier)

universe u
variable {X Y S T : Type} {A B : Carrier.{u}}
  (r : Option X ≃ S) (s : Option Y ≃ T) (a : X ≃ A.val) (b : Y ≃ B.val)

/-- Use the library's option view at the actual pointed arguments.
Only the complete specialization must be represented. -/
def coordinates : S ≃ (carrier A).val := r.symm.trans a.optionCongr

@[simp] theorem coordinates_apply (o : Option X) :
    coordinates r a (r o) = o.map a :=
  congrArg (Option.map a) (r.symm_apply_apply o)

/-- A bijection on the nominal atom is compatible with both constants
exactly when it is the one induced by the payload bijection. -/
theorem constructors_iff (p : S ≃ (carrier A).val) :
    p (r none) = none ∧ (∀ x, p (r (some x)) = some (a x)) ↔ p = coordinates r a := by
  refine ⟨fun h => Equiv.ext fun x => ?_, fun h => h.symm ▸ ⟨coordinates_apply r a none, fun x => coordinates_apply r a (some x)⟩⟩
  obtain ⟨o, rfl⟩ := r.surjective x
  rw [coordinates_apply]; cases o with | none => exact h.1 | some x => exact h.2 x

theorem some_eq :
    a.arrowCongr (coordinates r a) (fun x => r (some x)) = some := by
  funext x; exact (coordinates_apply r a (some (a.symm x))).trans (congrArg some (a.apply_symm_apply x))

/-- Check an arbitrary lowered eliminator by its two constructor equations. -/
theorem elim_iff (g : S → Y) (d : Y) (f : X → Y) :
    (coordinates r a).arrowCongr b g = (fun o => o.elim (b d) (a.arrowCongr b f)) ↔
      g (r none) = d ∧ ∀ x, g (r (some x)) = f x := by
  rw [funext_iff, Option.forall]
  exact and_congr b.injective.eq_iff (a.symm.forall_congr fun _ => b.injective.eq_iff)

theorem case_eq (g : Y → (X → Y) → S → Y)
    (law : ∀ d f o, g d f (r o) = o.elim d f) :
    b.arrowCongr ((a.arrowCongr b).arrowCongr ((coordinates r a).arrowCongr b)) g =
      (fun d f o => o.elim d f) := by
  funext d f o
  cases o <;> simp [coordinates, Equiv.arrowCongr, Equiv.optionCongr, law]

theorem map_eq (g : (X → Y) → S → T)
    (law : ∀ f o, g f (r o) = s (o.map f)) :
    (a.arrowCongr b).arrowCongr ((coordinates r a).arrowCongr (coordinates s b)) g =
      Option.map := by
  funext f o
  cases o <;> simp [coordinates, Equiv.arrowCongr, Equiv.optionCongr, law]

theorem bind_eq (g : S → (X → T) → T)
    (law : ∀ o f, g (r o) (fun x => s (f x)) = s (o.bind f)) :
    (coordinates r a).arrowCongr ((a.arrowCongr (coordinates s b)).arrowCongr (coordinates s b)) g =
      Option.bind := by
  funext o f
  change coordinates s b (g (r (o.map a.symm)) (fun x => s ((f (a x)).map b.symm))) = _
  rw [law, coordinates_apply]; cases o <;> simp

open Library.Structural.Maybe (group view)

theorem embed_eq {D : Core.TypeModel} {old : List Core.TypeCtor}
    (h : (group old).Realizes D) (δ : Core.TyEnv 1) (i : (δ 0).carrier ≃ A.val) :
    embed h δ i.toEmbedding =
      (coordinates (view h δ).symm i).toEmbedding.trans (Isabelle.HOL.Native.Optional.embedding A) := rfl

end Silmaril.Logic.Lem.ToIsabelle.Maybe
