module

public import Silmaril.Logic.HOL4.FromLem.Basic.Product
public import Silmaril.Logic.HOL4.FromLem.Basic.Comparison
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Comparison
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Product

public section

/-! # Structural and componentwise comparisons in a HOL4 pair model -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Product

variable {O : TypeOps} {L : Library O} {A B : Ty O 0} {N : Model (sig L)}

/-- One interpretation realizes all three native equations at every instance. -/
theorem model_laws {T : Lem.Core.TypeModel} {H : Families O} (std : Standard L H) (A B : Ty O 0) :
    Laws (model std) A B :=
  Proofs.Logic.HOL4.FromLem.Basic.model_laws A B std

/-- The canonical constructor uses the ordinary Lean coordinates.
This is stronger than injectivity of pairs. -/
theorem model_coordinates {T : Lem.Core.TypeModel} {H : Families O} (std : Standard L H)
    (A B : Ty O 0) (x : Value H A) (y : Value H B) :
    HEq ((mkT L A B).closed (model std) x y) (x, y) :=
  cast_heq (carrier A B std).symm (x, y)

theorem equations_iff (N : Model (sig L)) (A B : Ty O 0) :
    (equations L A B).closed N = true ↔ Laws N A B :=
  Proofs.Logic.HOL4.FromLem.Basic.equations_iff A B N

theorem consistent (sep : L.Separated) :
    ∃ N : Model (sig L), ∀ A B, (equations L A B).closed N = true := by
  obtain ⟨_, std⟩ := realize_types sep Lem.Core.TypeModel.unit
  exact ⟨model std, fun A B => (equations_iff _ A B).2 (model_laws std A B)⟩

/-- PAIR_FST_SND_EQ in a model satisfying the pair theory. -/
theorem Laws.ext_iff (h : Laws N A B) (p q : Value N.families (prod L A B)) :
    p = q ↔ (fstT L A B).closed N p = (fstT L A B).closed N q ∧
      (sndT L A B).closed N p = (sndT L A B).closed N q :=
  h.coordinates.injective.eq_iff.symm.trans Prod.ext_iff

theorem Laws.mk_inj (h : Laws N A B) (x y : Value N.families A) (a b : Value N.families B) :
    (mkT L A B).closed N x a = (mkT L A B).closed N y b ↔ x = y ∧ a = b := by
  erw [h.ext_iff, h.left, h.left, h.right, h.right]

/-- At arbitrary higher-order comparators the explicit quotation implements
the componentwise algorithm on constructed pairs. -/
theorem Laws.by_mk (h : Laws N A B) (f g) (x y : Value N.families A) (a b : Value N.families B) :
    (byT L A B).closed N f g ((mkT L A B).closed N x a) ((mkT L A B).closed N y b) =
      (f x y && g a b) := by
  apply Bool.eq_iff_iff.mpr
  erw [Proofs.Logic.HOL4.FromLem.Basic.by_true, h.left, h.left, h.right, h.right, Bool.and_eq_true]

/-- Neither comparator may be discarded unless it agrees everywhere.
Necessity uses the nonemptiness of both HOL carriers. -/
theorem Laws.by_eq_iff (h : Laws N A B) (f g) :
    (byT L A B).closed N f g = (eqT (prod L A B)).closed N ↔
      (∀ x y, f x y = true ↔ x = y) ∧ (∀ x y, g x y = true ↔ x = y) :=
  Proofs.Logic.HOL4.FromLem.Basic.by_eq_iff A B f g h

/-- A sorted comparison on native products observes both components. -/
theorem kernel_pair_iff (K : KernelModel O) (h : Laws (K.restrict (sig L)) A B)
    {Γ : List (Ty O 0)} (x y : Term (sig L) Γ A) (a b : Term (sig L) Γ B)
    (ν : @HOL.FreeEnv _ K.families.toHOL) (ρ : Env K.families Γ) :
    letI := K.families.toHOL
    letI := K.terms
    let N := K.restrict (sig L)
    HOL.Eval (context Γ) ν ρ ((((mkT L A B).app x).app a).eq (((mkT L A B).app y).app b)).lower.tm
      .boolTy true ↔ x.denote N ρ = y.denote N ρ ∧ a.denote N ρ = b.denote N ρ := by
  intro N
  erw [Term.eval_lower_iff, Term.denote_eq_iff]
  exact h.mk_inj (x.denote N ρ) (y.denote N ρ) (a.denote N ρ) (b.denote N ρ)

end Silmaril.Logic.HOL4.FromLem.Basic.Product

namespace Silmaril.Logic.HOL4.FromLem.Basic

open Lem Family
variable {F : Core.Fragment} {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}
  (V : Vocabulary n) (x y : Core.Term F Γ a) {T : Core.TypeModel} (M : Core.Model F)

/-- All locals in the operand context are universally closed. -/
theorem comparison_iff :
    family.holds ⟨T, M⟩ (comparison V x y) ↔ ∀ δ ρ, x.eval M δ ρ = y.eval M δ ρ :=
  forall_congr' (Proofs.Logic.HOL4.FromLem.Basic.compare_iff V x y M)

/-- Direct kernel equality replaces the comparator in the induced model.
The other occurrences retain their own slots and exact instance meanings. -/
theorem kernel_compare_iff (δ : Core.TyEnv n) :
    (kernelRoom V.ops).Sat (.mk (induced V x y M δ).toKernel) (compareAt V x y).lower ↔
      ∀ ρ, x.eval M δ ρ = y.eval M δ ρ := by
  erw [sat_lower, Model.restrict_toKernel]
  exact Proofs.Logic.HOL4.FromLem.Basic.compare_iff V x y M δ

theorem replace_iff (W : Supply) (cmp : Core.Term F Γ (.arr a (.arr a .bool)))
    (law : ∀ δ ρ v w, cmp.eval M δ ρ v w = true ↔ v = w) :
    family.holds ⟨T, M⟩ (sentence W ((cmp.app x).app y).close) ↔
      family.holds ⟨T, M⟩ (comparison V x y) := by
  rw [sat_iff, comparison_iff]
  exact forall_congr' fun δ => forall_congr' fun ρ => law δ ρ _ _

end Silmaril.Logic.HOL4.FromLem.Basic
