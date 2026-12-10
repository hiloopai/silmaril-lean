module

public import Silmaril.Logic.Isabelle.HOL.Native.Product.Defs
public import Silmaril.Logic.HOLLight.TypeDefinition.Thms

@[expose] public section

namespace Silmaril.Logic.Isabelle.HOL.Native.Product

open HOLLight

universe u
variable (A B : Carrier.{u}) (a : A) (b : B) (x : A) (y : B)

theorem rep_iff : Carrier.Truth (rep A B a b x y) ↔ x = a ∧ y = b :=
  (Carrier.truth_conj _ _).trans (and_congr (Carrier.truth_eq _ _) (Carrier.truth_eq _ _))

theorem fst_rep : fst A B (rep A B a b) = a := by
  have h := Carrier.choose_spec (fun x => Carrier.ex B (rep A B a b x))
    ((Carrier.truth_ex _ _).mpr ⟨b, (rep_iff A B a b a b).mpr ⟨rfl, rfl⟩⟩)
  exact ((rep_iff A B a b _ _).mp ((Carrier.truth_ex _ _).mp h).choose_spec).1

theorem snd_rep : snd A B (rep A B a b) = b := by
  have h := Carrier.choose_spec (fun y => Carrier.ex A (fun x => rep A B a b x y))
    ((Carrier.truth_ex _ _).mpr ⟨a, (rep_iff A B a b a b).mpr ⟨rfl, rfl⟩⟩)
  exact ((rep_iff A B a b _ _).mp ((Carrier.truth_ex _ _).mp h).choose_spec).2

/-- The characteristic predicates have exactly the equality of pairs. -/
theorem rep_inj : rep A B a b = rep A B x y ↔ a = x ∧ b = y :=
  ⟨fun h => (rep_iff A B x y a b).mp (h ▸ (rep_iff A B a b a b).mpr ⟨rfl, rfl⟩),
    fun ⟨ha, hb⟩ => congrArg₂ (rep A B) ha hb⟩

theorem domain_iff (p : space A B) : Carrier.Truth (domain A B p) ↔ ∃ x y, p = rep A B x y := by
  simp only [domain, Carrier.truth_ex, Carrier.truth_eq]

theorem inhabited : ∃ p, Carrier.Truth (domain A B p) :=
  A.property.elim fun x => B.property.elim fun y =>
    ⟨rep A B x y, (domain_iff A B _).mpr ⟨x, y, rfl⟩⟩

/-- The full representation space is strictly larger than the product. -/
theorem outside : ¬ Carrier.Truth (domain A B (fun _ _ => Carrier.falsity)) := by
  rintro h
  obtain ⟨x, y, he⟩ := (domain_iff A B _).mp h
  exact Carrier.not_truth_falsity ((congrFun (congrFun he x) y).symm ▸ (rep_iff A B x y x y).mpr ⟨rfl, rfl⟩)

noncomputable abbrev carrier : Carrier.{u} :=
  TypeDefinition.PredicateCarrier (domain A B) (inhabited A B)

/-- Semantics of the product typedef and its projections. -/
noncomputable def equiv : (A.val × B.val) ≃ (carrier A B).val where
  toFun p := ⟨rep A B p.1 p.2, (domain_iff A B _).mpr ⟨p.1, p.2, rfl⟩⟩
  invFun p := (fst A B p.val, snd A B p.val)
  left_inv p := Prod.ext (fst_rep A B _ _) (snd_rep A B _ _)
  right_inv p := by
    obtain ⟨x, y, h⟩ := (domain_iff A B _).mp p.property
    exact Subtype.ext (by simp only [h, fst_rep, snd_rep])

theorem pair_def :
    equiv A B (a, b) = TypeDefinition.abs (domain A B) (inhabited A B) (rep A B a b) :=
  (TypeDefinition.abs_rep (equiv A B (a, b))).symm

/-- Relativize an object quantifier to the representing subset. -/
theorem all_iff (P : space A B → Carrier.bool.{u}) :
    Carrier.Truth (Carrier.all (space A B) (fun p => Carrier.imp (domain A B p) (P p))) ↔
      ∀ a b, Carrier.Truth (P (rep A B a b)) := by
  simp only [Carrier.truth_all, Carrier.truth_imp, domain_iff]
  exact ⟨fun h a b => h _ ⟨a, b, rfl⟩, fun h _ ⟨a, b, he⟩ => he.symm ▸ h a b⟩

theorem ex_iff (P : space A B → Carrier.bool.{u}) :
    Carrier.Truth (Carrier.ex (space A B) (fun p => Carrier.conj (domain A B p) (P p))) ↔
      ∃ a b, Carrier.Truth (P (rep A B a b)) := by
  simp only [Carrier.truth_ex, Carrier.truth_conj, domain_iff]
  exact ⟨fun ⟨_, ⟨a, b, he⟩, hp⟩ => ⟨a, b, he ▸ hp⟩, fun ⟨a, b, hp⟩ => ⟨_, ⟨a, b, rfl⟩, hp⟩⟩

end Silmaril.Logic.Isabelle.HOL.Native.Product
