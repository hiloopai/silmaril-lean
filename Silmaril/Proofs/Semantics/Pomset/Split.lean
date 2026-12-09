module

public import Silmaril.Semantics.Pomset.Split.Defs
public import Silmaril.Semantics.Pomset.Thms
public import Mathlib.Logic.Equiv.Basic

/-!
# Proofs: splitting pomsets by a predicate
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Pomset.Split

open Silmaril.Semantics Silmaril.Semantics.Pomset

universe u v w

variable {L : Type v}

open Classical in
noncomputable def cutIso {P : Pomset.{u} L} {D : P.E → Prop} (h : IsCut P D) :
    Iso P (concat (P.induced D) (P.induced fun e => ¬ D e)) where
  toEquiv := (Equiv.sumCompl D).symm
  lt_iff a b := by
    change concatLt (P.induced D) (P.induced fun e => ¬ D e) ((Equiv.sumCompl D).symm a) ((Equiv.sumCompl D).symm b) ↔ _
    by_cases ha : D a <;> by_cases hb : D b <;>
      simp only [Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, ha, hb,
        not_false_eq_true] <;> simp only [concatLt, induced, true_iff, false_iff]
    · exact h a b ha hb
    · exact fun hab => P.lt_irrefl a (P.lt_trans hab (h b a hb ha))
  label_eq a := by
    change Sum.elim _ _ ((Equiv.sumCompl D).symm a) = _
    by_cases ha : D a <;>
      simp only [Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, ha,
        not_false_eq_true] <;> rfl

open Classical in
noncomputable def parSplitIso {P : Pomset.{u} L} {D : P.E → Prop} (h : IsParSplit P D) :
    Iso P (par (P.induced D) (P.induced fun e => ¬ D e)) where
  toEquiv := (Equiv.sumCompl D).symm
  lt_iff a b := by
    change parLt (P.induced D) (P.induced fun e => ¬ D e) ((Equiv.sumCompl D).symm a) ((Equiv.sumCompl D).symm b) ↔ _
    by_cases ha : D a <;> by_cases hb : D b <;>
      simp only [Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, ha, hb,
        not_false_eq_true] <;> simp only [parLt, induced, false_iff]
    · exact fun hab => (h a b ha hb).1 hab
    · exact fun hab => (h b a hb ha).2 hab
  label_eq a := by
    change Sum.elim _ _ ((Equiv.sumCompl D).symm a) = _
    by_cases ha : D a <;>
      simp only [Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, ha,
        not_false_eq_true] <;> rfl

theorem isCut_comparable {P : Pomset.{u} L} {D D' : P.E → Prop} (h : IsCut P D)
    (h' : IsCut P D') : (∀ a, D a → D' a) ∨ ∀ a, D' a → D a := by
  by_contra hc
  simp only [not_or, not_forall] at hc
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb', hb⟩⟩ := hc
  exact P.lt_irrefl a (P.lt_trans (h a b ha hb) (h' b a hb' ha'))

theorem not_isCut_isParSplit {P : Pomset.{u} L} {D E : P.E → Prop} (hD : IsCut P D)
    (hDp : Proper P D) (hE : IsParSplit P E) (hEp : Proper P E) : False := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hDp
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hEp
  by_cases hcD : D c <;> by_cases hdD : D d
  · by_cases hbE : E b
    · exact (hE b d hbE hd).2 (hD d b hdD hb)
    · exact (hE c b hc hbE).1 (hD c b hcD hb)
  · exact (hE c d hc hd).1 (hD c d hcD hdD)
  · exact (hE c d hc hd).2 (hD d c hdD hcD)
  · by_cases haE : E a
    · exact (hE a d haE hd).1 (hD a d ha hdD)
    · exact (hE c a hc haE).2 (hD a c ha hcD)

theorem proper_iff {P : Pomset.{u} L} {D : P.E → Prop} :
    Proper P D ↔ Nonempty (P.induced D).E ∧ Nonempty (P.induced fun e => ¬ D e).E :=
  ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨⟨⟨a, ha⟩⟩, ⟨⟨b, hb⟩⟩⟩,
    fun ⟨⟨a⟩, ⟨b⟩⟩ => ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩⟩⟩

/-! ## The canonical splits of `·` and `∥` -/

/-- Left events of a sum carrier. -/
def leftEquiv (α : Type u) (β : Type u) : {s : α ⊕ β // s.isLeft = true} ≃ α where
  toFun s := match s with
    | ⟨.inl a, _⟩ => a
    | ⟨.inr _, h⟩ => absurd h (by simp)
  invFun a := ⟨.inl a, rfl⟩
  left_inv := by
    rintro ⟨a | a, h⟩
    · rfl
    · exact absurd h Bool.false_ne_true
  right_inv _ := rfl

/-- Right events of a sum carrier. -/
def rightEquiv (α : Type u) (β : Type u) : {s : α ⊕ β // ¬ s.isLeft = true} ≃ β where
  toFun s := match s with
    | ⟨.inr b, _⟩ => b
    | ⟨.inl _, h⟩ => absurd rfl h
  invFun b := ⟨.inr b, Bool.false_ne_true⟩
  left_inv := by
    rintro ⟨a | a, h⟩
    · exact absurd rfl h
    · rfl
  right_inv _ := rfl

def concatLeft (P Q : Pomset.{u} L) : Iso ((concat P Q).induced fun s => s.isLeft = true) P where
  toEquiv := leftEquiv P.E Q.E
  lt_iff := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    all_goals first
      | rfl
      | exact absurd ha Bool.false_ne_true
      | exact absurd hb Bool.false_ne_true
  label_eq := by
    rintro ⟨a | a, ha⟩
    all_goals first
      | rfl
      | exact absurd ha Bool.false_ne_true

def concatRight (P Q : Pomset.{u} L) :
    Iso ((concat P Q).induced fun s => ¬ s.isLeft = true) Q where
  toEquiv := rightEquiv P.E Q.E
  lt_iff := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    all_goals first
      | rfl
      | exact absurd rfl ha
      | exact absurd rfl hb
  label_eq := by
    rintro ⟨a | a, ha⟩
    all_goals first
      | rfl
      | exact absurd rfl ha

def parLeft (P Q : Pomset.{u} L) : Iso ((par P Q).induced fun s => s.isLeft = true) P where
  toEquiv := leftEquiv P.E Q.E
  lt_iff := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    all_goals first
      | rfl
      | exact absurd ha Bool.false_ne_true
      | exact absurd hb Bool.false_ne_true
  label_eq := by
    rintro ⟨a | a, ha⟩
    all_goals first
      | rfl
      | exact absurd ha Bool.false_ne_true

def parRight (P Q : Pomset.{u} L) : Iso ((par P Q).induced fun s => ¬ s.isLeft = true) Q where
  toEquiv := rightEquiv P.E Q.E
  lt_iff := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    all_goals first
      | rfl
      | exact absurd rfl ha
      | exact absurd rfl hb
  label_eq := by
    rintro ⟨a | a, ha⟩
    all_goals first
      | rfl
      | exact absurd rfl ha

theorem isCut_concat (P Q : Pomset.{u} L) : IsCut (concat P Q) fun s => s.isLeft = true := by
  rintro (a | a) (b | b) ha hb <;> simp_all [concat, concatLt]

theorem isParSplit_par (P Q : Pomset.{u} L) : IsParSplit (par P Q) fun s => s.isLeft = true := by
  rintro (a | a) (b | b) ha hb <;> simp_all [par, parLt]

/-! ## Series-parallel pomsets -/

theorem isLinear_of_iso {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) (h : P.IsLinear) :
    Q.IsLinear := by
  intro a b
  rcases h (e.toEquiv.symm a) (e.toEquiv.symm b) with (hab | hab) | hab
  · exact Or.inl (Or.inl (e.toEquiv.symm.injective hab))
  · left; right
    rw [← e.toEquiv.apply_symm_apply a, ← e.toEquiv.apply_symm_apply b, e.lt_iff]; exact hab
  · right
    rw [← e.toEquiv.apply_symm_apply a, ← e.toEquiv.apply_symm_apply b, e.lt_iff]; exact hab

theorem sp_of_iso {P : Pomset.{u} L} (h : SP P) :
    ∀ {Q : Pomset.{w} L}, Iso P Q → SP Q := by
  induction h with
  | linear P h =>
    intro Q e
    exact SP.linear Q (isLinear_of_iso e h)
  | seq P D hD hfin _ _ ih₁ ih₂ =>
    intro Q e
    let D' : Q.E → Prop := fun q => D (e.toEquiv.symm q)
    have hD' : ∀ a, D' (e.toEquiv a) ↔ D a := fun a => by simp [D']
    have hN : ∀ a, (fun q => ¬ D' q) (e.toEquiv a) ↔ ¬ D a := fun a => by simp [D']
    refine SP.seq Q D' (fun a b ha hb => ?_) (Finite.of_equiv _ (e.induced hD').toEquiv)
      (ih₁ (e.induced hD')) (ih₂ (e.induced hN))
    rw [← e.toEquiv.apply_symm_apply a, ← e.toEquiv.apply_symm_apply b, e.lt_iff]
    exact hD _ _ ha hb
  | par P D hD _ _ ih₁ ih₂ =>
    intro Q e
    let D' : Q.E → Prop := fun q => D (e.toEquiv.symm q)
    have hD' : ∀ a, D' (e.toEquiv a) ↔ D a := fun a => by simp [D']
    have hN : ∀ a, (fun q => ¬ D' q) (e.toEquiv a) ↔ ¬ D a := fun a => by simp [D']
    refine SP.par Q D' (fun a b ha hb => ?_) (ih₁ (e.induced hD')) (ih₂ (e.induced hN))
    rw [← e.toEquiv.apply_symm_apply a, ← e.toEquiv.apply_symm_apply b, e.lt_iff, e.lt_iff]
    exact hD _ _ ha hb

theorem sp_concat {P Q : Pomset.{u} L} [Finite P.E] (hP : SP P) (hQ : SP Q) :
    SP (concat P Q) :=
  SP.seq _ _ (isCut_concat P Q) (Finite.of_equiv _ (leftEquiv P.E Q.E).symm)
    (sp_of_iso hP (concatLeft P Q).symm) (sp_of_iso hQ (concatRight P Q).symm)

theorem sp_seq {P Q : Pomset.{u} L} (hP : SP P) (hQ : SP Q) : SP (seq P Q) := by
  by_cases h : Finite P.E
  · exact sp_of_iso (sp_concat hP hQ) (seqOfFinite P Q h).symm
  · exact sp_of_iso hP (seqOfInfinite P Q h).symm

theorem sp_par {P Q : Pomset.{u} L} (hP : SP P) (hQ : SP Q) : SP (par P Q) :=
  SP.par _ _ (isParSplit_par P Q) (sp_of_iso hP (parLeft P Q).symm)
    (sp_of_iso hQ (parRight P Q).symm)

end Silmaril.Proofs.Semantics.Pomset.Split
