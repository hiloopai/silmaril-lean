module

public import Silmaril.Semantics.SparcTso.Phased.Defs
public import Silmaril.Semantics.Pomset.Thms
public import Mathlib.Data.Fintype.EquivFin

/-!
# SPARC TSO phased executions: the two readings of `P_E(σ)`
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Phased

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Phased
open Silmaril.Semantics.Pomset

universe u v w s

variable {L : Type v}

/-! ## Linear pomsets of lists and streams -/

/-- Equal pomsets are isomorphic. -/
def isoOfEq {P Q : Pomset.{u} L} (h : P = Q) : Iso P Q := h ▸ Iso.refl P

/-- `[t] ≅ {t}`. -/
def ofListSingle (t : L) : Iso (ofList [t]) (single.{0} t) where
  toEquiv :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => (⟨0, Nat.zero_lt_one⟩ : Fin 1)
      left_inv := fun i => match i with | ⟨0, _⟩ => rfl
      right_inv := fun _ => rfl }
  lt_iff i j := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨False.elim, fun h => absurd h (Nat.lt_irrefl 0)⟩
  label_eq i := match i with | ⟨0, _⟩ => rfl

/-- `t :: ts ≅ {t}; ts`. -/
noncomputable def ofListCons (t : L) (ts : List L) :
    Iso (ofList (t :: ts)) (seq (single.{0} t) (ofList ts)) :=
  (ofListAppend [t] ts).trans ((concatCongr (ofListSingle t) (Iso.refl _)).trans
    (seqOfFinite _ _ (inferInstanceAs (Finite PUnit))).symm)

/-- `f₀ f₁ f₂ … ≅ {f₀}; f₁ f₂ …`. -/
def ofStreamUnfold (f : ℕ → L) :
    Iso (ofStream f) (seq (single.{0} (f 0)) (ofStream fun n => f (n + 1))) where
  toEquiv :=
    { toFun := fun i => match i with
        | ⟨0⟩ => ⟨.inl PUnit.unit, Or.inl rfl⟩
        | ⟨n + 1⟩ => ⟨.inr ⟨n⟩, Or.inr (inferInstanceAs (Finite PUnit))⟩
      invFun := fun y => match y with
        | ⟨.inl _, _⟩ => ⟨0⟩
        | ⟨.inr ⟨n⟩, _⟩ => ⟨n + 1⟩
      left_inv := by rintro ⟨_ | n⟩ <;> rfl
      right_inv := by rintro ⟨_ | ⟨n⟩, _⟩ <;> rfl }
  lt_iff i j := by
    rcases i with ⟨_ | n⟩ <;> rcases j with ⟨_ | m⟩
    · exact ⟨False.elim, fun h => absurd h (Nat.lt_irrefl 0)⟩
    · exact ⟨fun _ => Nat.succ_pos m, fun _ => trivial⟩
    · exact ⟨False.elim, fun h => absurd h (Nat.not_lt_zero _)⟩
    · exact ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩
  label_eq i := by rcases i with ⟨_ | n⟩ <;> rfl

/-- `({a}; X) · Q ≅ {a}; (X · Q)`. -/
noncomputable def singleSeqConcat (a : L) (X Q : Pomset.{0} L) :
    Iso (concat (seq (single.{0} a) X) Q) (seq (single.{0} a) (concat X Q)) :=
  (concatCongr (seqOfFinite _ _ (inferInstanceAs (Finite PUnit))) (Iso.refl Q)).trans
    ((concatAssoc _ _ _).trans (seqOfFinite _ _ (inferInstanceAs (Finite PUnit))).symm)

/-! ## The sequence reading implies the literal coinductive one -/

variable {Loc : Type v} {Val : Type w} {S : Type s}
variable (Exec : TPomset Loc Val → Set (S × S)) (upd : S → S → S)

theorem phasedSeq_step (σ : S) (E : EPomset Loc Val S) (h : PhasedSeq Exec upd σ E) :
    PhaseStep Exec upd (PhasedSeq Exec upd) σ E := by
  rcases h with ⟨ts, hts, ⟨e⟩⟩ | ⟨t, ⟨h0, ht⟩, ⟨e⟩⟩
  · match ts, hts, e with
    | [t], ⟨h0, hv⟩, e =>
        obtain ⟨σ', P, τ⟩ := t
        simp only at h0
        subst h0
        exact Or.inl ⟨P, τ, hv, ⟨e.trans (ofListSingle _)⟩⟩
    | t :: t' :: ts, ⟨h0, hv, hrest⟩, e =>
        obtain ⟨σ', P, τ⟩ := t
        simp only at h0
        subst h0
        exact Or.inr ⟨P, τ, ofList (t' :: ts), hv, Or.inl ⟨t' :: ts, hrest, ⟨Iso.refl _⟩⟩,
          ⟨e.trans (ofListCons _ _)⟩⟩
  · subst h0
    exact Or.inr ⟨(t 0).2.1, (t 0).2.2, ofStream fun n => t (n + 1), (ht 0).1,
      Or.inr ⟨fun n => t (n + 1), ⟨(ht 0).2, fun i => ht (i + 1)⟩, ⟨Iso.refl _⟩⟩,
      ⟨e.trans (ofStreamUnfold t)⟩⟩

theorem phasedFrom_of_phasedSeq {σ : S} {E : EPomset Loc Val S} (h : PhasedSeq Exec upd σ E) :
    PhasedFrom Exec upd σ E :=
  ⟨PhasedSeq Exec upd, phasedSeq_step Exec upd, h⟩

/-! ## The literal coinductive reading admits `ω·2` -/

theorem phasedFrom_omegaTwo {σ : S} {α β : ℕ → Triple Loc Val S}
    (hα : Chain Exec upd σ α) :
    PhasedFrom Exec upd σ (omegaTwo α β) := by
  refine ⟨fun σ E => ∃ n, (α n).1 = σ ∧
      Nonempty (Iso E (concat (ofStream fun i => α (i + n)) (ofStream β))), ?_, 0, hα.1, ⟨?_⟩⟩
  · rintro _ E ⟨n, rfl, ⟨e⟩⟩
    refine Or.inr ⟨(α n).2.1, (α n).2.2, concat (ofStream fun i => α (i + (n + 1))) (ofStream β),
      (hα.2 n).1, ⟨n + 1, (hα.2 n).2, ⟨Iso.refl _⟩⟩, ⟨?_⟩⟩
    refine e.trans ((concatCongr (ofStreamUnfold _) (Iso.refl _)).trans
      ((singleSeqConcat _ _ _).trans (seqCongr (isoOfEq (by simp)) (concatCongr
        (isoOfEq ?_) (Iso.refl _)))))
    congr 1; funext i; congr 1; omega
  · exact isoOfEq (by simp [omegaTwo])

/-- `ω·2` violates the finite height property. -/
theorem not_finiteHeight_omegaTwo (α β : ℕ → Triple Loc Val S) :
    ¬ (omegaTwo α β).FiniteHeight := by
  intro h
  have := h (.inr ⟨0⟩)
  have : Finite ℕ := Finite.of_injective
    (fun n : ℕ => (⟨.inl ⟨n⟩, trivial⟩ : (omegaTwo α β).below (.inr ⟨0⟩)))
    (fun a b hab => by
      injection hab with h₁
      injection h₁ with h₂
      injection h₂)
  exact not_finite ℕ

end Silmaril.Proofs.Semantics.SparcTso.Phased
