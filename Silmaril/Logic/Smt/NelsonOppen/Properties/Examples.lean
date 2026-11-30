module

import Silmaril.Logic.Smt.NelsonOppen.Properties.Thms
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Nat.Find
meta import Mathlib.Data.Nat.Find
meta import Mathlib.Data.Fintype.Pi
meta import Silmaril.Logic.Institution.Examples.Equational

/-! # Equality with nonempty carriers and a component with three distinct constants -/

namespace Silmaril.Logic.Smt.NelsonOppen.Properties.Examples

open Silmaril.Logic.Institution.Examples
open scoped Properties

private def equality : Language Unit where
  Op _ _ _ := Empty
  Rel _ _ := Empty

private abbrev equalityModel (C : Unit → Type) : FOL.Structure equality.toFOL where
  carrier := C
  op o _ := o.elim
  rel r _ := r.elim

private def nonemptySentence : FOL.Sentence equality.toFOL :=
  ⟨Fin.elim0, .not (.all (Δ := fun _ : Fin 1 => ()) (funext fun i => i.elim0) (.not .tt))⟩

private def equalityTheory : Set (FOL.Sentence equality.toFOL) := {nonemptySentence}

private theorem models_equality (M : FOL.Structure equality.toFOL) :
    Models equalityTheory M ↔ Nonempty (M.carrier ()) := by
  have hSentence : nonemptySentence.Holds M ↔ Nonempty (M.carrier ()) := by
    change (¬ ∀ ρ : Fin 1 → M.carrier (), (∀ i : Fin 0, HEq (ρ i.succ) (i.elim0 : M.carrier ())) →
      ¬ True) ↔ Nonempty (M.carrier ())
    constructor
    · intro h
      by_contra hEmpty
      exact h fun ρ _ _ => hEmpty ⟨ρ 0⟩
    · rintro ⟨x⟩ h
      exact h (fun _ => x) (fun i => i.elim0) trivial
  exact ⟨fun h => hSentence.mp (h _ rfl),
    fun h φ hφ => (Set.mem_singleton_iff.mp hφ).symm ▸ hSentence.mpr h⟩

private def variableOf {n : Nat} {Γ : Fin n → Unit} {s : Unit}
    (t : EQ.Term equality.toFOL.toSignature Γ s) : Fiber Γ s :=
  match t with
  | .var i => ⟨i, rfl⟩
  | .app o _ => o.elim

private theorem eval_variableOf {n : Nat} {Γ : Fin n → Unit}
    (M : FOL.Structure equality.toFOL) (ρ : ∀ i, M.carrier (Γ i))
    {s : Unit} : (t : EQ.Term equality.toFOL.toSignature Γ s) →
      t.eval M.toAlgebra ρ = fiberValue ρ (variableOf t)
  | .var _ => rfl
  | .app o _ => o.elim

private theorem holds_samePattern {n : Nat} {Γ : Fin n → Unit}
    {M N : FOL.Structure equality.toFOL} {ρ : ∀ i, M.carrier (Γ i)}
    {σ : ∀ i, N.carrier (Γ i)} (h : Arrangement.SamePattern ρ σ) :
    ∀ (φ : FOL.Formula equality.toFOL Γ), QuantifierFree φ → (φ.Holds M ρ ↔ φ.Holds N σ)
  | .eq t u, _ =>
    (congrArg₂ Eq (eval_variableOf M ρ t) (eval_variableOf M ρ u)).to_iff.trans
      ((h _ (variableOf t) (variableOf u)).trans
        (congrArg₂ Eq (eval_variableOf N σ t) (eval_variableOf N σ u)).to_iff.symm)
  | .rel o _, _ => o.elim
  | .tt, _ => Iff.rfl
  | .not φ, hφ => not_congr (holds_samePattern h φ hφ)
  | .and φ ψ, hφψ => and_congr (holds_samePattern h φ hφψ.1) (holds_samePattern h ψ hφψ.2)
  | .all .., hφ => False.elim hφ

private theorem embedding_samePattern {n : Nat} {Γ : Fin n → Unit}
    {A B : Unit → Type} (e : ∀ s, A s ↪ B s) (ρ : ∀ i, A (Γ i)) :
    Arrangement.SamePattern ρ (fun i => e (Γ i) (ρ i)) := by
  intro s i j
  have hf (i : Fiber Γ s) :
      fiberValue (A := B) (fun k => e (Γ k) (ρ k)) i = e s (fiberValue ρ i) := by
    obtain ⟨k, hk⟩ := i
    subst s
    rfl
  rw [hf i, hf j]
  exact ⟨congrArg (e s), fun h => (e s).injective h⟩

private theorem equality_smooth : Smooth equalityTheory := by
  intro n Γ q M ρ hM hq C hC
  let e := fun s => (hC s).some
  let N := equalityModel C
  let σ := fun i => e (Γ i) (ρ i)
  exact ⟨N, σ, (models_equality N).mpr ((models_equality M).mp hM |>.map (e ())),
    (holds_samePattern (embedding_samePattern e ρ) q.val q.property).mp hq,
    ⟨fun s => Equiv.refl (C s)⟩⟩

-- The fresh variable makes the witness context nonempty even on a closed input.
private def equalityWitness : WitnessTransform equality := fun {_ Γ} q =>
  let Θ : Fin 1 → Unit := fun _ => ()
  let x := Arrangement.fiberTerm (Sg := equality.toFOL) (freshVars Γ Θ 0)
  ⟨1, Θ, (q.rename (oldVars Γ Θ)).and ⟨.eq x x, trivial⟩⟩

private theorem equality_strongWitnesses : StronglyFinitelyWitnessable equalityTheory equalityWitness := by
  constructor
  · intro n Γ q M ρ hM
    constructor
    · intro hq
      obtain ⟨x⟩ := (models_equality M).mp hM
      let σ := appendAssignment (Θ := fun _ : Fin 1 => ()) ρ (fun _ => x)
      have hσ := restrict_appendAssignment ρ (Θ := fun _ : Fin 1 => ()) (fun _ => x)
      exact ⟨σ, hσ, (q.holds_rename (oldVars Γ _) M σ).mpr (hσ.symm ▸ hq), rfl⟩
    · rintro ⟨σ, hσ, hq, _⟩
      exact hσ ▸ (q.holds_rename (oldVars Γ _) M σ).mp hq
  · intro n m Γ Δ q f _ a hs
    obtain ⟨M, ρ, hM⟩ := hs
    let w := (equalityWitness q).query.rename f
    have hw : w.val.Holds M ρ := hM.2 _ List.mem_cons_self
    have ha := (Query.holds_arrangement a M ρ).mp
      (hM.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    let N := equalityModel (fun s => Quotient (a.setoid s))
    let σ := a.classAssignment
    have hσ := a.realizes_classAssignment
    let i := f ((freshVars Γ (fun _ : Fin 1 => ())) 0).val
    have hN : Models equalityTheory N := (models_equality N).mpr
      ⟨⟦⟨i.val, Subsingleton.elim _ _⟩⟧⟩
    refine ⟨N, σ, hN, ⟨?_, (Query.holds_arrangement a N σ).mpr hσ⟩, ?_⟩
    · exact (holds_samePattern (Arrangement.samePattern_of_realizes ha hσ) w.val w.property).mp hw
    · intro s x
      obtain ⟨j, rfl⟩ := Quotient.exists_rep x
      refine ⟨j, ?_⟩
      obtain ⟨j, hj⟩ := j
      subst s
      rfl

private theorem equality_polite : StronglyPolite equalityTheory equalityWitness :=
  ⟨equality_smooth, equality_strongWitnesses⟩

private theorem equality_has_covered_model {n : Nat} {Γ : Fin n → Unit}
    (q : Query equality.toFOL Γ) (hs : SideSat equalityTheory Γ [q.val]) :
    FinitelyWitnessed equalityTheory (equalityWitness q).query := by
  obtain ⟨M, ρ, hM⟩ := hs
  obtain ⟨σ, _, hσ⟩ :=
    (equality_strongWitnesses.equivalent q M ρ hM.1).mp (hM.2 _ List.mem_cons_self)
  exact equality_strongWitnesses.ordinary.witnessed q
    ⟨M, σ, hM.1, fun _ hφ => (List.mem_singleton.mp hφ).symm ▸ hσ⟩

private theorem equality_stablyFinite : StablyFinite equalityTheory := by
  intro n Γ q hs
  obtain ⟨M, σ, hM, hσ, hCover⟩ := equality_has_covered_model q hs
  let ρ := restrict (oldVars Γ (equalityWitness q).sorts) σ
  exact ⟨M, ρ, hM, (equality_strongWitnesses.equivalent q M ρ hM).mpr ⟨σ, rfl, hσ⟩,
    finite_of_covers hCover ()⟩

private def decideHolds {n size : Nat} {Γ : Fin n → Unit} (ρ : Fin n → Fin size) :
    (φ : FOL.Formula equality.toFOL Γ) → QuantifierFree φ →
      Decidable (φ.Holds (equalityModel (fun _ => Fin size)) ρ)
  | .eq t u, _ =>
    let M := equalityModel (fun _ => Fin size)
    inferInstanceAs (Decidable (t.eval M.toAlgebra ρ = u.eval M.toAlgebra ρ))
  | .rel o _, _ => o.elim
  | .tt, _ => isTrue trivial
  | .not φ, h => @instDecidableNot _ (decideHolds ρ φ h)
  | .and φ ψ, h => @instDecidableAnd _ _ (decideHolds ρ φ h.1) (decideHolds ρ ψ h.2)
  | .all .., h => False.elim h

private def candidate {n : Nat} {Γ : Fin n → Unit}
    (q : Query equality.toFOL Γ) (size : Nat) : Prop :=
  0 < size ∧ ∃ ρ : Fin n → Fin size, q.val.Holds (equalityModel (fun _ => Fin size)) ρ

private instance {n : Nat} {Γ : Fin n → Unit} (q : Query equality.toFOL Γ) (size : Nat) :
    Decidable (candidate q size) := by
  letI (ρ : Fin n → Fin size) := decideHolds ρ q.val q.property
  unfold candidate
  infer_instance

private theorem candidate_of_equiv {n size : Nat} {Γ : Fin n → Unit}
    {q : Query equality.toFOL Γ} {M : FOL.Structure equality.toFOL}
    {ρ : ∀ i, M.carrier (Γ i)} (hM : Models equalityTheory M) (hq : q.val.Holds M ρ)
    (e : M.carrier () ≃ Fin size) : candidate q size := by
  let e' : ∀ s, M.carrier s ↪ Fin size := fun | () => e.toEmbedding
  obtain ⟨x⟩ := (models_equality M).mp hM
  exact ⟨Nat.zero_lt_of_lt (e x).isLt, fun i => e' (Γ i) (ρ i),
    (holds_samePattern (embedding_samePattern e' ρ) q.val q.property).mp hq⟩

private theorem exists_small_candidate {n : Nat} {Γ : Fin n → Unit}
    (q : Query equality.toFOL Γ) (hs : SideSat equalityTheory Γ [q.val]) :
    ∃ size ≤ n + 1, candidate q size := by
  obtain ⟨M, σ, hM, hσ, hCover⟩ := equality_has_covered_model q hs
  let _ := finite_of_covers hCover ()
  let e := Finite.equivFin (M.carrier ())
  let ρ := restrict (oldVars Γ (equalityWitness q).sorts) σ
  have hq := (equality_strongWitnesses.equivalent q M ρ hM).mpr ⟨σ, rfl, hσ⟩
  refine ⟨Nat.card (M.carrier ()), ?_, candidate_of_equiv hM hq e⟩
  have hBound := Nat.card_le_card_of_surjective _ (hCover ())
  exact hBound.trans ((Finite.card_subtype_le _).trans_eq (Nat.card_fin (n + 1)))

-- Search the positive finite sizes. The final sentinel makes the function total.
private theorem searchEnds {n : Nat} {Γ : Fin n → Unit} (q : Query equality.toFOL Γ) :
    ∃ size, size = n + 2 ∨ candidate q size :=
  ⟨n + 2, Or.inl rfl⟩

private def equalityMinimumSize {n : Nat} {Γ : Fin n → Unit} (q : Query equality.toFOL Γ) : Nat :=
  Nat.find (searchEnds q)

private def equalityMinimum : MinimumProcedure equalityTheory where
  size := equalityMinimumSize
  correct q hs := by
    obtain ⟨small, hBound, hSmall⟩ := exists_small_candidate q hs
    have hLimit := (Nat.find_min' (searchEnds q) (Or.inr hSmall)).trans hBound
    have hCandidate : candidate q (equalityMinimumSize q) := by
      rcases Nat.find_spec (searchEnds q) with h | h
      · exact False.elim (Nat.not_succ_le_self _ (h ▸ hLimit))
      · exact h
    obtain ⟨p, hp⟩ := equality_stablyFinite.exists_minimum q hs
    obtain ⟨M, ρ, hM, hq, ⟨e⟩⟩ := hp.attained
    have hLe : equalityMinimumSize q ≤ p :=
      Nat.find_min' (searchEnds q) (Or.inr (candidate_of_equiv hM hq e))
    obtain ⟨hPos, σ, hσ⟩ := hCandidate
    let N := equalityModel (fun _ => Fin (equalityMinimumSize q))
    refine ⟨⟨N, σ, (models_equality N).mpr ⟨⟨0, hPos⟩⟩, hσ, ⟨Equiv.refl _⟩⟩, ?_⟩
    intro K τ hK hτ
    exact (hp.lowerBound K τ hK hτ).map fun emb => (Fin.castLEEmb hLe).trans emb

private def equalityShiny : Shiny equalityTheory :=
  ⟨fun M => (models_equality M).mp, equality_smooth, equality_stablyFinite, equalityMinimum⟩

private def constants : Language Unit where
  Op _ _ _ := Fin 3
  Rel _ _ := Empty

private abbrev threeElements : FOL.Structure constants.toFOL where
  carrier _ := Fin 3
  op o _ := o
  rel r _ := r.elim

private def c {n : Nat} {Γ : Fin n → Unit} (i : Fin 3) :
    EQ.Term constants.toFOL.toSignature Γ () :=
  .app (n := 0) (w := Fin.elim0) i (fun j => j.elim0)

private abbrev twoVars : Fin 2 → Unit := fun _ => ()

private def distinctVars : Query equality.toFOL twoVars :=
  ⟨.not (.eq (s := ()) (.var (0 : Fin 2)) (.var (1 : Fin 2))), by
    change True
    trivial⟩

private def distinctConstants : Query constants.toFOL twoVars :=
  ⟨.and (.not (.eq (c 0) (c 1))) (.and (.not (.eq (c 0) (c 2))) (.not (.eq (c 1) (c 2)))),
    trivial, trivial, trivial⟩

private def closedTruth : Query equality.toFOL (fun i : Fin 0 => i.elim0) :=
  ⟨.tt, trivial⟩

/-- info: 1 -/
#guard_msgs in
#eval equalityShiny.minimum.size closedTruth

/-- info: 2 -/
#guard_msgs in
#eval equalityShiny.minimum.size distinctVars

-- A local model can shrink to two witnessed classes. The other query requires three elements.
-- The combination theorem expands the left model to the right cardinality before gluing.
private theorem polite_combines : CombinedSat equalityTheory (∅ : Set (FOL.Sentence constants.toFOL)) twoVars
    [distinctVars.val] [distinctConstants.val] := by
  apply (combinedSat_iff_polite equality_polite distinctVars distinctConstants).mpr
  let M := equalityModel (fun _ => Fin 3)
  let ρ : (i : Fin 2) → Fin 3 := fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  let Θ : Fin 1 → Unit := fun _ => ()
  let σ := appendAssignment (A := fun _ => Fin 3) (Γ := twoVars) (Θ := Θ) ρ (fun _ => 0)
  obtain ⟨a, ha, hReal⟩ :=
    Arrangement.exists_mem_enumerate_realizes (A := fun _ => Fin 3) (Γ := extend twoVars Θ) σ
  refine ⟨a, ha, ⟨M, σ, (models_equality M).mpr ⟨0⟩, ?_⟩, ⟨threeElements, σ, ?_, ?_⟩⟩
  · intro φ hφ
    rcases List.mem_cons.mp hφ with h | h
    · subst φ
      refine ⟨(distinctVars.holds_rename (oldVars twoVars Θ) M σ).mpr ?_, rfl⟩
      have hσ : restrict (A := fun _ => Fin 3) (oldVars twoVars Θ) σ = ρ :=
        restrict_appendAssignment (A := fun _ => Fin 3) (Γ := twoVars) (Θ := Θ) ρ (fun _ => 0)
      have hρ : distinctVars.val.Holds M ρ := by
        change (0 : Fin 3) ≠ 1
        decide
      exact hσ.symm ▸ hρ
    · obtain rfl := List.mem_singleton.mp h
      exact (Query.holds_arrangement a M σ).mpr hReal
  · exact fun _ h => False.elim h
  · intro φ hφ
    rcases List.mem_cons.mp hφ with h | h
    · subst φ
      apply (distinctConstants.holds_rename (oldVars twoVars Θ) threeElements σ).mpr
      change ((0 : Fin 3) ≠ 1) ∧ ((0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 2)
      decide
    · obtain rfl := List.mem_singleton.mp h
      exact (Query.holds_arrangement a threeElements σ).mpr hReal

-- The same two components also combine by the checked single-sorted minimum criterion.
private theorem shiny_combines : CombinedSat equalityTheory
    (∅ : Set (FOL.Sentence constants.toFOL)) twoVars [distinctVars.val] [distinctConstants.val] := by
  apply (combinedSat_iff_shiny equalityShiny distinctVars distinctConstants).mpr
  let M := equalityModel (fun _ => Fin 2)
  let ρ : Fin 2 → Fin 2 := id
  let e := Fin.castLEEmb (show 2 ≤ 3 by decide)
  let σ : Fin 2 → Fin 3 := e ∘ ρ
  obtain ⟨a, ha, hReal⟩ :=
    Arrangement.exists_mem_enumerate_realizes (A := fun _ => Fin 2) (Γ := twoVars) ρ
  let q := distinctVars.and (Query.arrangement (L := equality.toFOL) a)
  have hM : Models equalityTheory M := (models_equality M).mpr ⟨(0 : Fin 2)⟩
  have hq : q.val.Holds M ρ := ⟨by change (0 : Fin 2) ≠ 1; decide,
    (Query.holds_arrangement a M ρ).mpr hReal⟩
  have hs : SideSat equalityTheory twoVars [q.val] :=
    ⟨M, ρ, hM, fun _ hφ => (List.mem_singleton.mp hφ).symm ▸ hq⟩
  have hσ : a.Realizes (A := fun _ => Fin 3) σ := by
    intro s i j
    exact (hReal s i j).trans (embedding_samePattern (fun _ => e) ρ s i j)
  refine ⟨a, ha, hs, threeElements, σ, ⟨fun _ h => False.elim h, ?_⟩, ?_⟩
  · intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · change ((0 : Fin 3) ≠ 1) ∧ ((0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 2)
      decide
    · obtain rfl := List.mem_singleton.mp hφ
      exact (Query.holds_arrangement a threeElements σ).mpr hσ
  · exact ((equalityShiny.minimum.correct q hs).lowerBound M ρ hM hq).map fun emb => emb.trans e

/-- info: '_private.Silmaril.Logic.Smt.NelsonOppen.Properties.Examples.0.Silmaril.Logic.Smt.NelsonOppen.Properties.Examples.equality_polite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equality_polite

/-- info: '_private.Silmaril.Logic.Smt.NelsonOppen.Properties.Examples.0.Silmaril.Logic.Smt.NelsonOppen.Properties.Examples.equalityShiny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equalityShiny

/-- info: '_private.Silmaril.Logic.Smt.NelsonOppen.Properties.Examples.0.Silmaril.Logic.Smt.NelsonOppen.Properties.Examples.polite_combines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polite_combines

/-- info: '_private.Silmaril.Logic.Smt.NelsonOppen.Properties.Examples.0.Silmaril.Logic.Smt.NelsonOppen.Properties.Examples.shiny_combines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shiny_combines

end Silmaril.Logic.Smt.NelsonOppen.Properties.Examples
