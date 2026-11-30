module

public import Silmaril.Logic.Smt.NelsonOppen.Properties.Defs
import Silmaril.Logic.Smt.NelsonOppen.Glue
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Nat.Find

public section

namespace Silmaril.Logic.Smt.NelsonOppen.Properties.Proofs

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {n : Nat} {Γ : Fin n → S}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}

theorem finite_of_covers {A : S → Type} {ρ : ∀ i, A (Γ i)} (h : Covers ρ) (s : S) :
    Finite (A s) :=
  Finite.of_surjective _ (h s)

private theorem fiberValue_injective_of_realizes {A B : S → Type}
    {ρ : ∀ i, A (Γ i)} {σ : ∀ i, B (Γ i)} {a : Arrangement Γ}
    (hρ : a.Realizes ρ) (hσ : a.Realizes σ) (h : Covers ρ) (s : S) :
    Nonempty (A s ↪ B s) := by
  classical
  let choose : A s → Fiber Γ s := fun x => Classical.choose (h s x)
  have hchoose (x : A s) : fiberValue ρ (choose x) = x :=
    Classical.choose_spec (h s x)
  refine ⟨⟨fun x => fiberValue σ (choose x), ?_⟩⟩
  intro x y hxy
  have h' := (Arrangement.samePattern_of_realizes hρ hσ s (choose x) (choose y)).2 hxy
  rwa [hchoose x, hchoose y] at h'

private theorem satisfies_singleton {q : Query L.toFOL Γ} {M : FOL.Structure L.toFOL}
    {ρ : ∀ i, M.carrier (Γ i)} :
    Satisfies T [q.val] M ρ ↔ Models T M ∧ q.val.Holds M ρ := by
  simp [Satisfies]

private theorem satisfies_arrangement [DecidableEq S] {q : Query L.toFOL Γ}
    {a : Arrangement Γ} {M : FOL.Structure L.toFOL} {ρ : ∀ i, M.carrier (Γ i)} :
    Satisfies T [q.val, (Query.arrangement (L := L.toFOL) a).val] M ρ ↔
      Models T M ∧ q.val.Holds M ρ ∧ a.Realizes ρ := by
  let ar := Query.arrangement (L := L.toFOL) a
  have hAr := Query.holds_arrangement a M ρ
  constructor
  · intro h
    exact ⟨h.1, h.2 _ List.mem_cons_self, hAr.mp (h.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · rintro ⟨hT, hq, ha⟩
    refine ⟨hT, ?_⟩
    intro φ hφ
    rcases List.mem_cons.mp hφ with h | h
    · exact h ▸ hq
    · have e : φ = ar.val := List.mem_singleton.mp h
      exact e ▸ hAr.mpr ha

theorem ordinary_of_strong [DecidableEq S] {w : WitnessTransform L}
    (h : StronglyFinitelyWitnessable T w) : FinitelyWitnessable T w := by
  refine ⟨h.equivalent, ?_⟩
  intro n Γ q hs
  obtain ⟨M, ρ, hM⟩ := hs
  obtain ⟨hT, hq⟩ := satisfies_singleton.mp hM
  let f : ContextMap (extend Γ (w q).sorts) (extend Γ (w q).sorts) := fun i => ⟨i, rfl⟩
  have hrestrict {A : S → Type} (σ : ∀ i, A (extend Γ (w q).sorts i)) : restrict f σ = σ := rfl
  obtain ⟨a, ha⟩ := Arrangement.exists_realizes ρ
  have hs' : SideSat T _ [((w q).query.rename f).val, (Query.arrangement (L := L.toFOL) a).val] :=
    ⟨M, ρ, satisfies_arrangement.mpr
      ⟨hT, ((w q).query.holds_rename f M ρ).mpr (hrestrict ρ ▸ hq), ha⟩⟩
  obtain ⟨N, σ, hN, hw, hc⟩ := h.witnessed q f (fun _ _ e => e) a hs'
  exact ⟨N, σ, hN, hrestrict σ ▸ ((w q).query.holds_rename f N σ).mp hw.1, hc⟩

private theorem theory_reducts {P : FOL.Structure (L.sum R).toFOL}
    (h : Models (L := L.sum R) (FOL.Sentence.map (L.inl R) '' T ∪
      FOL.Sentence.map (L.inr R) '' U) P) :
    Models T ((FOL.Structure.reduct (L.inl R)).obj P) ∧
      Models U ((FOL.Structure.reduct (L.inr R)).obj P) :=
  ⟨fun φ hφ => (FOL.Sentence.holds_map (L.inl R) P φ).mp (h _ (Or.inl ⟨φ, hφ, rfl⟩)),
   fun ψ hψ => (FOL.Sentence.holds_map (L.inr R) P ψ).mp (h _ (Or.inr ⟨ψ, hψ, rfl⟩))⟩

private theorem singleton_reducts {q : Query L.toFOL Γ} {r : Query R.toFOL Γ}
    {P : FOL.Structure (L.sum R).toFOL} {ρ : ∀ i, P.carrier (Γ i)}
    (h : ∀ φ ∈ (List.append (α := FOL.Formula (L.sum R).toFOL Γ)
      ([q.val].map (FOL.Formula.map (L.inl R))) ([r.val].map (FOL.Formula.map (L.inr R)))),
      φ.Holds P ρ) :
    q.val.Holds ((FOL.Structure.reduct (L.inl R)).obj P) ρ ∧
      r.val.Holds ((FOL.Structure.reduct (L.inr R)).obj P) ρ := by
  exact ⟨(FOL.Formula.holds_map (L.inl R) P q.val ρ).mp
    (h _ (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self))),
    (FOL.Formula.holds_map (L.inr R) P r.val ρ).mp
      (h _ (List.mem_append_right _ (List.mem_map_of_mem List.mem_cons_self)))⟩

private theorem combinedSat_of_realizes {Φ : List (FOL.Formula L.toFOL Γ)}
    {Ψ : List (FOL.Formula R.toFOL Γ)} {a : Arrangement Γ}
    {M : FOL.Structure L.toFOL} {N : FOL.Structure R.toFOL}
    {ρ : ∀ i, M.carrier (Γ i)} {σ : ∀ i, N.carrier (Γ i)}
    (hM : Satisfies T Φ M ρ) (hN : Satisfies U Ψ N σ)
    (e : ∀ s, N.carrier s ≃ M.carrier s) (hρ : a.Realizes ρ) (hσ : a.Realizes σ) :
    CombinedSat T U Γ Φ Ψ := by
  obtain ⟨f, hf⟩ := Arrangement.exists_alignedEquiv_of_realizes e hσ hρ
  refine ⟨glue M N f, ρ, (models_glue_iff M N f T U).mpr ⟨hM.1, hN.1⟩, ?_⟩
  intro φ hφ
  rcases List.mem_append.mp hφ with h | h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact (formula_holds_glue_inl M N f q ρ).mpr (hM.2 q hq)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    rw [← funext hf]
    exact (formula_holds_glue_inr M N f q σ).mpr (hN.2 q hq)

theorem polite_transfer [DecidableEq S] {w : WitnessTransform L}
    (h : StronglyPolite T w) (q : Query L.toFOL Γ)
    {m : Nat} {Δ : Fin m → S} (f : ContextMap (extend Γ (w q).sorts) Δ)
    (hf : Function.Injective fun i => (f i).val) (r : Query R.toFOL Δ) (a : Arrangement Δ)
    (hLeft : SideSat T Δ [((w q).query.rename f).val, (Query.arrangement (L := L.toFOL) a).val])
    (hRight : SideSat U Δ [r.val, (Query.arrangement (L := R.toFOL) a).val]) :
    CombinedSat T U Δ [((w q).query.rename f).val] [r.val] := by
  obtain ⟨N, σ, hN⟩ := hRight
  obtain ⟨hU, hr, hσ⟩ := satisfies_arrangement.mp hN
  obtain ⟨M, ρ, hT, hq, hCover⟩ := h.witnesses.witnessed q f hf a hLeft
  have hρ := (Query.holds_arrangement a M ρ).mp hq.2
  obtain ⟨P, τ, hPT, hPq, ⟨e⟩⟩ :=
    h.smooth _ M ρ hT hq N.carrier (fiberValue_injective_of_realizes hρ hσ hCover)
  exact combinedSat_of_realizes (satisfies_singleton.mpr ⟨hPT, hPq.1⟩)
    (satisfies_singleton.mpr ⟨hU, hr⟩) (fun s => (e s).symm)
    ((Query.holds_arrangement a P τ).mp hPq.2) hσ

theorem polite_iff [DecidableEq S] {w : WitnessTransform L}
    (h : StronglyPolite T w) (q : Query L.toFOL Γ) (r : Query R.toFOL Γ) :
    CombinedSat T U Γ [q.val] [r.val] ↔
      ∃ a ∈ Arrangement.enumerate (extend Γ (w q).sorts),
        SideSat T _ [(w q).query.val, (Query.arrangement (L := L.toFOL) a).val] ∧
        SideSat U _ [(r.rename (oldVars Γ (w q).sorts)).val,
          (Query.arrangement (L := R.toFOL) a).val] := by
  let f := oldVars Γ (w q).sorts
  let r' := r.rename f
  constructor
  · rintro ⟨P, ρ, hP, hQueries⟩
    let ML := (FOL.Structure.reduct (L.inl R)).obj P
    let MR := (FOL.Structure.reduct (L.inr R)).obj P
    obtain ⟨hT, hU⟩ := theory_reducts hP
    obtain ⟨hq, hr⟩ := singleton_reducts (q := q) (r := r) hQueries
    obtain ⟨σ, hσ, hw⟩ := (h.witnesses.equivalent q ML ρ hT).mp hq
    obtain ⟨a, ha, hReal⟩ := Arrangement.exists_mem_enumerate_realizes σ
    have hr' : r'.val.Holds MR σ := (r.holds_rename f MR σ).mpr (hσ.symm ▸ hr)
    exact ⟨a, ha, ⟨ML, σ, satisfies_arrangement.mpr ⟨hT, hw, hReal⟩⟩,
      ⟨MR, σ, satisfies_arrangement.mpr ⟨hU, hr', hReal⟩⟩⟩
  · rintro ⟨a, _, hL, hR⟩
    let idVars : ContextMap (extend Γ (w q).sorts) (extend Γ (w q).sorts) := fun i => ⟨i, rfl⟩
    have hL' : SideSat T _ [((w q).query.rename idVars).val,
        (Query.arrangement (L := L.toFOL) a).val] := by
      obtain ⟨M, σ, hM⟩ := hL
      obtain ⟨hT, hw, hReal⟩ := satisfies_arrangement.mp hM
      exact ⟨M, σ, satisfies_arrangement.mpr
        ⟨hT, ((w q).query.holds_rename idVars M σ).mpr hw, hReal⟩⟩
    obtain ⟨P, σ, hP, hQueries⟩ := polite_transfer h q idVars (fun _ _ e => e) r' a hL' hR
    let ML := (FOL.Structure.reduct (L.inl R)).obj P
    let MR := (FOL.Structure.reduct (L.inr R)).obj P
    obtain ⟨hT, _⟩ := theory_reducts hP
    obtain ⟨hw', hr'⟩ := singleton_reducts (q := (w q).query.rename idVars) (r := r') hQueries
    have hw := ((w q).query.holds_rename idVars ML σ).mp hw'
    have hq := (h.witnesses.equivalent q ML (restrict f σ) hT).mpr ⟨σ, rfl, hw⟩
    have hr := (r.holds_rename f MR σ).mp hr'
    refine ⟨P, restrict f σ, hP, ?_⟩
    intro φ hφ
    rcases List.mem_append.mp hφ with hφ | hφ
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
      obtain rfl := List.mem_singleton.mp hψ
      exact (FOL.Formula.holds_map (L.inl R) P q.val _).mpr hq
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
      obtain rfl := List.mem_singleton.mp hψ
      exact (FOL.Formula.holds_map (L.inr R) P r.val _).mpr hr

section SingleSort

variable {L R : Language Unit} {Γ : Fin n → Unit}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}

theorem exists_minimum (h : StablyFinite T) (q : Query L.toFOL Γ)
    (hs : SideSat T Γ [q.val]) : ∃ size, IsMinimum T q size := by
  classical
  let P (size : Nat) := SatOn (fun _ => Fin size) T Γ [q.val]
  have hP : ∃ size, P size := by
    obtain ⟨M, ρ, hM, hq, hFin⟩ := h q hs
    let _ := hFin
    exact ⟨Nat.card (M.carrier ()), M, ρ, satisfies_singleton.mpr ⟨hM, hq⟩,
      ⟨fun | () => Finite.equivFin _⟩⟩
  refine ⟨Nat.find hP, ?_, ?_⟩
  · obtain ⟨M, ρ, hM, ⟨e⟩⟩ := Nat.find_spec hP
    exact ⟨M, ρ, (satisfies_singleton.mp hM).1, (satisfies_singleton.mp hM).2, ⟨e ()⟩⟩
  · intro M ρ hM hq
    rcases finite_or_infinite (M.carrier ()) with hFin | hInf
    · let _ := hFin
      let e := Finite.equivFin (M.carrier ())
      have hSize : P (Nat.card (M.carrier ())) :=
        ⟨M, ρ, satisfies_singleton.mpr ⟨hM, hq⟩, ⟨fun | () => e⟩⟩
      exact ⟨(Fin.castLEEmb (Nat.find_min' hP hSize)).trans e.symm.toEmbedding⟩
    · let _ := hInf
      exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding _)⟩

theorem minimum_iff_satOn (h : Smooth T) (q : Query L.toFOL Γ) {size : Nat}
    (hmin : IsMinimum T q size) (C : Unit → Type) :
    SatOn C T Γ [q.val] ↔ Nonempty (Fin size ↪ C ()) := by
  constructor
  · rintro ⟨M, ρ, hM, ⟨e⟩⟩
    obtain ⟨hT, hq⟩ := satisfies_singleton.mp hM
    exact (hmin.lowerBound M ρ hT hq).map fun emb => emb.trans (e ()).toEmbedding
  · rintro ⟨emb⟩
    obtain ⟨M, ρ, hM, hq, ⟨e⟩⟩ := hmin.attained
    obtain ⟨N, σ, hN, hσ, hEquiv⟩ :=
      h q M ρ hM hq C (fun | () => ⟨e.toEmbedding.trans emb⟩)
    exact ⟨N, σ, satisfies_singleton.mpr ⟨hN, hσ⟩, hEquiv⟩

theorem shiny_iff (h : Shiny T) (q : Query L.toFOL Γ) (r : Query R.toFOL Γ) :
    CombinedSat T U Γ [q.val] [r.val] ↔
      ∃ a ∈ Arrangement.enumerate Γ,
        SideSat T Γ [(q.and (Query.arrangement (L := L.toFOL) a)).val] ∧
        SideSatAtLeast (h.minimum.size (q.and (Query.arrangement (L := L.toFOL) a))) U Γ
          [r.val, (Query.arrangement (L := R.toFOL) a).val] := by
  constructor
  · rintro ⟨P, ρ, hP, hQueries⟩
    let ML := (FOL.Structure.reduct (L.inl R)).obj P
    let MR := (FOL.Structure.reduct (L.inr R)).obj P
    obtain ⟨hT, hU⟩ := theory_reducts hP
    obtain ⟨hq, hr⟩ := singleton_reducts (q := q) (r := r) hQueries
    obtain ⟨a, ha, hReal⟩ := Arrangement.exists_mem_enumerate_realizes ρ
    have hqa : (q.and (Query.arrangement (L := L.toFOL) a)).val.Holds ML ρ :=
      ⟨hq, (Query.holds_arrangement a ML ρ).mpr hReal⟩
    have hs : SideSat T Γ [(q.and (Query.arrangement (L := L.toFOL) a)).val] :=
      ⟨ML, ρ, satisfies_singleton.mpr ⟨hT, hqa⟩⟩
    exact ⟨a, ha, hs, MR, ρ, satisfies_arrangement.mpr ⟨hU, hr, hReal⟩,
      (h.minimum.correct _ hs).lowerBound ML ρ hT hqa⟩
  · rintro ⟨a, _, hLeft, N, σ, hN, hSize⟩
    obtain ⟨hU, hr, hReal⟩ := satisfies_arrangement.mp hN
    obtain ⟨M, ρ, hM, ⟨e⟩⟩ :=
      (minimum_iff_satOn h.smooth _ (h.minimum.correct _ hLeft) N.carrier).mpr hSize
    obtain ⟨hT, hqa⟩ := satisfies_singleton.mp hM
    exact combinedSat_of_realizes (satisfies_singleton.mpr ⟨hT, hqa.1⟩)
      (satisfies_singleton.mpr ⟨hU, hr⟩) (fun s => (e s).symm)
      ((Query.holds_arrangement a M ρ).mp hqa.2) hReal

end SingleSort

end Silmaril.Logic.Smt.NelsonOppen.Properties.Proofs
