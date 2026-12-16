module

public import Silmaril.SSA.ImplementationMaps.Observation.Defs

/-! Identity expansion gives an auxiliary observation of blocked paths. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {a : S.Act} {c d : Tree S.R X} {w v : W}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem natural_op : Natural (𝔸 := 𝔸) (Tree.op : Code S S) :=
  fun π a => (Tree.smul_op π a).symm

theorem strict_some {O} : (strict M).step a w = some O ↔ M.step a w = some O ∧ O.Nonempty := by
  constructor
  · intro hs
    obtain ⟨_, _, o, ho⟩ := (collapse_some.mp hs).1
    obtain ⟨D, st, mem⟩ := exitsTo_op_iff.mp ho
    have k := Option.some.inj ((collapse_op st ⟨o, mem⟩).symm.trans hs)
    exact ⟨k ▸ st, k ▸ ⟨o, mem⟩⟩
  · exact fun ⟨st, h⟩ => collapse_op st h

private theorem strict_none :
    (strict M).step a w = none ↔ M.step a w = none ∨ M.step a w = some ∅ := by
  constructor
  · intro h
    cases st : M.step a w with
    | none => exact .inl rfl
    | some O =>
      have he : O = ∅ := Set.not_nonempty_iff_eq_empty.mp fun k =>
        Option.some_ne_none O ((strict_some.mpr ⟨st, k⟩).symm.trans h)
      exact .inr (congrArg some he)
  · intro h
    cases e : (strict M).step a w with
    | none => rfl
    | some O =>
      obtain ⟨st, k⟩ := strict_some.mp e
      rcases h with h | h
      · exact (Option.some_ne_none O (st.symm.trans h)).elim
      · exact (k.ne_empty (Option.some.inj (st.symm.trans h))).elim

theorem strict_step {B} : (strict M).Step c w B d v ↔ M.Step c w B d v := by
  constructor
  · rintro ⟨f, k, O, b, eq, st, rest⟩
    exact ⟨f, k, O, b, eq, (strict_some.mp st).1, rest⟩
  · rintro ⟨f, k, O, b, eq, st, mem, rest⟩
    exact ⟨f, k, O, b, eq, strict_some.mpr ⟨st, _, mem⟩, mem, rest⟩

theorem strict_reaches : (strict M).Reaches c w d v ↔ M.Reaches c w d v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl ..
    | step st _ ih => exact .step (strict_step.mp st) ih
  · intro h
    induction h with
    | refl => exact .refl ..
    | step st _ ih => exact .step (strict_step.mpr st) ih

theorem strict_faults : (strict M).Faults c w ↔ M.Faults c w ∨ M.Blocked c w := by
  unfold Faults Blocked
  simp only [strict_reaches, strict_none, and_or_left, exists_or]

theorem strict_out (he : M.Equivariant) (hi : M.NoInvent) {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hf : ¬ (strict M).Faults c w) :
    (strict M).out c w = M.out c w := by
  have e := pull_out he hi natural_op hs hf
  rwa [expand_id] at e

end SSA.Ref.ImplementationMaps.Proofs
