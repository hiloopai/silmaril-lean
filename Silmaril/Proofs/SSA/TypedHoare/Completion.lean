module

public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Thms

/-! The argument uses Neel Krishnaswami's fresh step and support
lemmas and the coinductive criterion from his `Machine.exists_exit`.
Allow the finite support to grow by *all* names shown in a step. -/

public section

namespace Silmaril.SSA.TypedHoare.Completion.Proofs

open _root_.SSA SSA.Nom SSA.Machine

universe u

variable {A : Type*} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A X] {M : Machine A S W} {c d : Tree S.R X} {w v : W} {s : Finset A}

private theorem exits (hs : Supports (↑s : Set A) c) (hf : ¬ M.Faults c w)
    (hb : ¬ M.Blocked c w) (hn : ¬ M.Diverges c w) : ∃ B x w', M.Exits c w B x w' := by
  by_contra no
  let bad (t : Tree S.R X) (z : W) :=
    (∃ D : Finset A, Supports (↑D : Set A) t) ∧ ¬ M.Faults t z ∧ ¬ M.Blocked t z ∧
      ¬ ∃ B x z', M.Exits t z B x z'
  refine hn ⟨bad, ⟨⟨s, hs⟩, hf, hb, no⟩, ?_⟩
  rintro t z ⟨⟨D, hD⟩, nf, nb, ne⟩
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, k, rfl⟩
  · exact .inl rfl
  · exact (ne ⟨_, _, _, .ret x z⟩).elim
  · cases e : M.step a z with
    | none => exact (nf ⟨_, _, a, k, .refl _ _, rfl, e⟩).elim
    | some O =>
      rcases Set.eq_empty_or_nonempty O with rfl | hO
      · exact (nb ⟨_, _, a, k, .refl _ _, rfl, e⟩).elim
      obtain ⟨B, t', z', h⟩ := exists_step hD e hO
      exact .inr ⟨B, t', z', h, h.fs hD, fun f => nf (Halts.step h f),
        fun b => nb (Halts.step h b), fun ⟨_, _, _, ex⟩ => ne ⟨_, _, _, .step h ex⟩⟩

theorem after (hs : Supports (↑s : Set A) c) (hf : ¬ M.Faults c w)
    (hb : ¬ M.Blocked c w) (hn : ¬ M.Diverges c w) (hr : M.Reaches c w d v) :
    ∃ B x w', M.Exits d v B x w' := by
  induction hr generalizing s with
  | refl => exact exits hs hf hb hn
  | step h _ ih =>
    obtain ⟨D, hd⟩ := h.fs hs
    exact ih hd (fun f => hf (Halts.step h f)) (fun b => hb (Halts.step h b))
      (fun n => hn (Diverges.step h n))

end Silmaril.SSA.TypedHoare.Completion.Proofs
