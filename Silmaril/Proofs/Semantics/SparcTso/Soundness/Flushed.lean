module

public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Order
public import Silmaril.Semantics.SparcTso.Unbuffer.Thms

/-!
# The flushing properties of `ω` for finite `P_TSO` pomsets

`Task.ptsoFlushed`: every finite `P ∈ P_TSO(p)` has an `ω` with `Balancing.Flushed`.
Each of the three properties is read off the matching `Lemma41` theorem of the `U`
topic, which holds for every `ω` of such a pomset.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

variable {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso) (hf : Finite P.E)
  (ω : Balancing P)

include h hf in
theorem forkFlushed_of_ptso : ω.ForkFlushed := by
  intro b a₂ a₃ hb _ _ h₂ h₃ hinc
  rw [Img.img_of_buf ω hb]
  exact Lemma41.flush_lt_fork h hf ω ⟨b, hb⟩ a₂ a₃ h₂ h₃ hinc

include h hf in
theorem joinFlushed_of_ptso : ω.JoinFlushed := by
  intro b a c hb _ _ hbc hac hinc
  rw [Img.img_of_buf ω hb]
  exact Lemma41.flush_lt_join h hf ω ⟨b, hb⟩ a c hinc hbc hac

include h hf in
theorem readComparable_of_ptso : ω.ReadComparable := by
  intro b r hb hr hbr
  have hw := Img.isWrite_img ω hb
  rw [Img.img_of_buf ω hb] at hw ⊢
  rcases Lemma41.flush_comparable h hf ω ⟨b, hb⟩ r hbr with he | hl | hl
  · exfalso
    rw [he] at hw
    revert hw hr; cases P.label r <;> simp [Act.IsWrite, Act.IsRead]
  · exact Or.inl hl
  · exact Or.inr hl

/-- Every finite `P ∈ P_TSO(p)` has a flushed `ω`; in fact every `ω` is flushed. -/
theorem ptsoFlushed_holds : Task.ptsoFlushed Loc Val := by
  intro p P h hf
  obtain ⟨ω⟩ := Lemma41.wellBalanced_of_finite h hf
  exact ⟨ω, forkFlushed_of_ptso h hf ω, joinFlushed_of_ptso h hf ω,
    readComparable_of_ptso h hf ω⟩

end Silmaril.Proofs.Semantics.SparcTso.Soundness
