module

public import Silmaril.SSA.MixedSafety.Reply.Defs
public import Silmaril.SSA.MixedSafety.Visibility.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety

open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg SSA.RAV
open scoped ProdAlg

variable {𝔸 W Y : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Y]
  {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem read_some {P : Fam 𝔸 Y W} {w : W} {b : Y} :
    read P w = some b ↔ P.Functional ∧ Reads P w b := by
  unfold Silmaril.SSA.MixedSafety.read
  split
  next h =>
    constructor
    · intro e
      exact ⟨h.1, (Option.some.inj e) ▸ h.2.choose_spec⟩
    · rintro ⟨_, r, p, hj, hp⟩
      obtain ⟨r', p', hj', hp'⟩ := h.2.choose_spec
      exact congrArg some (h.1 hj' hj hp' hp)
  next h =>
    exact ⟨(fun e => by cases e), fun hb => (h ⟨hb.1, b, hb.2⟩).elim⟩

omit [Infinite 𝔸] in
/-- Exact criterion for all replies and faults to survive cell erasure. -/
theorem visible_iff {C : Type} [NomSepAlg 𝔸 C] {P : Fam 𝔸 Y (W × C)} (hf : P.Functional) :
    Visible P ↔ ∀ w c, read P (w, c) = read P (w, emp) := by
  constructor
  · intro hv w c
    apply Option.ext
    intro b
    rw [read_some, read_some, reads_iff hv]
  · intro he h c b hb
    exact (read_some.mp ((he h c).symm.trans (read_some.mpr ⟨hf, hb⟩))).2

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Ret k)] {M₀ : Machine 𝔸 S W}

/-- Normal form for the actual thread step. There is never an empty
set of outcomes at a ghost kind. -/
theorem thread_reply (hW : NomSepAlg.W1 𝔸 W) (g : GKind I) (a : GKind.Arg 𝔸 El W g) (w : W) :
    (M₀.withGhostTD16 El).step ⟨.inr g, a⟩ w =
      (reply El g a w).map (fun b => {Res.mk ∅ (b, w)}) := by
  cases g with
  | inhale _ | exhale _ | new =>
    apply Machine.only_step_not
    exact id
  | observe i =>
    change Fam 𝔸 (El i) W at a
    change _ = (read a w).map _
    cases he : read a w with
    | none =>
      by_contra h
      obtain ⟨hf, b, hb⟩ := observe_enabled.mp h
      cases he.symm.trans (read_some.mpr ⟨hf, hb⟩)
    | some b =>
      obtain ⟨hf, r, p, hj, hp⟩ := read_some.mp he
      have h := Machine.only_step_of (M := M₀.withGhost El) (𝒜 := Machine.TStepD16 𝔸 S El W)
        (a := ⟨.inr (.observe i), a⟩) hf w
      exact h.trans ((congrArg orFault (observeSet_eq hf hj hp hW)).trans (orFault_singleton _))

/-- The quotient does not create hidden outcomes or change the memory. -/
theorem ghostOut_singleton {M : Type} [NomSepAlg 𝔸 M] (V : RA.View 𝔸) (m : M) (b : Y) (w : W) :
    ghostOut V m {Res.mk ∅ (b, w)} = {Res.mk ∅ ((b, V), m)} := by
  ext o
  constructor
  · rintro ⟨B, y, s, he, hV, hm, rfl⟩
    obtain ⟨eq, hd⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.mp he)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    apply Res.mk_eq_mk_empty
    simp only [supp_prod, Finset.disjoint_union_right] at hd ⊢
    exact ⟨⟨hd.1, hV⟩, hm⟩
  · rintro rfl
    exact ⟨∅, b, w, rfl, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩

end Silmaril.Proofs.SSA.MixedSafety
