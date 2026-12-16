module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.GhostMach.Thms
public import Silmaril.SSA.MixedSafety.Typed.Thms
public import Silmaril.SSA.MixedSafety.Relabel.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg SSA.RAV
open scoped ProdAlg Pointwise

variable {𝔸 M W I : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {S A : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (A.Ret k)]
  [NomSepAlg 𝔸 M] [NomSepAlg 𝔸 W] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  (N : Machine 𝔸 (S.withView 𝔸) M) (see : M → W) (M₀ : Machine 𝔸 A W)

/-- Exact ghost step for any projection to the observed state. The
auxiliary machine contributes no transitions at these kinds. -/
theorem ghost_reply (hW : NomSepAlg.W1 𝔸 W) (g : GKind I)
    (a : GKind.Arg 𝔸 El W g) (V : RA.View 𝔸) (m : M) :
    (ghostMach El N see M₀).step ⟨.inr g, (a, V)⟩ m =
      (reply El g a (see m)).map (fun b => {Res.mk ∅ ((b, V), m)}) := by
  rw [ghostMach_step_inr, thread_reply El hW]
  cases reply El g a (see m) with
  | none => rfl
  | some b => exact congrArg some (ghostOut_singleton V m b (see m))

/-- All representatives of a successful ghost step. -/
theorem ghost_step (hW : NomSepAlg.W1 𝔸 W) {g : GKind I}
    {a : GKind.Arg 𝔸 El W g} {V V' : RA.View 𝔸} {m m' : M}
    {B : Finset 𝔸} {b : GKind.Ret 𝔸 El g} :
    (ghostMach El N see M₀).ActStep ⟨.inr g, (a, V)⟩ m B (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧ reply El g a (see m) = some b := by
  have e := ghost_reply El N see M₀ hW g a V m
  cases hr : reply El g a (see m) with
  | none =>
    rw [hr] at e
    exact ⟨(fun ⟨_, he, _⟩ => by cases e.symm.trans he), fun h => by cases h.2.2.2⟩
  | some x =>
    rw [hr] at e
    refine (singleton_step e).trans ?_
    constructor
    · rintro ⟨rfl, he, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, he⟩
      cases Option.some.inj he
      exact ⟨rfl, rfl, rfl⟩

theorem stutters (hW : NomSepAlg.W1 𝔸 W) :
    RStutters (ghostMach El N see M₀) (IsGhostKind 𝔸 S El W) := by
  constructor
  · rintro (k | g) a V m B b V' m' hg hs
    · cases hg
    · obtain ⟨hB, hV, hm, _⟩ := (ghost_step El N see M₀ hW).mp hs
      exact ⟨hm, hV, hB⟩
  · rintro (k | g) a V m hg hn
    · cases hg
    · rw [ghost_reply El N see M₀ hW g a V m] at hn
      cases e : reply El g a (see m) with
      | none => rw [e] at hn; exact (hn rfl).elim
      | some b => exact ⟨b, (ghost_step El N see M₀ hW).mpr ⟨rfl, rfl, rfl, e⟩⟩

theorem viewGrows (hW : NomSepAlg.W1 𝔸 W) (hn : ViewGrows N) :
    ViewGrows (ghostMach El N see M₀) := by
  rintro (k | g) a V m B b V' m' hs
  · exact hn k a V m B b V' m' hs
  · rw [((ghost_step El N see M₀ hW).mp hs).2.1]

variable [∀ k, Nominal 𝔸 (S.Arg k)] {F X : Type} [Nominal 𝔸 F] [Nominal 𝔸 X]
  {sem : RSem 𝔸 M F} {E : XFam 𝔸 S M F} {Q : RPostQ 𝔸 M F X}
  {Z : RPostS 𝔸 M F} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : SSA.Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 M F}

end Silmaril.Proofs.SSA.MixedSafety
