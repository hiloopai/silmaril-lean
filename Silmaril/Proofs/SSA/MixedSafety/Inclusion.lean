module

public import Silmaril.SSA.MixedSafety.Inclusion.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] {S : ActSig.{0}} {I : Type} (El : I → Type)
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ i, Nominal 𝔸 (El i)]
  {H C : Type} [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C]

theorem heapIncl_inj : (heapIncl 𝔸 S El H C).Inj := by
  have hinj (i : I) : Function.Injective (liftHeap C : Fam 𝔸 (El i) H → _) :=
    Function.LeftInverse.injective slice_liftHeap
  refine ⟨Function.injective_id, ?_⟩
  rintro (k | g)
  · exact Function.injective_id
  · cases g <;> first | exact Function.injective_id | exact hinj _

variable [Infinite 𝔸] {M : Type} [NomSepAlg 𝔸 M]
  {A B : ActSig.{0}} [∀ k, Nominal 𝔸 (A.Ret k)] [∀ k, Nominal 𝔸 (B.Ret k)]
  (N : Machine 𝔸 (S.withView 𝔸) M) (H₀ : Machine 𝔸 A H) (C₀ : Machine 𝔸 B (H × C))
  (see : M → H) (cells : M → C)

private theorem image_back {α : Type} (f : α → α) {x y : Option (Set α)}
    (he : x = y) (hf : ∀ a, f a = a) : x.map (fun O => f '' O) = y := by
  rw [show f = id from funext hf, he]
  cases y <;> simp

/-- Exact restriction, even if the projection supplies arbitrary cells.
Lifted tests ignore them. This compares the full outcome sets. -/
theorem heap_restrict (hh : NomSepAlg.W1 𝔸 H) (hc : NomSepAlg.W1 𝔸 C) :
    (ghostMach El N (fun m => (see m, cells m)) C₀).restrict (heapIncl 𝔸 S El H C).withView =
      ghostMach El N see H₀ := by
  have extStep : ∀ {P Q : Machine 𝔸 ((ghostSig 𝔸 S El H).withView 𝔸) M},
      P.step = Q.step → P = Q := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl
  apply extStep
  funext a m
  rcases a with ⟨k | g, v, V⟩
  · refine image_back _ rfl ?_
    intro o
    induction o using Res.ind with | h D b => rfl
  · have hReply : reply El g (liftArg 𝔸 El H C g v) (see m, cells m) = reply El g v (see m) := by
      cases g <;> first | rfl | exact liftHeap_read v _ _
    have hs : (ghostMach El N (fun m => (see m, cells m)) C₀).step
        ⟨.inr g, (liftArg 𝔸 El H C g v, V)⟩ m =
        (ghostMach El N see H₀).step ⟨.inr g, (v, V)⟩ m := by
      erw [ghost_reply El _ _ _ (prodAlg_W1 hh hc), ghost_reply El N _ _ hh, hReply]
      rfl
    refine image_back _ hs ?_
    intro o
    induction o using Res.ind with | h D b => rfl

variable {L X : Type} [Nominal 𝔸 L] [Nominal 𝔸 X]
  {sem : RSem 𝔸 M L} {E : XFam 𝔸 S M L} {Q : RPostQ 𝔸 M L X} {Z : RPostS 𝔸 M L}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 M L}

/-- Preserve and reflect safety for a tree which already interleaves
heap observations and arbitrary actions with extra clauses. -/
theorem heap_iff (hh : NomSepAlg.W1 𝔸 H) (hc : NomSepAlg.W1 𝔸 C)
    {c : SSA.Tree (thrSigF 𝔸 L (ghostSig 𝔸 S El H)).R X} :
    RSafeX (ghostMach El N (fun m => (see m, cells m)) C₀) sem (ghostFamily El (H × C) E) Q Z D V
      (Tree.relabel (heapIncl 𝔸 S El H C) (heapIncl_bij 𝔸 S El H C) c) p ↔
      RSafeX (ghostMach El N see H₀) sem (ghostFamily El H E) Q Z D V c p := by
  have he : pullFamily (heapIncl 𝔸 S El H C) (ghostFamily El (H × C) E) = ghostFamily El H E := by
    funext k
    rcases k with k | g
    · change ((E k).map _).map _ = (E k).map _
      cases E k <;> rfl
    · rfl
  rw [relabel_iff (heapIncl_bij 𝔸 S El H C) (heapIncl_inj El), he,
    heap_restrict El N H₀ C₀ see cells hh hc]

end Silmaril.Proofs.SSA.MixedSafety
