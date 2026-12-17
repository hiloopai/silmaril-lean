module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Descendants.Closure
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Descendants.Failure

/-!
# Discharging contact descent with only single-round returns

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Descendants

namespace Proofs

universe v

variable {α : Type v} [Preorder α] {f : A × Part 𝔸 W Fml → α}
  {s : A × Part 𝔸 W Fml → Finset 𝔸} {x y : A × Part 𝔸 W Fml}
  (H : RunSquare M sem J J' sd c c' τ) (r : Rank M sem sd c τ J f s)

include H r in
private theorem ordinary (hx : x ∈ J) (h : After M sem sd c x y) : f y ≤ f x := by
  induction h with
  | refl => exact le_rfl
  | tail pre step ih =>
    have here := after_mem H pre hx
    rcases step with b | ⟨π, fixed, rfl⟩
    · exact ((r.step _ here _ b).elim le_of_lt And.left).trans ih
    · exact (r.rename _ here π fixed).trans ih

include H r in
private theorem batch (hx : x ∈ J) (path : Relation.ReflTransGen (Back M sem sd c 1) x y) :
    y ∈ J ∧ (f y < f x ∨ f y ≤ f x ∧ s y ⊆ s x) := by
  induction path with
  | refl => exact ⟨hx, .inr ⟨le_rfl, subset_rfl⟩⟩
  | tail _ e ih =>
    refine ⟨(back_path H e ih.1).1, ?_⟩
    rcases r.step _ ih.1 _ e with lt | ⟨le, sub⟩
    · exact .inl (lt_of_lt_of_le lt (ih.2.elim le_of_lt And.left))
    rcases ih.2 with earlier | ⟨le', prev⟩
    · exact .inl (lt_of_le_of_lt le earlier)
    · exact .inr ⟨le.trans le', sub.trans prev⟩

include H r in
theorem drops {ctx : Trial M sem sd c x} {m : ℕ} (hx : x ∈ J) (hit : ctx.hit τ m y) :
    y ∈ J ∧ f y < f x := by
  obtain ⟨hy, down | ⟨_, keep⟩⟩ := batch H r hx (back_path H (hit_back hit) hx).2
  · exact ⟨hy, down⟩
  obtain ⟨i, hi⟩ := hit_private hit
  obtain ⟨name, outside⟩ := Finset.mem_sdiff.mp hi
  have sdD := Finset.subset_union_left.trans ctx.bound
  have priv : i ∈ privateNames sd τ y.1 y.2 := Finset.mem_sdiff.mpr ⟨name, fun h =>
    outside (Finset.union_subset_union_left (Finset.union_subset_union_left sdD) h)⟩
  have old := r.bound _ hx (keep (r.private_mem _ hy priv))
  let _ := ctx.action
  have reserved := Finset.union_subset ctx.bound ctx.start.part old
  exact (outside (Finset.mem_union_left _ (Finset.mem_union_left _ reserved))).elim

include H r in
theorem ranked [WellFoundedLT α] (hx : x ∈ J) : Founded M sem sd c τ x := by
  induction x using (InvImage.wf f wellFounded_lt).induction with
  | h x ih =>
    refine .intro x (fun _ _ _ => 0) ?_
    intro y pre ctx n z hit
    obtain ⟨hz, down⟩ := drops H r (after_mem H pre hx) hit
    exact ih z (lt_of_lt_of_le down (ordinary H r hx pre)) hz

end Proofs
end Descendants
end SSA.Pool.UniformSwap.Contact
