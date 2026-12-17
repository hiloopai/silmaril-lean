module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Common
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkPastR.Thms

/-!
Pair the observations when following a fork until its first step.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {G : Finset 𝔸}
  {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- Preserve the second pool's validity through observer moves before the fork.
At the switch both the four-clause order and deadlock can use that validity. -/
theorem RunLaw.follow_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (init : OneLdSound M sem E t (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) c p G (G, σ, q) (G, τ, q))
    (hk : Known E G τ q) (hv : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (G, τ, q))
    (lead : (sys M sem E).Lead (sys M sem E)
      (OneLdSound M sem E t (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) c p G)
      (fun u v => Known E v.1 v.2.1 v.2.2 → Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t v →
        ShLeB387 M sem E G u v ∧ StLe M sem E G u v)) : PoolLeR M sem E G σ τ q := by
  let R := fun u v => OneLdSound M sem E t (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) c p G u v ∧
    (sys M sem E).Reach (G, τ, q) v
  have l : (sys M sem E).Lead (sys M sem E) R
      (fun u v => ShLeB387 M sem E G u v ∧ StLe M sem E G u v) :=
    { step := fun u v u' hr hs =>
        lead.step u v u' hr.1 hs (Known.reach hW hr.2 hk) (hv.reach hr.2)
      move := fun u v b u' hr hm => by
        obtain ⟨b', v', hm', hb, hr'⟩ := lead.move u v b u' hr.1 hm
        exact ⟨b', v', hm', hb, hr', hr.2.tail (Or.inr ⟨_, hm'⟩)⟩
      bot := fun u v hr => lead.bot u v hr.1 }
  have start : R (G, σ, q) (G, τ, q) := ⟨init, Sys.Reach.refl _⟩
  refine ⟨ShLeB387.poolLe hE hsem (ShLeB387.of_lead l (fun _ _ h => h.1.same)
    (fun _ _ h => h.1) start) hk, StLe.stuck hW hE hsem (StLe.of_lead l ?_
      (fun _ _ h _ _ => h.2) start) hk⟩
  intro x v hr _ _ hd
  cases hr.1 with
  | mk _ _ _ hs =>
    obtain ⟨_, _, hw⟩ := waits_of_dead_sound hs hd (FMap.val_single_self _ _)
    rcases hw.kind with e | e | ⟨_, e⟩ <;> cases e

end SSA.Pool
