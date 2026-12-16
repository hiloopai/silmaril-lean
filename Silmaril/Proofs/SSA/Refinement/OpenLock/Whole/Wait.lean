module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Progress
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Cycle
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Shift

/-! Match a dead wait even when the other lock has been acquired on only one side. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R : F} {p a : Part A W F}
  {E : Pool.Env A W F X} {q : E.Q}
  {c d r : Tree (thrSigF A F S).R X}

variable {T : Tbl A W F} {tk : FMap A F} {out : FMap A (X × Part A W F)}
  {rest p' v : Part A W F}

theorem must_free {U : Tbl A W F}
    (h : TAct sem T p (.acquire ℓ v) U p') : ∃ φ, T.lk.val ℓ = some (φ, .free v) := by
  cases h with
  | acquire _ _ _ _ _ tab _ _ => exact ⟨_, tab⟩

theorem step_free {w}
    (step : (sys M sem E).step
      (D, ⟨T, FMap.single t (acquireN m r, p), tk, out, rest⟩, q) w) :
    ∃ φ x, T.lk.val m = some (φ, .free x) := by
  cases step with
  | mk _ st _ =>
    rw [Finset.mem_singleton.mp st.mem_pool] at st
    obtain ⟨_, _, _, _, _, act, _⟩ := st.acquire_inv (FMap.val_single_self ..)
    obtain ⟨_, tab⟩ := must_free act
    exact ⟨_, _, tab⟩

/-- At the same lock, a dead wait transfers if the table entry agrees
and each enabled environment mark on the target is enabled on the source. -/
theorem wait {U : Tbl A W F}
    (tab : U.lk.val m = T.lk.val m) :
    let src : Cfg A S W F X := ⟨T, FMap.single t (acquireN m c, p), tk, out, rest⟩
    let dst : Cfg A S W F X := ⟨U, FMap.single t (acquireN m d, p'), tk, out, rest⟩
    (∀ b, (∃ w, (sys M sem E).move (D, dst, q) b w) →
      ∃ w, (sys M sem E).move (D, src, q) b w) →
    Fits sem src (E.part q) → ¬ LocalOutcomes.LocalFault M sem D src →
    (sys M sem E).Dead (D, src, q) → (sys M sem E).Dead (D, dst, q) := by
  intro src dst env valid ok dead
  refine ⟨one_not_atBot, ?_⟩
  rintro w (step | ⟨b, mv⟩)
  · obtain ⟨_, _, avail⟩ := step_free step
    obtain ⟨_, hs⟩ := acquire_steps valid ok (FMap.val_single_self ..) (tab.symm.trans avail)
    exact dead.2 _ (.inl hs)
  · obtain ⟨_, hm⟩ := env b ⟨w, mv⟩
    exact dead.2 _ (.inr ⟨b, hm⟩)

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]

/-- Take the other lock if it is whole. The wait at the first lock can
then be reproduced without giving the environment an extra move. -/
theorem take_wait [MulAction (FinPerm A) E.Q]
    (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    {B : Finset A} (ne : ℓ ≠ m)
    (full : Join a (cell W m (LCell.full false R)) p) :
    let src : Cfg A S W F X := ⟨T, FMap.single t (pair ℓ m r, p), tk, out, rest⟩
    let dst : Cfg A S W F X := ⟨T, FMap.single t (pair m ℓ r, p), tk, out, rest⟩
    Fits sem src (E.part q) → ¬ LocalOutcomes.LocalFault M sem D src →
    (sys M sem E).Dead (D, src, q) →
    Known E B dst q → Fits sem dst (E.part q) → Pool.StuckAt M sem E B dst q q := by
  intro src dst valid ok dead known fit
  obtain ⟨x, y, tab, held, st⟩ := take (M := M) known fit (FMap.val_single_self ..) full
  let U := T.lkIns m (R, .held)
  let after : Cfg A S W F X := ⟨U, FMap.single t (acquireN ℓ r, y), tk, out, rest⟩
  have hs : (sys M sem E).step (B, dst, q) (B, after, q) := by
    simpa only [dst, after, U, one_setThr] using st
  change T.lk.val m = some (R, .free x) at tab
  have reset : U.lkIns m (R, .free x) = T := by
    simp only [U, Tbl.lkIns_lkIns, Tbl.lkIns_self tab]
  have endDead : (sys M sem E).Dead (D, after, q) := by
    refine wait (by simp [U, Tbl.lkIns, ne]) ?_ valid ok dead
    intro b enabled
    have eq := moves (M := M) (E := E) (D := D) (q := q) (t := t) (T := U)
      (tk := tk) (out := out) (rest := rest) (c := pair ℓ m r) (d := acquireN ℓ r)
      held (FMap.val_insert_self ..) full b
    rw [reset] at eq
    exact eq.mpr enabled
  exact ⟨B, after, Relation.ReflTransGen.single (.inl hs), Finset.singleton_ne_empty _,
    dead_names hW hE hsem (Known.step hW known hs) endDead⟩

end SSA.Refinement.OpenLock.Whole.Proofs
