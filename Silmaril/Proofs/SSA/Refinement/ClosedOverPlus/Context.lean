module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Context.Defs
public import Silmaril.SSA.Refinement.ClosedOverPlus.Closed

public section

namespace SSA.Refinement.ClosedOverPlus.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W Mem X : Type} [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
  {M : Machine A S W}

variable {F : Type} [Nominal A F] {H : ActSig.{0}}
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]

variable (R : Over M Mem) {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {s D : Finset A} {r r' : Fill A S F H}
  {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
  {Q : Finset A → Set (X × Part A W F)} {h : W} {V : RA.View A} {m : Mem}

-- Keep the empty stop guarantee. Forget the return post before passing to
-- run validity, since the context need not promise a growing post.
theorem holed (hr : Fill.HasRev M sem ty s r)
    (ht : HoledRev M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hs : s ⊆ D) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget (Φ r)), Views.init V) m ∧
      closed R (Φ r) V m = M.withSched.outPlus (run (St.init (Tree.forget (Φ r)))) (R.erase m) := by
  have safe : SafeRetRev M sem D (Φ r) (h, emp) :=
    (ht.safe hr hs).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  have hv := Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) safe
  exact ⟨ClosedOver.not_faults hv hc, of_validRuns hv hc⟩

-- To reflect a test, lift the entire SC input, including its frame.
-- For preservation use the given history, even when the frame is stale.
theorem compare_iff (rel : ∀ {α : Type}, Option (Set α) → Option (Set α) → Prop) :
    CtxCompare R (@rel) sem ty s r r' ↔
      Fill.HasRev M sem ty s r ∧ Fill.HasRev M sem ty s r' ∧
      ∀ (X : Type) [Nominal A X] (Φ : Fill A S F H → Tree (thrSigF A F S).R X)
        (Q : Finset A → Set (X × Part A W F)) (D : Finset A) (h g w : W),
        HoledRev M sem ty Φ Q (fun _ => ∅) D (h, emp) → s ⊆ D → supp h ⊆ D → supp g ⊆ D →
        Join h g w → rel (M.withSched.outPlus (run (St.init (Tree.forget (Φ r)))) w)
          (M.withSched.outPlus (run (St.init (Tree.forget (Φ r')))) w) := by
  constructor
  · rintro ⟨hr, hr', test⟩
    refine ⟨hr, hr', fun X _ Φ Q D h g w ht hs hh hg hj => ?_⟩
    have hj' : Join h g (R.erase (R.lift w)) := by rw [R.erase_lift]; exact hj
    have hc := R.curAt_of_whole (R.cur_lift w) (Sub.of_join_left hj')
    have result := test X Φ Q D h g _ _ ht hs hh hg hj' hc
    rwa [(holed R hr ht hs hc).2, (holed R hr' ht hs hc).2, R.erase_lift] at result
  · rintro ⟨hr, hr', test⟩
    refine ⟨hr, hr', fun X _ Φ Q D h g V m ht hs hh hg hj hc => ?_⟩
    rw [(holed R hr ht hs hc).2, (holed R hr' ht hs hc).2]
    exact test X Φ Q D h g (R.erase m) ht hs hh hg hj

end SSA.Refinement.ClosedOverPlus.Proofs
