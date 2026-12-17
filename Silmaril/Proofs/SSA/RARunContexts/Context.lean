module

public import Silmaril.SSA.RARunContexts.Defs
public import Silmaril.SSA.RARunContexts.Grammar.Thms
public import Silmaril.SSA.StandardClosedRuns.Framing.Thms
public import Silmaril.SSA.RAStandardOrder.Context.Thms

/-! Use Krishnaswami's (P4) directly. Enlarging knowledge removes the support bounds of (P6). -/

public section

namespace SSA.RARunContexts.Proofs

open Nom SepAlg Pool RAV
open Refinement.ClosedOverPlus (closed)
open scoped ProdAlg

variable {A W Mem F : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] {S H : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)] {M : Machine A S W}
  (R : Over M Mem) {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {s D : Finset A} {r r' : Fill A S F H} {X : Type} [Nominal A X]
  {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
  {Q : Finset A → Set (X × Part A W F)} {h : W} {V : RA.View A} {m : Mem}

variable (hf : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
include hf

/-- Substitution gives SC validity for the actual main, hence no reachable RA
fault and agreement on exits, divergence and possible blocking. -/
theorem holed (hr : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r)
    (ctx : V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Φ r).forget, Views.init V) m ∧
      closed R (Φ r) V m = M.withSched.outPlus (run (St.init (Φ r).forget)) (R.erase m) :=
  let larger := ctx.mono (Finset.subset_union_left (s₁ := D) (s₂ := s))
  let v := larger.valid R.sc_w1 (fun a => (R.sc_localAct a).persAct) R.sc_equivariant
    R.sc_noInvent hf hr Finset.subset_union_right
  ⟨Refinement.ClosedOver.not_faults v hc, Refinement.ClosedOverPlus.of_validRuns v hc⟩

theorem compare_iff (rel : ∀ {α : Type}, Option (Set α) → Option (Set α) → Prop) :
    Compare R (@rel) sem ty s r r' ↔
      V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r ∧ V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r' ∧
      ∀ (X : Type) [Nominal A X] (Φ : Fill A S F H → Tree (thrSigF A F S).R X)
        (Q : Finset A → Set (X × Part A W F)) (D : Finset A) (h f w : W),
        V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp) → s ⊆ D →
        supp h ⊆ D → supp f ⊆ D → Join h f w →
        rel (M.withSched.outPlus (run (St.init (Φ r).forget)) w)
          (M.withSched.outPlus (run (St.init (Φ r').forget)) w) := by
  constructor
  · intro a
    refine ⟨a.left, a.right, fun _ _ _ _ _ _ _ w ctx _ _ _ j => ?_⟩
    have sub := Sub.of_join_left j
    rw [← R.erase_lift w] at sub
    have hc := R.curAt_of_whole (R.cur_lift w) sub
    have test := a.test ctx hc
    rwa [(holed R hf a.left ctx hc).2, (holed R hf a.right ctx hc).2, R.erase_lift] at test
  · rintro ⟨hr, hr', test⟩
    refine ⟨hr, hr', ?_⟩
    intro X _ Φ Q D h V m ctx hc
    rw [(holed R hf hr ctx hc).2, (holed R hf hr' ctx hc).2]
    obtain ⟨f, hj⟩ := hc.sub_erase
    exact test X Φ Q ((D ∪ s) ∪ (supp h ∪ supp f)) h f (R.erase m)
      (ctx.mono (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_right)
      (Finset.subset_union_right.trans Finset.subset_union_right) (join_comm hj)

theorem eq_iff_both : CtxEq R sem ty s r r' ↔ CtxLe R sem ty s r r' ∧ CtxLe R sem ty s r' r := by
  constructor
  · intro e
    have both : ∀ {X : Type} [Nominal A X] {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
        {Q : Finset A → Set (X × Part A W F)} {D : Finset A} {h : W} {V : RA.View A} {m : Mem},
        V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp) → R.CurAt V h m →
        ∃ O, closed R (Φ r) V m = some O ∧ closed R (Φ r') V m = some O := by
      intro X _ Φ Q D h V m ctx hc
      cases ans : closed R (Φ r) V m with
      | none =>
        exact ((holed R hf e.left ctx hc).1 ((Refinement.ClosedOverPlus.erased_eq_none_iff R).1 ans)).elim
      | some O => exact ⟨O, rfl, (e.test ctx hc).symm.trans ans⟩
    constructor
    · refine ⟨e.left, e.right, fun ctx hc => ?_⟩
      obtain ⟨O, l, r⟩ := both ctx hc
      exact ⟨O, O, l, r, subset_rfl⟩
    · refine ⟨e.right, e.left, fun ctx hc => ?_⟩
      obtain ⟨O, l, r⟩ := both ctx hc
      exact ⟨O, O, r, l, subset_rfl⟩
  · rintro ⟨a, b⟩
    exact ⟨a.left, a.right, fun ctx hc => (a.test ctx hc).antisymm (b.test ctx hc)⟩

end SSA.RARunContexts.Proofs
