module

public import Silmaril.SSA.Refinement.RunValidity.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolUnframe.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.RunValidity

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

namespace Proofs

/-- The original calculus uses SafeD, whose release clause predates SafeDRev.
Track its empty stop post directly. No precision premise on all formulas is needed. -/
private def Returning (M : Machine A S W) (sem : F → Set (Part A W F)) (t : A) (v : State S E) :=
  t ∈ v.1 ∧ ∀ c p, v.2.1.pool.val t = some (c, p) → SafeRet M sem v.1 c p

private theorem returning_reach {u v : State S E} (hr : (sys M sem E).Reach u v)
    (h : Returning M sem t u) : Returning M sem t v := by
  induction hr with
  | refl => exact h
  | tail _ next ih =>
    rcases next with step | ⟨b, move⟩
    · cases step with
      | @mk D σ σ' q i B N z hf step hd =>
        have sub : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
        refine ⟨sub ih.1, fun c' p' ht' => ?_⟩
        have hd' := hd.mono_right Finset.subset_union_left
        by_cases eq : t = i
        · subst i
          obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp step.mem_pool
          have hc := ih.2 c p ht
          have nr : ∀ x, c ≠ Tree.ret x := by
            rintro x rfl
            rw [(step.ret_inv ht).2.2] at ht'
            simp [Cfg.putOut, Cfg.dropThr] at ht'
          have hs := step.safe_self ht hf hc hd' nr (fun κ he => hc.unfold.stop κ he) ht'
          exact SafeRet.mono hs Finset.subset_union_left
        · rw [step.pool_val_other eq (Finset.disjoint_right.mp hd' ih.1)] at ht'
          exact (ih.2 _ _ ht').mono sub
    · cases move with
      | @mk D σ σ' q q' B N l z _ _ move _ _ =>
        have sub : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
        exact ⟨sub ih.1, fun _ _ ht => (ih.2 _ _ (move.pool_eq ▸ ht)).mono sub⟩

/-- Specialize Krishnaswami's original Kept invariant to the exit
predicate. The principal cannot stop, even if given a run token. -/
theorem original {P : Set (X × Part A W F)}
    (h : M.SafeD sem (fun _ => P) (fun _ => ∅) s c p) :
    ValidRuns M sem (fun _ => P) (fun _ => ∅) s c p := by
  have any : SafeRet M sem s c p :=
    h.conseq (fun _ => Set.subset_univ _) (fun _ => Set.Subset.rfl)
  refine ⟨h.unfold.sup, ?_, ?_⟩
  · intro E inst D q t T o hd _ _ hf K σ q' hr
    have hk : Kept M sem t (fun _ => P) D (Cfg.one T t c p o) (E.part q) := by
      refine ⟨⟨hf, fun i _ _ hi => ?_⟩, fun _ _ _ he => by cases he⟩
      by_cases eq : i = t
      · subst i
        rw [show (Cfg.one T t c p o).pool.val t = some (c, p) from FMap.val_single_self ..] at hi
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
        exact h.weaken hd (fun _ _ _ _ hx => ⟨rfl, hx⟩) (fun _ _ _ _ he => he.elim)
      · rw [show (Cfg.one T t c p o).pool.val i = none from FMap.val_single_of_ne eq _] at hi
        cases hi
    exact (Kept.reach (fun _ _ _ => Set.Subset.rfl) hr hk).out
  intro E inst D q t T o hd he _ hf v hr
  refine ⟨LocalOutcomes.reach_not_localFault ((any.mono hd).good_one hf) hr, ?_⟩
  have h₀ : Returning (E := E) M sem t (D, Cfg.one T t c p o, q) := by
    refine ⟨he.id, fun _ _ hi => ?_⟩
    rw [show (Cfg.one T t c p o).pool.val t = some (c, p) from FMap.val_single_self ..] at hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
    exact any.mono hd
  have live := returning_reach hr h₀
  intro r y z hs _
  cases hs with
  | mk ht _ _ _ => exact (live.2 _ _ ht).unfold.stop _ rfl

end Proofs
end SSA.Refinement.RunValidity
