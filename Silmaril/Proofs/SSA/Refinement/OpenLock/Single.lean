module

public import Silmaril.SSA.Refinement.OpenLock.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Fit
import Silmaril.Proofs.SSA.Refinement.OpenLock.Wait

/-! The live acquire is stuck. A return steps to an empty pool, which cannot count as stuck. -/

public section

namespace SSA.Refinement.OpenLock.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {K H D : Finset A} {R : F} {ℓ m t : A} {sem : F → Set (Part A W F)}

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {E : Pool.Env A W F X}
  {T : Tbl A W F} {p g g' : Part A W F} {r : Tree (thrSigF A F S).R X}

private theorem still {v w} {mark : Bool} :
    ¬ (sys M sem (Pool.Env.still X g)).move v mark w := by
  intro h
  cases h with
  | mk _ offer _ _ _ => exact offer

theorem return_test (x : X) (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p none) g) :
    let E := Pool.Env.still X g
    let σ := Cfg.one T t (Tree.ret x) p none
    Ends M sem E D σ .unit (Cfg.oneRet T t x p none) .unit ∧
      ¬ StuckAt M sem E D σ .unit .unit := by
  intro E σ
  have lookup : σ.pool.val t = some (Tree.ret x, p) := by simp [σ, Cfg.one]
  obtain ⟨z, hz⟩ := hf
  have st : Step M sem σ g t ∅ ∅ (Cfg.oneRet T t x p none) := by
    rw [← Cfg.one_dropThr_putOut T t (Tree.ret x) p p none x]
    exact .ret lookup
  have tr : (sys M sem E).tr (D, σ, .unit)
      (D ∪ ∅ ∪ supp z.1, Cfg.oneRet T t x p none, .unit) :=
    .inl (.mk hz st (Finset.disjoint_empty_left _))
  refine ⟨⟨rfl, _, Relation.ReflTransGen.single tr⟩, ?_⟩
  rintro ⟨d, τ, hr, live, _, dead⟩
  rcases Relation.ReflTransGen.cases_head hr with same | ⟨_, hs | ⟨_, hm⟩, rest⟩
  · rw [← same] at dead
    exact dead _ tr
  · cases hs with
    | mk _ step _ =>
      rw [Finset.mem_singleton.mp step.mem_pool] at step
      obtain ⟨_, _, rfl⟩ := step.ret_inv lookup
      simp only [σ, Cfg.one_dropThr_putOut] at rest
      rcases rest.cases_head with eq | ⟨_, hs | ⟨_, hm⟩, _⟩
      · exact live (congrArg (fun v => v.2.1.pool.dom) eq.symm)
      · exact not_step_oneRet hs
      · exact still hm
  · exact still hm

theorem single_test (pr : Precise sem R) (x : X) :
    let E := holder W X ℓ R
    let σ := startCfg W {ℓ} {ℓ} R t
    StuckAt M sem E D (σ (acquireN ℓ r)) .unit .unit ∧
    Ends M sem E D (σ (Tree.ret x)) .unit
      (Cfg.oneRet (table W {ℓ} {ℓ} R) t x (shares W {ℓ} ∅ R) none) .unit ∧
    ¬ StuckAt M sem E D (σ (Tree.ret x)) .unit .unit := by
  intro E σ
  refine ⟨stuck_here (R := R) (by simp [table, onKeys]) (fun _ _ => still), ?_⟩
  exact return_test x (fits pr (fun _ h no => (no h).elim) t _)

end SSA.Refinement.OpenLock.Proofs
