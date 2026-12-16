module

public import Silmaril.SSA.Refinement.OpenLock.Defs
import Silmaril.Proofs.SSA.Refinement.OpenLock.Acquire
import Silmaril.Proofs.SSA.Refinement.OpenLock.Fit
import Silmaril.Proofs.SSA.Refinement.OpenLock.Wait

/-! Different lock orders refuse the environment at different endpoints. -/

public section

namespace SSA.Refinement.OpenLock.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {K H D : Finset A} {R : F} {ℓ m t : A} {sem : F → Set (Part A W F)}

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {E : Pool.Env A W F X}
  {T : Tbl A W F} {p g g' : Part A W F} {r : Tree (thrSigF A F S).R X}

private theorem local_wins (pr : Precise sem R) (ok : emp ∈ sem R) (ne : ℓ ≠ m) :
    StuckAt M sem (rival W X ℓ m R) D
      (startCfg W {ℓ, m} {m} R t (pair ℓ m r)) ⟨false⟩ ⟨false⟩ := by
  let T := table W {ℓ, m} {ℓ, m} R
  let E := rival W X ℓ m R
  let σ := startCfg W {ℓ, m} {m} R t (pair ℓ m r)
  let τ := Cfg.one T t (acquireN m r) (shares W {ℓ, m} {ℓ} R) none
  obtain ⟨z, hz⟩ : Fits sem σ (E.part ⟨false⟩) := fits pr (fun _ _ _ => ok) t _
  have act : TAct sem σ.toTbl (shares W {ℓ, m} ∅ R) (.acquire ℓ emp)
      T (shares W {ℓ, m} {ℓ} R) := acquire (by simp) (by simp [ne]) (by simp)
  have st : Step M sem σ (E.part ⟨false⟩) t ∅ (supp (emp : Part A W F)) τ := by
    have val : σ.pool.val t = some (acquireN ℓ (acquireN m r), shares W {ℓ, m} ∅ R) := by
      simp [σ, Cfg.one, pair]
    have h := Step.acquire (M := M) (g := E.part ⟨false⟩) val act
    simpa only [σ, startCfg, Cfg.one, τ, one_setThr] using h
  apply stuck_of_tr (Or.inl (EStep.mk hz st (Finset.disjoint_empty_left _)))
  apply stuck_here (R := R) (by simp [T, table, onKeys])
  exact refused (R := R) (by simp [Cfg.one, T, table, onKeys])

private theorem rival_moves (pr : Precise sem R) (ok : emp ∈ sem R) (ne : ℓ ≠ m) :
    ∃ D', (sys M sem (rival W X ℓ m R)).move
      (D, startCfg W {ℓ, m} {m} R t r, ⟨false⟩) false
      (D', startCfg W {ℓ, m} {ℓ, m} R t r, ⟨true⟩) := by
  let E := rival W X ℓ m R
  let σ := startCfg W {ℓ, m} {m} R t r
  obtain ⟨z, hz⟩ : Fits sem σ (E.part ⟨false⟩) := fits pr (fun _ _ _ => ok) t _
  refine ⟨_, EMove.mk (B := ∅) (N := ∅) (l := .node (.acquire ℓ emp))
    hz ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ (fits pr (fun _ _ _ => ok) t r)
    (Finset.disjoint_empty_left _)⟩
  have act : TAct sem σ.toTbl (E.part ⟨false⟩) (.acquire ℓ emp)
      (table W {ℓ, m} {ℓ, m} R) (E.part ⟨true⟩) :=
    acquire (by simp) (by simp [ne]) (by simp [ne])
  exact Move.node (σ := σ) (EAct.node (by trivial) act) (Finset.disjoint_empty_left _)

/-- A run back to the first endpoint cannot contain an environment move. -/
private theorem unchanged {σ : Cfg A S W F X} {v}
    (no : ∀ w, ¬ (sys M sem (contender X ℓ g g')).step (D, σ, ⟨false⟩) w)
    (hr : (sys M sem (contender X ℓ g g')).Reach (D, σ, ⟨false⟩) v) :
    v.2.2 = ⟨false⟩ → v = (D, σ, ⟨false⟩) := by
  induction hr with
  | refl => exact fun _ => rfl
  | tail _ tr ih =>
    intro endpt
    rcases tr with st | ⟨_, mv⟩
    · have same := ih (by cases st; exact endpt)
      rw [same] at st
      exact (no _ st).elim
    · cases mv with
      | mk _ offer _ _ _ => cases offer.2.1.symm.trans endpt

theorem pair_test (pr : Precise sem R) (ok : emp ∈ sem R) (ne : ℓ ≠ m) :
    let E := rival W X ℓ m R
    let σ := startCfg W {ℓ, m} {m} R t
    StuckAt M sem E D (σ (pair ℓ m r)) ⟨false⟩ ⟨false⟩ ∧
    ¬ StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨false⟩ ∧
    StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨true⟩ := by
  intro E σ
  obtain ⟨_, mv⟩ := rival_moves (M := M) (D := D) (t := t) (r := pair m ℓ r) pr ok ne
  refine ⟨local_wins pr ok ne, ?_, ?_⟩
  · rintro ⟨_, _, hr, _, _, dead⟩
    have eq := unchanged (no_step (R := R) (by simp [table, onKeys]) _) hr rfl
    rw [eq] at dead
    exact dead _ (Or.inr ⟨false, mv⟩)
  · apply stuck_of_tr (Or.inr ⟨false, mv⟩)
    apply stuck_here (R := R) (by simp [table, onKeys])
    exact refused (R := R) (by simp [Cfg.one, table, onKeys])

end SSA.Refinement.OpenLock.Proofs
