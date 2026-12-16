module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Wait

/-! The three endpoint facts for Krishnaswami's rival, independently of the fractions. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {t ℓ m : A} {T : Tbl A W F} {R R' : F}
  {p g g' a : Part A W F} {cl : LCell F} {r : Tree (thrSigF A F S).R X}

private theorem refused {σ : Cfg A S W F X} {q : ULift.{u} Bool}
    (held : σ.lk.val ℓ = some (R, .held)) (b w) :
    ¬ (sys M sem (Pool.Env.acq X ℓ g g')).move (D, σ, q) b w := by
  rintro ⟨_, ⟨_, _, _, _, rfl⟩, mv, _, _⟩
  cases mv with
  | node act _ =>
    cases act with
    | node _ act =>
      obtain ⟨_, tab⟩ := must_free act
      simp [held] at tab

/-- A path ending at false contains no move. It cannot start with a step at m either. -/
private theorem frozen (held : T.lk.val m = some (R', .held)) {w} :
    let u := (D, Cfg.one T t (acquireN m r) p none, ULift.up false)
    (sys M sem (Pool.Env.acq X ℓ g g')).Reach u w → w.2.2 = ⟨false⟩ → w = u := by
  intro u path
  induction path with
  | refl => exact fun _ => rfl
  | tail _ tr ih =>
    intro q
    rcases tr with st | ⟨_, mv⟩
    · rw [ih (by cases st; exact q)] at st
      dsimp only [u] at st
      cases st with
      | mk _ step _ =>
        rw [Finset.mem_singleton.mp step.mem_pool] at step
        obtain ⟨_, _, _, _, _, act, _⟩ := step.acquire_inv (FMap.val_single_self ..)
        obtain ⟨_, tab⟩ := must_free act
        simp [Cfg.one, held] at tab
    · cases mv with
      | mk _ offer _ _ _ => cases offer.2.1.symm.trans (congrArg ULift.down q)

theorem rival_test (ne : ℓ ≠ m) (l : cl.held = false) (jl : Join a (cell W ℓ cl) p)
    (held : T.lk.val m = some (R', .held))
    (act : TAct sem T g (.acquire ℓ emp) (T.lkIns ℓ (R, .held)) g')
    (fit : Fits sem (Cfg.one T t (pair ℓ m r) p none) g) :
    let E := Pool.Env.acq X ℓ g g'
    let σ := fun c => Cfg.one T t c p none
    Pool.StuckAt M sem E D (σ (pair ℓ m r)) ⟨false⟩ ⟨false⟩ ∧
    ¬ Pool.StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨false⟩ ∧
    Pool.StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨true⟩ := by
  intro E σ
  have fit' : Fits sem (σ (pair m ℓ r)) g := fits_one_iff.mp fit
  constructor
  · obtain ⟨_, hf⟩ := fit
    obtain ⟨_, tab⟩ := must_free act
    obtain ⟨_, _, y, _, _, take⟩ := hf.acquire (FMap.val_single_self ..) l jl tab
    let τ := Cfg.one (T.lkIns ℓ (cl.fml, .held)) t (acquireN m r) y none
    have st : Step M sem (σ (pair ℓ m r)) g t ∅ (supp (emp : Part A W F)) τ := by
      have h := Step.acquire (M := M) (σ := σ (pair ℓ m r)) (g := g) (FMap.val_single_self ..) take
      simpa only [τ, σ, Cfg.one, one_setThr] using h
    apply OpenLock.StuckAt.prepend (path := Relation.ReflTransGen.single
      (.inl (EStep.mk hf st (Finset.disjoint_empty_left _))))
    exact stuck_here (R := R') (by simp [Tbl.lkIns, ne.symm, held])
      (refused (R := cl.fml) (FMap.val_insert_self ..))
  · let τ := Cfg.one (T.lkIns ℓ (R, .held)) t (pair m ℓ r) p none
    obtain ⟨_, hf⟩ := fit'
    have move : ∃ B, (sys M sem E).move (D, σ (pair m ℓ r), ⟨false⟩) false (B, τ, ⟨true⟩) :=
      ⟨_, EMove.mk (l := .node (.acquire ℓ emp)) (B := ∅) (N := ∅) hf ⟨rfl, rfl, rfl, rfl, rfl⟩
        (Move.node (σ := σ (pair m ℓ r)) (EAct.node (by trivial) act) (Finset.disjoint_empty_left _))
        (act.fitsAt_env (σ := σ (pair m ℓ r)) (by trivial) hf) (Finset.disjoint_empty_left _)⟩
    obtain ⟨_, mv⟩ := move
    constructor
    · rintro ⟨_, _, path, _, dead⟩
      rw [frozen held path rfl] at dead
      exact dead.2 _ (.inr ⟨_, mv⟩)
    · apply OpenLock.StuckAt.prepend (path := Relation.ReflTransGen.single (.inr ⟨_, mv⟩))
      exact stuck_here (R := R') (by simp [Tbl.lkIns, ne.symm, held])
        (refused (R := R) (FMap.val_insert_self ..))

end SSA.Refinement.OpenLock.Whole.Proofs
