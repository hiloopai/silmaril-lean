module

public import Silmaril.Computability.Pds.PackSolver.Defs
public import Silmaril.Computability.Pds.Pack.Thms
public import Silmaril.Computability.Pds.Store.Uniform.Thms
public import Silmaril.Computability.Pds.Checker.Thms
public import Silmaril.Computability.Pds.Normalize.Thms

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.PackSolver

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Pack
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Wire
open Silmaril.Computability.Pds.PackSolver
open Turing

variable {Λf : Type}

/-! ## The shared stacks -/

theorem frontStk_upd_ss (S : ∀ k : PStk, List (palph k)) (W : WStk → List WSym) (s : Stk)
    (v : List (palph (.inl s))) :
    Function.update (frontStk S W) (.inl (.inl s)) v
      = frontStk (Function.update S (.inl s) v) W := by
  funext k
  rcases k with (s' | d') | x
  · by_cases h : s' = s
    · subst h; simp [frontStk]
    · simp [frontStk, Function.update_of_ne, h]
  · cases d' <;> simp [frontStk, Function.update_of_ne]
  · cases x <;> simp [frontStk, Function.update_of_ne]

theorem frontStk_upd_d (S : ∀ k : PStk, List (palph k)) (W : WStk → List WSym) (d : Dst)
    (hd : d ≠ .frame) (v : List WSym) :
    Function.update (frontStk S W) (.inl (.inr d)) v
      = frontStk (Function.update S (.inr d) v) W := by
  funext k
  rcases k with (s' | d') | x
  · simp [frontStk, Function.update_of_ne]
  · cases d <;> cases d' <;> simp_all [frontStk, Function.update_of_ne]
  · cases d <;> cases x <;> simp_all [frontStk, Function.update_of_ne]

theorem frontStk_upd_cand (S : ∀ k : PStk, List (palph k)) (W : WStk → List WSym)
    (v : List WSym) :
    Function.update (frontStk S W) (.inr .cand) v
      = frontStk (Function.update S (.inr .frame) v) W := by
  funext k
  rcases k with (s' | d') | x
  · simp [frontStk, Function.update_of_ne]
  · cases d' <;> simp [frontStk, Function.update_of_ne]
  · cases x <;> simp [frontStk, Function.update_of_ne]

theorem backStk_upd (P : ∀ k : PStk, List (palph k)) (S : WStk → List WSym) (x : WStk)
    (v : List WSym) :
    Function.update (backStk P S) (.inr x) v = backStk P (Function.update S x v) := by
  funext k
  rcases k with k | y
  · simp [backStk, Function.update_of_ne]
  · by_cases h : y = x
    · subst h; simp [backStk]
    · simp [backStk, Function.update_of_ne, h]

/-! ## One statement at a time -/

theorem stepAux_front (q : TM2.Stmt palph Λf St) :
    ∀ (v : St) (w : WSt) (S : ∀ k : PStk, List (palph k)) (W : WStk → List WSym),
      TM2.stepAux (frontStmt q) (v, w) (frontStk S W) = frontCfg (TM2.stepAux q v S) w W := by
  induction q with
  | push k f q ih =>
    intro v w S W
    rcases k with s | d
    · show TM2.stepAux (frontStmt q) (v, w)
          (Function.update (frontStk S W) (.inl (.inl s)) (f v :: S (.inl s))) = _
      rw [frontStk_upd_ss, ih]; rfl
    · cases d <;>
      first
      | (show TM2.stepAux (frontStmt q) (v, w)
            (Function.update (frontStk S W) (.inr .cand) (f v :: S (.inr .frame))) = _
         rw [frontStk_upd_cand, ih]; rfl)
      | (show TM2.stepAux (frontStmt q) (v, w)
            (Function.update (frontStk S W) (.inl (.inr _)) (f v :: S (.inr _))) = _
         rw [frontStk_upd_d _ _ _ (by decide), ih]; rfl)
  | peek k f q ih =>
    intro v w S W
    rcases k with s | d
    · show TM2.stepAux (frontStmt q) (f v (S (.inl s)).head?, w) (frontStk S W) = _
      rw [ih]; rfl
    · cases d <;>
      first
      | (show TM2.stepAux (frontStmt q) (f v (S (.inr .frame)).head?, w) (frontStk S W) = _
         rw [ih]; rfl)
      | (show TM2.stepAux (frontStmt q) (f v (S (.inr _)).head?, w) (frontStk S W) = _
         rw [ih]; rfl)
  | pop k f q ih =>
    intro v w S W
    rcases k with s | d
    · show TM2.stepAux (frontStmt q) (f v (S (.inl s)).head?, w)
          (Function.update (frontStk S W) (.inl (.inl s)) (S (.inl s)).tail) = _
      rw [frontStk_upd_ss, ih]; rfl
    · cases d <;>
      first
      | (show TM2.stepAux (frontStmt q) (f v (S (.inr .frame)).head?, w)
            (Function.update (frontStk S W) (.inr .cand) (S (.inr .frame)).tail) = _
         rw [frontStk_upd_cand, ih]; rfl)
      | (show TM2.stepAux (frontStmt q) (f v (S (.inr _)).head?, w)
            (Function.update (frontStk S W) (.inl (.inr _)) (S (.inr _)).tail) = _
         rw [frontStk_upd_d _ _ _ (by decide), ih]; rfl)
  | load a q ih =>
    intro v w S W
    show TM2.stepAux (frontStmt q) (a v, w) (frontStk S W) = _
    rw [ih]; rfl
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v w S W
    show cond (p v) (TM2.stepAux (frontStmt q₁) (v, w) (frontStk S W))
        (TM2.stepAux (frontStmt q₂) (v, w) (frontStk S W)) = _
    rw [ih₁, ih₂]
    show _ = frontCfg (cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)) w W
    cases p v <;> rfl
  | goto l => intro v w S W; rfl
  | halt => intro v w S W; rfl

theorem stepAux_back (q : TM2.Stmt wAlph WLbl WSt) :
    ∀ (st : St) (w : WSt) (P : ∀ k : PStk, List (palph k)) (S : WStk → List WSym),
      TM2.stepAux (backStmt (Λf := Λf) q) (st, w) (backStk P S)
        = backCfg (TM2.stepAux q w S) st P := by
  induction q with
  | push k f q ih =>
    intro st w P S
    show TM2.stepAux (backStmt q) (st, w)
        (Function.update (backStk P S) (.inr k) (f w :: S k)) = _
    rw [backStk_upd, ih]; rfl
  | peek k f q ih =>
    intro st w P S
    show TM2.stepAux (backStmt q) (st, f w (S k).head?) (backStk P S) = _
    rw [ih]; rfl
  | pop k f q ih =>
    intro st w P S
    show TM2.stepAux (backStmt q) (st, f w (S k).head?)
        (Function.update (backStk P S) (.inr k) (S k).tail) = _
    rw [backStk_upd, ih]; rfl
  | load a q ih =>
    intro st w P S
    show TM2.stepAux (backStmt q) (st, a w) (backStk P S) = _
    rw [ih]; rfl
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro st w P S
    show cond (p w) (TM2.stepAux (backStmt q₁) (st, w) (backStk P S))
        (TM2.stepAux (backStmt q₂) (st, w) (backStk P S)) = _
    rw [ih₁, ih₂]
    show _ = backCfg (cond (p w) (TM2.stepAux q₁ w S) (TM2.stepAux q₂ w S)) st P
    cases p w <;> rfl
  | goto l => intro st w P S; rfl
  | halt => intro st w P S; rfl

/-! ## Runs -/

section Runs

variable [DecidableEq Λf] (F : Λf → TM2.Stmt palph Λf St) (hand : Λf)

theorem runSteps_none' {Γ : OStk → Type} {Λ σ : Type} (M : Λ → TM2.Stmt Γ Λ σ) (k : Nat)
    (v : σ) (S : ∀ k, List (Γ k)) : runSteps M (k + 1) ⟨none, v, S⟩ = none := rfl

theorem step_front {l : Λf} (hl : l ≠ hand) (v : St) (S : ∀ k : PStk, List (palph k))
    (w : WSt) (W : WStk → List WSym) :
    TM2.step (solveProgram F hand) (frontCfg ⟨some l, v, S⟩ w W)
      = some (frontCfg (TM2.stepAux (F l) v S) w W) := by
  show some (TM2.stepAux (solveProgram F hand (.inl l)) (v, w) (frontStk S W)) = _
  rw [solveProgram, ite_eq_right_iff.mpr (fun h => absurd h hl), stepAux_front]

/-- **Front runs that end running carry over exactly**, if the front halts at its handoff. -/
theorem front_running (hH : ∀ v S, (TM2.stepAux (F hand) v S).l = none) (w : WSt)
    (W : WStk → List WSym) :
    ∀ (k : Nat) (c c' : TM2.Cfg palph Λf St), RunsTo F k c c' → c'.l ≠ none →
      RunsTo (solveProgram F hand) k (frontCfg c w W) (frontCfg c' w W) := by
  intro k
  induction k with
  | zero => intro c c' h _; cases h; rfl
  | succ k ih =>
    intro c c' h hc'
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none => exact absurd h (by simp [RunsTo, runSteps])
    | some l =>
      unfold RunsTo at h
      rw [runSteps_succ] at h
      by_cases hl : l = hand
      · subst hl
        exfalso
        have hs : TM2.step F ⟨some l, v, S⟩ = some (TM2.stepAux (F l) v S) := rfl
        rw [hs] at h
        have hl' := hH v S
        cases hcfg : TM2.stepAux (F l) v S with
        | mk l' v' S' =>
        rw [hcfg] at hl' h
        cases hl'
        cases k with
        | zero => cases h; exact hc' rfl
        | succ k => exact absurd h (by simp [runSteps])
      · unfold RunsTo
        rw [runSteps_succ, step_front F hand hl]
        exact ih _ _ h hc'

/-- **Front runs that halt short of acceptance carry over exactly**, if the front's handoff
halts accepting: such a run never reached the handoff. -/
theorem front_halted (hA : ∀ v S, TM2.stepAux (F hand) v S = ⟨none, .accept, S⟩) (w : WSt)
    (W : WStk → List WSym) :
    ∀ (k : Nat) (c c' : TM2.Cfg palph Λf St), RunsTo F k c c' → c'.var ≠ .accept →
      RunsTo (solveProgram F hand) k (frontCfg c w W) (frontCfg c' w W) := by
  intro k
  induction k with
  | zero => intro c c' h _; cases h; rfl
  | succ k ih =>
    intro c c' h hc'
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none => exact absurd h (by simp [RunsTo, runSteps])
    | some l =>
      unfold RunsTo at h
      rw [runSteps_succ] at h
      by_cases hl : l = hand
      · subst hl
        exfalso
        have hs : TM2.step F ⟨some l, v, S⟩ = some ⟨none, .accept, S⟩ := by
          show some (TM2.stepAux (F l) v S) = _
          rw [hA]
        rw [hs] at h
        cases k with
        | zero => cases h; exact hc' rfl
        | succ k => exact absurd h (by simp [runSteps])
      · unfold RunsTo
        rw [runSteps_succ, step_front F hand hl]
        exact ih _ _ h hc'

/-- **`wProgram` runs carry over exactly**, a halt landing on the answer read. -/
theorem back_run (st : St) (P : ∀ k : PStk, List (palph k)) :
    ∀ (k : Nat) (c c' : TM2.Cfg wAlph WLbl WSt), RunsTo wProgram k c c' →
      RunsTo (solveProgram F hand) k (backCfg c st P) (backCfg c' st P) := by
  intro k
  induction k with
  | zero => intro c c' h; cases h; rfl
  | succ k ih =>
    intro c c' h
    obtain ⟨l, w, S⟩ := c
    cases l with
    | none => exact absurd h (by simp [RunsTo, runSteps])
    | some l =>
      unfold RunsTo at h ⊢
      rw [runSteps_succ] at h ⊢
      have hs : TM2.step (solveProgram F hand) (backCfg ⟨some l, w, S⟩ st P)
          = some (backCfg (TM2.stepAux (wProgram l) w S) st P) := by
        show some (TM2.stepAux (backStmt (wProgram l)) (st, w) (backStk P S)) = _
        rw [stepAux_back]
      rw [hs]
      exact ih _ _ h

/-- **The handoff**: one transition to `wProgram`'s entry, nothing else changed. -/
theorem step_hand (v : St) (S : ∀ k : PStk, List (palph k)) (w : WSt) (W : WStk → List WSym) :
    TM2.step (solveProgram F hand) (frontCfg ⟨some hand, v, S⟩ w W)
      = some ⟨some (.inr (some .fg0)), (v, w), frontStk S W⟩ := by
  show some (TM2.stepAux (solveProgram F hand (.inl hand)) (v, w) (frontStk S W)) = _
  simp [solveProgram]

/-- **The answer read**: one transition, the token off the key stack into the state. -/
theorem step_read (st : St) (w : WSt) (P : ∀ k : PStk, List (palph k)) (b : Bool)
    (S : WStk → List WSym) (hS : S .key = [bitSym b]) :
    TM2.step (solveProgram F hand) (backCfg ⟨none, w, S⟩ st P)
      = some ⟨none, (if b then .accept else .reject, w),
          backStk P (Function.update S .key [])⟩ := by
  show some (TM2.stepAux readStmt (st, w) (backStk P S)) = _
  simp only [readStmt, TM2.stepAux]
  rw [show backStk P S (.inr .key) = S .key from rfl, hS, backStk_upd]
  cases b <;> simp [bitSym]

end Runs

/-! ## From validity to the prepared query's premises -/

/-- At the handoff the packer's stacks are `wProgram`'s entry: the frame on the shared `cand`,
everything else empty. -/
theorem hand_stacks (Fr : List WSym) :
    frontStk (pcfg .start .hand [] [] noCtr (handE Fr)).stk (fun _ => [])
      = backStk emptyP (wska [] [] [] [] Fr [] [] [] [] []) := by
  funext k
  rcases k with (s | d) | x
  · cases s <;> rfl
  · cases d <;> rfl
  · cases x <;> rfl

/-- **From any front's handoff, through any halting `wProgram` run on the shared frame, to the
answer read**: the run's transitions plus the two of the join. -/
theorem from_hand_run {Λf : Type} [DecidableEq Λf] (F : Λf → TM2.Stmt palph Λf St)
    (hand : Λf)
    {Fr X : List WSym} {j : Nat} {b : Bool} {w' : WSt}
    (hrun : RunsTo wProgram j (wcfg .fg0 wStart (wska [] [] [] [] Fr [] [] [] [] []))
      (whlt w' (wska [bitSym b] [] X [] [] [] [] [] [] []))) :
    RunsTo (solveProgram F hand) (1 + j + 1)
      (frontCfg ⟨some hand, .start, (pcfg .start .hand [] [] noCtr (handE Fr)).stk⟩ wStart
        (fun _ => []))
      ⟨none, (if b then .accept else .reject, w'),
        backStk emptyP
          (Function.update (wska [bitSym b] [] X [] [] [] [] [] [] []) .key [])⟩ := by
  have r2 := RunsTo.one (step_hand F hand St.start
    (pcfg .start .hand [] [] noCtr (handE Fr)).stk wStart (fun _ => []))
  rw [hand_stacks] at r2
  have r3 := back_run F hand St.start emptyP _ _ _ hrun
  have r4 := RunsTo.one (step_read F hand St.start w' emptyP b
    (wska [bitSym b] [] X [] [] [] [] [] [] []) rfl)
  exact RunsTo.trans (RunsTo.trans r2 r3) r4

open Silmaril.Computability.Pds.Encode in
/-- **From any front's handoff to the exact answer**, on a valid query: the handoff, the
prepared query machine on the shared **normalized** frame (`Normalize.normalized_reaches`, its
charge in the original frame's length), and the answer read. -/
theorem from_hand {Λf : Type} [DecidableEq Λf] (F : Λf → TM2.Stmt palph Λf St) (hand : Λf)
    {q : Query} (hv : Checker.valid q = true) :
    ∃ (j : Nat) (b : Bool) (w' : WSt) (S' : ∀ k : OStk, List (oalph k)),
      j ≤ 2 ^ (129 * ((queryFrame q.states q.system q.automaton q.letters q.queryState q.stack
          []).length + 1)) + 2 ∧
      RunsTo (solveProgram F hand) j
        (frontCfg ⟨some hand, .start, (pcfg .start .hand [] [] noCtr (handE (queryFrame
          (normStream q).states q.system (normStream q).automaton q.letters q.queryState q.stack
          []))).stk⟩ wStart (fun _ => []))
        ⟨none, (if b then .accept else .reject, w'), S'⟩ ∧
      (b = true ↔ q.system.Reaches (Saturation.configSet q.automaton)
        (Checker.queryConfig q)) := by
  obtain ⟨j', w', b, hj', hrun, hb⟩ := Normalize.normalized_reaches hv [] wStart
  rw [← normStream_eq_normQuery hv] at hrun
  exact ⟨_, b, w', _, by omega, from_hand_run F hand hrun, hb⟩

open Silmaril.Computability.Pds.Encode in
/-- **The PackSolver on a raw query that decodes to a valid query**: the packer, its
normalization and assembly, the handoff, the prepared query machine and the answer read, halting
with the exact reachability answer. -/
theorem packSolve_run {bs : List Bool} {q : Query} (h : Raw.rawQuery bs = some q)
    (hv : Checker.valid q = true) :
    ∃ (j : Nat) (b : Bool) (w' : WSt) (S' : ∀ k : OStk, List (oalph k)),
      j ≤ assembleBound q + 2
        + 2 ^ (129 * ((queryFrame q.states q.system q.automaton q.letters q.queryState q.stack
          []).length + 1)) ∧
      RunsTo packSolve j (frontCfg (pcfg .start packEntry bs [] noCtr noRec) wStart (fun _ => []))
        ⟨none, (if b then .accept else .reject, w'), S'⟩ ∧
      (b = true ↔ q.system.Reaches (Saturation.configSet q.automaton)
        (Checker.queryConfig q)) := by
  obtain ⟨j1, hj1, r1⟩ := pack_assemble h
  have r1' := front_running packProgram .hand (fun _ _ => rfl) wStart (fun _ => []) _ _ _ r1
    (by simp [pcfg, extCfg, cfg])
  obtain ⟨j', b, w', S', hj', hr, hb⟩ := from_hand packProgram .hand hv
  exact ⟨_, b, w', S', by omega, RunsTo.trans r1' hr, hb⟩

end Silmaril.Proofs.Computability.Pds.PackSolver

end
