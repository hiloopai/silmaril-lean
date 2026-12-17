module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Cuts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Start
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Validity
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Limit
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Word
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Order
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Separation
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTrees
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildValidity
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildStart
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTurns
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildPath
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildSquare

/-!
# Independence of the infinitely marked clause on the standard heap

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W F X Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)} {E : Pool.Env 𝔸 W F Y}
  {c : X → Tree (thrSigF 𝔸 F S).R (Y ⊕ X)} {d : X → Tree (thrSigF 𝔸 F S).R Y}

/-- If every changed continuation has an autonomous divergence in
any fitting pool, divergence at a particular observer endpoint is
already present for every sufficiently large cutoff. -/
theorem divAt_cutOff_of_divergent
    (idle : ∀ x, d x ≠ Tree.dagger c x → ∀ D (σ : Cfg 𝔸 S W F Y) q t p,
      σ.pool.val t = some (d x, p) → Fits sem σ (E.part q) → (sys M sem E).Div (D, σ, q))
    {T : Tbl 𝔸 W F} {t : 𝔸} {x : X} {p : Part 𝔸 W F} {o : Option F} {D : Finset 𝔸}
    {q z : E.Q} (fit : Fits sem (Cfg.one T t (Tree.dagger c x) p o) (E.part q))
    (h : DivAt M sem E D (Cfg.one T t (Tree.dagger c x) p o) q z) :
    ∃ n, ∀ m ≥ n, DivAt M sem E D (Cfg.one T t (Tree.cutOff c d m x) p o) q z :=
  CutProofs.divAt_cut idle fit h

/-- In particular, cutoff at bottom suffices for this direction. -/
theorem divAt_cutOff_bot
    {T : Tbl 𝔸 W F} {t : 𝔸} {x : X} {p : Part 𝔸 W F} {o : Option F} {D : Finset 𝔸}
    {q z : E.Q} (fit : Fits sem (Cfg.one T t (Tree.dagger c x) p o) (E.part q))
    (h : DivAt M sem E D (Cfg.one T t (Tree.dagger c x) p o) q z) :
    ∃ n, ∀ m ≥ n, DivAt M sem E D (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) m x) p o) q z :=
  divAt_cutOff_of_divergent (fun _ _ _ _ _ t p ht _ => Sys.Div.of_bot ⟨t, p, ht⟩) fit h

end SSA.Pool.RunLimit

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

open _root_.SSA.Designated.Ref.RunLimit
open Sys.MarkBudget Pool.UniformSwap

/-- Every stage is valid with empty exit and stop posts. -/
theorem validity (s : Stage) : ValidRuns (model ℕ).Mt (thr ℕ).sem
    (fun _ => ∅) (fun _ => ∅) names (run s) (share false) :=
  Proofs.validity s

/-- No branch forks a child. -/
theorem forkFree (s : Stage) : ForkFree (body s) :=
  Proofs.forkFree s

theorem named : observer.Named names := Proofs.named

theorem start : Start observer names table 2 (share false) none .wait := Proofs.start

/-- Both halves fit for any protected value and any resident tree. -/
theorem fits_payload (v : Val ℕ) (c : (thr ℕ).Tr Unit) :
    Fits (thr ℕ).sem (Cfg.one ((heldTbl 0 predicate).lkIns 0 (predicate, .free (data v)))
      2 c (share false) none) (share false) :=
  Proofs.fits_payload v c

/-- Move the protected value into the half that acquires the lock. -/
theorem acquire_payload {T : Tbl ℕ (Heap ℕ) (thr ℕ).Fml} (v : Val ℕ)
    (e : T.lk.val 0 = some (predicate, .free (data v))) :
    TAct (thr ℕ).sem T (share false) (.acquire 0 (data v)) (T.lkIns 0 (predicate, .held)) (holding v) :=
  Proofs.acquire v e

theorem fits : Fits (thr ℕ).sem initial (share false) := Proofs.fits

theorem known : Known observer names initial .wait := start.known (validity (.count 0)).sup

theorem sound : Sound (model ℕ).Mt (thr ℕ).sem observer (names, initial, .wait) :=
  ((validity _).valid Heap.w1 subset_rfl start (stopOk_empty _) fits).sound

/-- One infinite path with a constant reservation. The sole actor
steps throughout and the observer never has an enabled move. -/
theorem counting_path (i : ℕ) :
    system.step (names, atStage (.count i), .wait) (names, atStage (.count (i + 1)), .wait) ∧
    (∀ b t, ¬ system.move (names, atStage (.count i), .wait) b t) ∧
    Many scheduled (names, atStage (.count i), ⟨.wait, [], 0⟩) :=
  Proofs.counting_path i

/-- Exact maximum after commitment, over all interleavings. -/
theorem capacity (D : Finset ℕ) (n k : ℕ) :
    Can system k (D, atStage (.spend n), .wait) ↔ k ≤ n :=
  Proofs.capacity D n k

/-- Finish any number of full blocks of the same schedule. A
self-loop of the sole actor can then repeat with the observer disabled. -/
theorem completed (n : ℕ) :
    ∃ V, scheduled.Reach (names, initial, ⟨.wait, [], 0⟩) (V, atStage (.spend 0), ⟨.wait, [], n⟩) ∧
      system.step (V, atStage (.spend 0), .wait) (V, atStage (.spend 0), .wait) ∧
      ∀ b t, ¬ system.move (V, atStage (.spend 0), .wait) b t :=
  Proofs.completed n

/-- After a mark, there is a finite bound on all suffixes. -/
theorem after_mark {D : Finset ℕ} {s t : Finset ℕ × Config × Phase}
    (r : system.Reach (D, initial, .wait) s) (mv : system.move s true t) :
    ∃ n, ∀ k, Can system k t → k ≤ n :=
  Proofs.after_mark r mv

/-- A single run from the other input completes infinitely many blocks. -/
theorem unlimited (D : Finset ℕ) : scheduled.Inf (D, atStage .extra, ⟨.wait, [], 0⟩) :=
  Proofs.unlimited D

/-- Only the extra branch can meet the infinite demand, even
without any scheduling restrictions. -/
theorem separated (D : Finset ℕ) :
    system.Inf (D, atStage .extra, .wait) ∧ ¬ system.Inf (D, initial, .wait) :=
  Proofs.separated D

/-- Compactness fails for a fixed periodic named schedule. -/
theorem noncompact : Many scheduled (names, initial, ⟨.wait, [], 0⟩) ∧
    ¬ scheduled.Inf (names, initial, ⟨.wait, [], 0⟩) :=
  ⟨(counting_path 0).2.2, fun h => (separated names).2 ((replay named word).inf rfl h)⟩

/-- The failure forces an orbit-escaping path in this concrete SC pool. -/
theorem escape : ∃ v K x, Pool.RunLimit.EscapeAt (model ℕ).Mt (thr ℕ).sem observer
    names initial .wait [] word v K x :=
  Pool.RunLimit.trace_escape Heap.w1 (Ref.Model.mt_persAct _root_.SSA.Std.localActD16 Heap.w1)
    (Ref.Model.mt_equivariant _root_.SSA.Std.equivariantD16) (thr ℕ).sem_smul finiteOutcomes
    known sound noncompact.1 noncompact.2

theorem not_recurrent : ¬ Pool.RunLimit.Recurrent (model ℕ).Mt (thr ℕ).sem observer names initial .wait := by
  obtain ⟨_, _, _, path⟩ := escape
  exact path.not_recurrent

variable {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit} {D : Finset ℕ} {q z : E.Q}
  {t : ℕ} {T : Tbl ℕ (Heap ℕ) (thr ℕ).Fml} {o : Option (thr ℕ).Fml}
variable [MulAction (FinPerm ℕ) E.Q]

/-- Agreement at every fitting named start on all four other
observations. Holds even when the table and token are arbitrary. -/
theorem agree (sub : names ⊆ D) (start : Start E D T t (share false) o q)
    (fit : Fits (thr ℕ).sem (Cfg.one T t (run (.count 0)) (share false) o) (E.part q)) :
    let c := Cfg.one T t (run .extra) (share false) o
    let d := Cfg.one T t (run (.count 0)) (share false) o
    (∀ ρ z, Ends (model ℕ).Mt (thr ℕ).sem E D c q ρ z ↔ Ends (model ℕ).Mt (thr ℕ).sem E D d q ρ z) ∧
    (∀ z, Covers (model ℕ).Mt (thr ℕ).sem E D c q z ↔ Covers (model ℕ).Mt (thr ℕ).sem E D d q z) ∧
    (∀ z, DivAt (model ℕ).Mt (thr ℕ).sem E D c q z ↔ DivAt (model ℕ).Mt (thr ℕ).sem E D d q z) ∧
    (∀ z, StuckAt (model ℕ).Mt (thr ℕ).sem E D c q z ↔ StuckAt (model ℕ).Mt (thr ℕ).sem E D d q z) :=
  Proofs.agree sub start fit

/-- Strict comparison in the open order on runs. -/
theorem order :
    LeRet (model ℕ).Mt (thr ℕ).sem names (run (.count 0)) (run .extra) (share false) ∧
    ¬ LeRet (model ℕ).Mt (thr ℕ).sem names (run .extra) (run (.count 0)) (share false) :=
  Proofs.order

/-- No square of the original strength with these two invariant
entries can identify them, for any parameters, exit post or target. -/
theorem distinct_images {Z : Type} [Nominal ℕ Z] {Q : Set (Unit × Owned)}
    {J : Set (Stage × Owned)} {J' : Set (Z × Owned)} {sc : Finset ℕ}
    {d : Z → (thr ℕ).Tr (Unit ⊕ Z)} {τ : Stage → Z}
    (sq : Square (poolEqRuns ℕ) Q J J' sc body d τ)
    (a : (.extra, share false) ∈ J) (b : (.count 0, share false) ∈ J) :
    τ .extra ≠ τ (.count 0) :=
  Proofs.distinct_images sq a b

namespace Child

/-- This square holds for every invariant entry, including the
parent's first backedge after detachment. -/
theorem square : Square (poolEqRuns ℕ) ∅ (invariant ℕ) (invariant Unit) names source target erase :=
  Proofs.square

/-- Here uniformity follows directly, even though the name, join
and recurrence checks all fail. -/
theorem same_tree (x : Input ℕ) : Tree.dagger source x = Tree.dagger target (erase x) :=
  Proofs.same_tree x

theorem forgets : ¬ KeepsNames names (invariant ℕ) erase := Proofs.forgets

theorem not_joined : ¬ JoinedBatches (invariant ℕ) source := Proofs.not_joined

theorem valid_entry (s : Stage) : ValidRuns (model ℕ).Mt (thr ℕ).sem
    (Machine.namesPost ∅) (fun _ => ∅) names (Tree.dagger target (.inl s)) (share false) :=
  Proofs.valid_entry s

theorem known (s : Stage) : Known observer names (entry s) .wait :=
  start.known (valid_entry s).sup

theorem sound (s : Stage) : Sound (model ℕ).Mt (thr ℕ).sem observer (names, entry s, .wait) :=
  ((valid_entry s).valid Heap.w1 subset_rfl start (stopOk_empty _) (fits_one_iff.mp fits)).sound

/-- A turn of a specified actor is an internal step. -/
theorem Turn.step {D V : Finset ℕ} {σ ρ : Config} {i : ℕ} (h : Turn D σ i V ρ) :
    system.step (D, σ, .wait) (V, ρ, .wait) :=
  Proofs.turn_system h

/-- One path from either mode keeps both actors live and retains
unbounded demand at every counting position. -/
theorem counting {s : Stage} (mode : s = .count 0 ∨ s = .extra) : ∃ D x, Counting s D x :=
  Proofs.counting mode

theorem not_recurrent {s : Stage} (mode : s = .count 0 ∨ s = .extra) :
    ¬ Pool.RunLimit.RecurrentAt (model ℕ).Mt (thr ℕ).sem names (Tree.dagger target (.inl s)) (share false) :=
  Proofs.child_not_recurrent mode

/-- After n full marked cycles both actors can still run forever
in alternation and no observer move is enabled. -/
theorem completed (n : ℕ) :
    ∃ V σ, scheduled.Reach (names, entry (.count 0), ⟨.wait, [], 0⟩) (V, σ, ⟨.wait, [], n⟩) ∧
      Live σ (.spend 0) ∧ Turn V σ 2 V σ ∧ Turn V σ 3 V σ ∧ ∀ b t, ¬ system.move (V, σ, .wait) b t :=
  Proofs.child_completed n

/-- The upper bound includes every choice of child ID and all
interleavings, even those that delay detachment indefinitely. -/
theorem after_mark {D : Finset ℕ} {s t : Finset ℕ × Config × Phase}
    (r : system.Reach (D, entry (.count 0), .wait) s) (mv : system.move s true t) :
    ∃ n, ∀ k, Can system k t → k ≤ n :=
  Proofs.child_after_mark r mv

/-- One receiving loop of a genuine square fails compactness.
The unbounded demands use a *single* named word. -/
theorem noncompact : Many scheduled (names, entry (.count 0), ⟨.wait, [], 0⟩) ∧
    ¬ system.Inf (names, entry (.count 0), .wait) :=
  ⟨Proofs.child_many, Proofs.child_no_infs names⟩

/-- A repeatable block with a parent turn and a real mark. -/
theorem service_cycle :
    ∃ K σ, scheduled.SReach (names, entry .extra, ⟨.wait, [], 0⟩) (K, σ, ⟨.wait, [], 0⟩) ∧
      Live σ .serve ∧ ∀ V ⊇ K, ∀ i, Turn V σ 2 V σ ∧
        ∃ W a b, V ⊆ W ∧ scheduled.SReach (V, σ, ⟨.wait, [], i⟩) a ∧ scheduled.move a true b ∧
          scheduled.Reach b (W, σ, ⟨.wait, [], i + 1⟩) :=
  Proofs.service_cycle

theorem unlimited : scheduled.Inf (names, entry .extra, ⟨.wait, [], 0⟩) :=
  Proofs.child_unlimited

/-- The two modes have different images under the square. -/
theorem separated :
    system.Inf (names, entry .extra, .wait) ∧ ¬ system.Inf (names, entry (.count 0), .wait) :=
  ⟨(replay named word).inf rfl unlimited, noncompact.2⟩

variable {Z : Type} [Nominal ℕ Z] {Q : Set (Unit × Owned)}
  {J : Set (Input ℕ × Owned)} {J' : Set (Z × Owned)} {sc D : Finset ℕ}
  {d : Z → (thr ℕ).Tr (Unit ⊕ Z)} {τ : Input ℕ → Z} {x : Input ℕ} {p : Owned}

/-- Every semantic square on this source gives the full open
equation, even for other maps, bodies and invariants. -/
theorem unif (sq : Square (poolEqRuns ℕ) Q J J' sc source d τ)
    (base : sc ⊆ D) (arg : supp x ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns ℕ).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger source x) (Tree.dagger d (τ x)) p :=
  Proofs.child_unif sq base arg mem

/-- No genuine square on the parent can identify both service
modes when both initial entries are admitted. -/
theorem distinct_images (sq : Square (poolEqRuns ℕ) Q J J' sc source d τ)
    (a : (.inl .extra, share false) ∈ J) (b : (.inl (.count 0), share false) ∈ J) :
    τ (.inl .extra) ≠ τ (.inl (.count 0)) :=
  Proofs.child_distinct_images sq a b

end Child
end
end SSA.Designated.SC.Std.LockBudget
