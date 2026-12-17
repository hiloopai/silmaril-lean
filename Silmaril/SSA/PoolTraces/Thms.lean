module

public import Silmaril.SSA.PoolTraces.Defs
public import Silmaril.SSA.PoolTraces.Pairs.Defs
import Silmaril.Proofs.SSA.PoolTraces.Words
import Silmaril.Proofs.SSA.PoolTraces.Pairs

/-! Named traces and in-step runs for Neel Krishnaswami's *ssa-v2*.
See [the guide](../../../docs/ssa/guides/ssa-pool-traces.md) for the observation model. -/

public section

namespace SSA.Pool.PoolTraces

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {E : Env 𝔸 W Fml X} {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {A D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q q' : E.Q}

section Words
variable [MulAction (FinPerm 𝔸) E.Q]

omit [∀ k, Nominal 𝔸 (S.Arg k)]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Reading strictly advances the word, even if the underlying state repeats. -/
theorem consumes {v v' : Cursor E} {B N l b} {more : Tail E} (h : Read D more v B N l b v') :
    (∃ e : Letter E, v.pending = e :: v'.pending ∧ b = e.mark ∧ v'.block = v.block) ∨
    (∃ f, more = some f ∧ v.pending = [] ∧ b = true ∧
      v'.pending = (f v.block).2 ∧ v'.block = v.block + 1) :=
  Proofs.consumes h

/-- The trace tester obeys the source's freshness and no-invention contract. -/
theorem named (hn : E.Named D) (more : Tail E) : (along D more).Named D :=
  Proofs.named hn more

/-- Erasing the cursor gives actual steps and moves beside the
original observer, with the same pool and reservation. -/
theorem replay (hn : E.Named D) (more : Tail E) :
    Sys.Sim (sys M sem (along D more)) (sys M sem E) (fun v s => (v.1, v.2.1, v.2.2.state) = s) :=
  Proofs.replay hn more

/-- Termination at the given pool and environment state. -/
theorem ends_iff (hn : E.Named D) :
    Ends M sem E A σ q τ q' ↔ ∃ w : List (Letter E),
      Ends M sem (along D (none : Tail E)) A σ ⟨q, w, 0⟩ τ ⟨q', [], 0⟩ :=
  Proofs.ends_iff hn

/-- Coverage of the given state by a finite run. -/
theorem covers_iff (hn : E.Named D) :
    Covers M sem E A σ q q' ↔ ∃ w : List (Letter E),
      Covers M sem (along D (none : Tail E)) A σ ⟨q, w, 0⟩ ⟨q', [], 0⟩ :=
  Proofs.covers_iff hn

/-- After the word, pool steps alone diverge or reach bottom. -/
theorem divAt_iff (hn : E.Named D) :
    DivAt M sem E A σ q q' ↔ ∃ w : List (Letter E),
      DivAt M sem (along D (none : Tail E)) A σ ⟨q, w, 0⟩ ⟨q', [], 0⟩ :=
  Proofs.divAt_iff hn

/-- An infinite run is witnessed by one infinite word with infinitely many marks. -/
theorem infs_iff (hn : E.Named D) :
    Infs M sem E A σ q ↔ ∃ w : List (Letter E), ∃ f,
      Infs M sem (along D (some f : Tail E)) A σ ⟨q, w, 0⟩ :=
  Proofs.infs_iff hn

end Words

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- Testing all named words is complete for inclusion beside named environments. -/
theorem shows_iff :
    ShowsLeS M sem Sp D c c' p ↔ TraceShows M sem Sp D c c' p :=
  Proofs.shows_iff

/-- Refinement, including safety. Use the empty stop postcondition for `Pool.Le`. -/
theorem le_iff : LeS M sem Sp D c c' p ↔ TraceLe M sem Sp D c c' p :=
  ⟨fun h => ⟨h.safe, h.safe', shows_iff.mp h.shows⟩,
    fun h => ⟨h.1, h.2.1, shows_iff.mpr h.2.2⟩⟩

/-- Equivalence is mutual trace inclusion of safe programs. -/
theorem equiv_iff : EquivS M sem Sp D c c' p ↔
    TraceLe M sem Sp D c c' p ∧ TraceLe M sem Sp D c' c p :=
  and_congr le_iff le_iff

variable {a b : Cfg 𝔸 S W Fml X} {s : Whole S E} {v v' : PairState S E}
  {xs : ℕ → Whole S E} {ys : ℕ → PairState S E} {ticks : ℕ → Tick}

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- Obtain both side parts for any fitting split with known identifiers. -/
theorem align {D : Finset 𝔸} {q : E.Q} (h : Split σ a b)
    (hf : Fits sem σ (E.part q)) (hi : σ.pool.dom ∪ σ.out.dom ⊆ D) :
    ∃ g k, Aligned sem (D, σ, q) (⟨D, a, b.withTbl σ.toTbl, g, k, q⟩ : PairState S E) :=
  Proofs.align h hf hi

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- The two readings share the table. -/
theorem swap (h : Aligned sem s v) : Aligned sem s v.swap :=
  Proofs.swap h

omit [Nominal 𝔸 X] in
/-- An internal step is observed by the peer as a matching move. -/
theorem acting_views (h : Acting M sem E v v') :
    (W3 M sem E).a v.view v'.view ∧ (W3 M sem E).b v.swap.view v'.swap.view :=
  Proofs.acting_views h

omit [Nominal 𝔸 X] in
/-- Both peers see the outside move with its mark. -/
theorem external_views {b : Bool} (h : External sem v b v') :
    (W3 M sem E).m v.view b v'.view ∧ (W3 M sem E).m v.swap.view b v'.swap.view :=
  Proofs.external_views (M := M) h

/-- Decompose whole transitions, preserving divergence and marked infinite runs. -/
theorem split (hw : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (paired M sem E)
      (fun s v => Aligned sem s v ∧ Good M sem s.1 s.2.1 (E.part s.2.2)) :=
  Proofs.split hw

omit [Nominal 𝔸 X] in
/-- Reassemble paired transitions, preserving divergence and marked infinite runs. -/
theorem merge :
    Sys.Sim (paired M sem E) (sys M sem E) (fun v s => Aligned sem s v) :=
  Proofs.merge

/-- (P2) Split a concrete finite or infinite run tick for tick. -/
theorem split_run (hw : NomSepAlg.W1 𝔸 W) (h : Aligned sem (xs 0) v)
    (hg : Good M sem (xs 0).1 (xs 0).2.1 (E.part (xs 0).2.2))
    (hr : Runs (sys M sem E) ticks xs) :
    ∃ ys, ys 0 = v ∧ Runs (paired M sem E) ticks ys ∧ ∀ i, Aligned sem (xs i) (ys i) :=
  Proofs.split_run hw h hg hr

omit [Nominal 𝔸 X] in
/-- (P2) Merge synchronized local choices into a run with the same schedule. -/
theorem merge_run (h : Aligned sem s (ys 0)) (hr : Runs (paired M sem E) ticks ys) :
    ∃ xs, xs 0 = s ∧ Runs (sys M sem E) ticks xs ∧ ∀ i, Aligned sem (xs i) (ys i) :=
  Proofs.merge_run h hr

omit [Nominal 𝔸 X] in
/-- Each projection is itself a run in the source’s side-by-side system. -/
theorem local_runs (hr : Runs (paired M sem E) ticks ys) :
    Runs (W3 M sem E).joined ticks (fun i => (ys i).view) ∧
    Runs (W3 M sem E).joined ticks (fun i => (ys i).swap.view) :=
  Proofs.local_runs hr

/-- A bottom thread or an infinite pool-only schedule in either reading suffices. -/
theorem div_iff (hw : NomSepAlg.W1 𝔸 W) (h : Aligned sem s v)
    (hg : Good M sem s.1 s.2.1 (E.part s.2.2)) :
    (sys M sem E).Div s ↔ (paired M sem E).Div v :=
  ⟨(split hw).div ⟨h, hg⟩, merge.div h⟩

/-- Infinite coverage counts external marked moves. -/
theorem inf_iff (hw : NomSepAlg.W1 𝔸 W) (h : Aligned sem s v)
    (hg : Good M sem s.1 s.2.1 (E.part s.2.2)) :
    (sys M sem E).Inf s ↔ (paired M sem E).Inf v :=
  ⟨(split hw).inf ⟨h, hg⟩, merge.inf h⟩

end SSA.Pool.PoolTraces
