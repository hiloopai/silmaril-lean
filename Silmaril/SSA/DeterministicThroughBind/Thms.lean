module

public import Silmaril.SSA.DeterministicThroughBind.Defs
public import Silmaril.SSA.DeterministicThrough.Defs
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
import Silmaril.Proofs.SSA.DeterministicThroughBind.Release
import Silmaril.Proofs.SSA.DeterministicThroughBind.Separation
import Silmaril.Proofs.SSA.DeterministicThroughBind.Waiting
import Silmaril.Proofs.SSA.DeterministicThroughBind.Completion
import Silmaril.Proofs.SSA.DeterministicThroughBind.Unfold
import Silmaril.Proofs.SSA.DeterministicThroughBind.Example
import Silmaril.Proofs.SSA.DeterministicThroughBind.Assisted

/-!
# Sequential and loop counterexamples in the standard heap

Independent Lean proofs for **Neel Krishnaswami**’s *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 at
`7b691110cf1b4674d6bfa5a0a45aeaf3c4f6554a`. Krishnaswami identified the
blocked child in (H7) and changed the predicate. See the
[comparison](../../../docs/ssa/ssa-v2/comparisons/deterministic-through-bind.md)
and the [notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

public section

universe u

namespace SSA.DeterministicThroughBind

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {D K : Finset A} {ℓ : A} {p : Part A W F}
  {c : Tree (thrSigF A F S).R X} {σ : Cfg A S W F X}

/-- A supported release preserves through determinacy when its continuation has it
at every released part. The observer may move even before the release. -/
theorem through_release (w1 : NomSepAlg.W1 A W) (hl : ℓ ∈ D) (hc : Supports (↑D : Set A) c)
    (next : ∀ K, D ⊆ K → ∀ R r v, Held sem ℓ R r p v → DetThru M sem K c v) :
    DetThru M sem D (releaseN ℓ c) p :=
  Proofs.release w1 hl hc next

/-- From any state, comparison through a quiet empty pool excludes autonomous
divergence. The constant true test works for every reservation and renaming. -/
theorem no_div_of_through_empty {u : Finset A × Cfg A S W F X × E.Q}
    (quiet : ∀ B N l acc q', ¬ E.move q B N l acc q') (empty : σ.pool.dom = ∅)
    (h : ShLeB387 M sem E D u (K, σ, q)) : ¬ (sys M sem E).Div u :=
  Proofs.no_div quiet empty h

end SSA.DeterministicThroughBind

namespace SSA.DeterministicThroughBind.Lock

open Nom SepAlg Pool Refinement.OpenLock
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {ℓ t : A} {x : X} {D : Finset A} {p : Resource A}

local notation "mach" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "R" => Standard.emptyInv A

/-- Historical T4 fails with a supported constant continuation. Its postcondition
premise holds even without support restrictions on the intermediate result and part. -/
theorem seq_counterexample (hl : ℓ ∈ D) :
    let u := first ℓ ()
    let k := next ℓ
    let p := whole ℓ
    supp p ⊆ D ∧ FunSupports (↑D : Set A) k ∧
    ValidRuns mach sem (mid ℓ) (fun _ => ∅) D u p ∧ DetThru mach sem D u p ∧
    (∀ K, D ⊆ K → ∀ z r, (z, r) ∈ mid ℓ K →
      ValidRuns mach sem (fun _ => Set.univ) (fun _ => ∅) K (k z) r ∧
      DetThru mach sem K (k z) r) ∧
    ValidRuns mach sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind u k) p ∧
    ¬ DetThru mach sem D (Tree.bind u k) p :=
  Proofs.seq_counterexample hl

/-- Historical T5 fails for a supported two-round body. All invariant entries
satisfy the body premises, and the actual dagger is valid on runs. -/
theorem loop_counterexample (hl : ℓ ∈ D) :
    let b := body ℓ
    let J := invariant ℓ
    let p := whole ℓ
    supp p ⊆ D ∧ Supports (↑D : Set A) (Tree.ret false : Code A Bool) ∧
    FunSupports (↑D : Set A) b ∧ Monotone J ∧ (false, p) ∈ J D ∧
    (∀ K a r, (a, r) ∈ J K →
      ValidRuns mach sem (fun K' => sumPost Set.univ (J K')) (fun _ => ∅) K (b a) r ∧
      DetThru mach sem K (b a) r) ∧
    ValidRuns mach sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger b false) p ∧
    ¬ DetThru mach sem D (Tree.dagger b false) p :=
  Proofs.loop_counterexample hl

/-- The original predicate holds at every reservation because no solo run empties the pool. -/
theorem first_through : DetThru mach sem D (first ℓ x) (whole ℓ) :=
  Proofs.first_through

/-- Release and return meet the original predicate at every part, even outside the post. -/
theorem unlock_through (hl : ℓ ∈ D) (hx : Supports (↑D : Set A) (Tree.ret x : Code A X)) :
    DetThru mach sem D (unlock ℓ x) p :=
  Proofs.unlock_through hl hx

/-- No choice of initial reservation restores the original predicate for the composite. -/
theorem not_together : ¬ DetThru mach sem D (together ℓ x) (whole ℓ) :=
  Proofs.not_together

/-- The original prefix fits a named observer that runs the continuation. Together
they can empty the pool, as witnessed by the split simulation. -/
theorem first_assisted (hl : ℓ ∈ D) (ht : t ∈ D) :
    let E := (Pool.Env.still Unit (emp : Resource A)).resume mach sem (next ℓ) (fun _ => False)
    let T := heldTbl ℓ R
    let σ := Cfg.one T t (first ℓ ()) (whole ℓ) none
    ∃ q, Start E D T t (whole ℓ) none q ∧ Fits sem σ (E.part q) ∧
      ∃ τ q', Ends mach sem E D σ q τ q' :=
  Proofs.first_assisted hl ht

/-- The prefix violates the clean-return existence requirement introduced by (H7). -/
theorem first_not_done (hl : ℓ ∈ D) : ¬ DetThruDone mach sem D (first ℓ ()) (whole ℓ) :=
  Proofs.first_not_done hl

section Runs

variable {E : Pool.Env A (Heap A) (Std.Fml A) X}
  {T : Tbl A (Heap A) (Std.Fml A)} {o : Option (Std.Fml A)} {q : E.Q}
  {v : Finset A × Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) X × E.Q}

/-- Named still observer at a held lock with empty invariant. -/
theorem start (hl : ℓ ∈ D) (ht : t ∈ D) :
    Start (Pool.Env.still X (emp : Resource A)) D (heldTbl ℓ R) t (whole ℓ) none PUnit.unit :=
  Proofs.start hl ht

omit [Nominal A X] in
/-- This singleton fits the empty environment part with exactly the specified whole. -/
theorem fits (ℓ t : A) (c : Code A X) :
    FitsAt sem (Cfg.one (heldTbl ℓ R) t c (whole ℓ) none) emp (whole ℓ) :=
  Proofs.fits ℓ t c

omit [Nominal A X] in
/-- A solo prefix run always has a live thread, even if the parent has returned. -/
theorem first_live (hs : (sys mach sem E).SReach (D, Cfg.one T t (first ℓ x) (whole ℓ) o, q) v) :
    v.2.1.pool.dom ≠ ∅ :=
  Proofs.first_live hs

/-- At every fitting start the composite can empty the pool and can reach bottom by
pool steps alone. The observer stays fixed on both paths. -/
theorem together_runs (fit : Fits sem (Cfg.one T t (together ℓ x) (whole ℓ) o) (E.part q)) :
    let start := (D, Cfg.one T t (together ℓ x) (whole ℓ) o, q)
    (∃ K ρ, (sys mach sem E).SReach start (K, ρ, q) ∧ ρ.pool.dom = ∅) ∧ (sys mach sem E).Div start :=
  Proofs.together_runs fit

end Runs

section Trees

variable {Y : Type} (ℓ : A)

omit [Nominal A X] in
/-- Bind leaves this child unchanged across result types. Only the parent resumes. -/
theorem first_bind (x : X) (k : X → Code A Y) :
    Tree.bind (first ℓ x) k = spawn ℓ (k x) :=
  Proofs.first_bind ℓ x k

/-- Two unfoldings give the complete tree for any tail, including bottom. -/
theorem twice (f : Bool → Code A Unit) :
    Tree.dagF (body ℓ) (Tree.dagF (body ℓ) f) false = together ℓ () :=
  Proofs.twice ℓ f

/-- The loop and the composite are equal as trees. -/
theorem dagger_eq : Tree.dagger (body ℓ) false = together ℓ () :=
  Proofs.dagger_eq ℓ

end Trees

end SSA.DeterministicThroughBind.Lock
