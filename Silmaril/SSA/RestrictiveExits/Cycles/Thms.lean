module

public import Silmaril.SSA.RestrictiveExits.Uniform.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Separate

/-!
# Pure uniformity fails for inner equations on Neel Krishnaswami's threaded heap

New independence proof for the original *ssa-v2* rules at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See
`NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-heap-cycles.md`.
The two scheduler programs and the reduction are in `Uniform`.
-/

public section
namespace Silmaril.SSA.RestrictiveExits.Cycles

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std Uniform
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {P : CAssn (thr 𝔸) []}

/-- No inhabited input permits eliminating the unreachable entry by an inner equation.
Both programs have the same partial typing by `Scheduler.both`. -/
theorem separate (h : (P.sat ()).Nonempty) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg false .top (Scheduler.one.emb (thr 𝔸)) (Scheduler.two.emb (thr 𝔸)) P) :=
  HeapTest.excludes h

/-- Exact boundary in the precondition, including the impossible input. -/
theorem equation_iff_empty (P : CAssn (thr 𝔸) []) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg false .top (Scheduler.one.emb (thr 𝔸)) (Scheduler.two.emb (thr 𝔸)) P) ↔
        P.sat () = ∅ :=
  HeapTest.iff_empty P

/-- This witness cannot decide the variant requiring two total typings. -/
theorem padded_no_total (h : (P.sat ()).Nonempty) (ε : Fx) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot .top (Scheduler.two.emb (thr 𝔸)) P ε) :=
  HeapTest.no_total h

/-- Full λ_lab equality fails to lift even on the exact empty resource at a common grade. -/
theorem not_regionS8 : ¬ RegionS8 (specs 𝔸) (eff 𝔸) (ax 𝔸) false := by
  obtain ⟨d, e⟩ := Scheduler.both (𝔸 := 𝔸) .emp
  exact fun f => separate (P := .emp) ⟨_, rfl⟩ (f Scheduler.dead_entry ⟨_, d⟩ ⟨_, e⟩)

/-- Even the refined unfolding premise on the full calculated input cannot force uniqueness. -/
theorem not_loopS8 : ¬ LoopS8 (specs 𝔸) (eff 𝔸) (ax 𝔸) false :=
  fun f => not_regionS8 (heap_iff.mpr f)

/-- A typed outer law breaks the separating invariant on the very same padded
loop. Cancelling a fresh lock and its immediate destruction needs the outer flag. -/
theorem cancel_lock_iff (R : FmlIn (thr 𝔸) []) (F : CAssn (thr 𝔸) [])
    (h : ((R.assn.star F).sat ()).Nonempty) (b : Bool) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg b .top (.newlock R (.destroy (.var .z) (Scheduler.two.emb (thr 𝔸)).wk))
        (Scheduler.two.emb (thr 𝔸)) (R.assn.star F)) ↔ b = true :=
  HeapTest.lock_iff R F h b

end Silmaril.SSA.RestrictiveExits.Cycles
