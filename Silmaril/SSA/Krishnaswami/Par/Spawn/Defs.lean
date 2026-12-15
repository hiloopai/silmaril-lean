module

public import Silmaril.SSA.Krishnaswami.Par.Race.Thms
public import Silmaril.SSA.Krishnaswami.Par.Seq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Spawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Regions that spawn (lab-assertions-par.md 10.6)

A region that may spawn is a tree whose result is a pair: the result of the region, and
the threads that are still running, as one tree with finite support.

* `spawnR t`: return the thread `t`.
* `seqS c k`, the sequencing `c ;; k`: run `k` against the thread that `c` returns, until `k`
  ends; return what is left of both, interleaved.
* `close c`: run the thread that is returned to its end.
* `lift c`: a tree that does not spawn, as a region that may.
* `close_lift`: `close (lift c) = c`.
* `exitsD_close_spawn`: `close (spawn t ;; lift d)` has the runs of the pool of `t` and `d`.
* `divD_close_spawn`: it diverges exactly when that pool does.
* `not_faults_close_spawn`: it does not fault, if no thread of that pool does.
* `seqS_bind`: `(c ; f) ;; k = c ; (x ↦ f x ;; k)`.
* `iterS`, `iterS_fix`: the loop whose body may spawn, and its equation.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

local instance instNominalPUnit : Nominal 𝔸 PUnit.{u + 1} := Nominal.discrete 𝔸 PUnit

variable (𝔸 S) in
/-- The threads that are still running: one tree, with finite support. -/
abbrev Th : Type u := FsTree 𝔸 S PUnit.{u + 1}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- No thread is running. -/
theorem fs_ret_val : (Tree.fs 𝔸 (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1})).1 =
    Tree.ret PUnit.unit :=
  Tree.fs_val (s := ∅) fun π _ => Tree.smul_ret π _

namespace Sched

variable (𝒮 : M.Sched)

/-! ## The formers -/

/-- Two threads as one. -/
noncomputable def join2 (t₁ t₂ : Tree S.R PUnit.{u + 1}) : Tree S.R PUnit.{u + 1} :=
  Tree.bind (𝒮.inter t₁ t₂) fun _ => Tree.ret PUnit.unit

omit [Nominal 𝔸 X] in
variable (𝔸) in
/-- `spawn`: return the thread. -/
noncomputable def spawnR (t : Tree S.R PUnit.{u + 1}) : Tree S.R (PUnit.{u + 1} × Th 𝔸 S) :=
  Tree.ret (PUnit.unit, Tree.fs 𝔸 t)

/-- After `race`: the result, and what is left of both threads. -/
noncomputable def after (q : (Y × Th 𝔸 S) × Th 𝔸 S) : Tree S.R (Y × Th 𝔸 S) :=
  Tree.ret (q.1.1, Tree.fs 𝔸 (𝒮.join2 q.2.1 q.1.2.1))

/-- `c ;; k`: run `k` against the thread that `c` returns. -/
noncomputable def seqS (c : Tree S.R (X × Th 𝔸 S)) (k : X → Tree S.R (Y × Th 𝔸 S)) :
    Tree S.R (Y × Th 𝔸 S) :=
  Tree.bind c fun p => Tree.bind (𝒮.race p.2.1 (k p.1)) 𝒮.after

/-- Run the thread that is returned to its end. -/
def close (c : Tree S.R (X × Th 𝔸 S)) : Tree S.R X :=
  Tree.bind c fun p => Tree.bind p.2.1 fun _ => Tree.ret p.1

variable (𝔸) in
/-- A tree that does not spawn. -/
noncomputable def lift (c : Tree S.R X) : Tree S.R (X × Th 𝔸 S) :=
  Tree.bind c fun x => Tree.ret (x, Tree.fs 𝔸 (Tree.ret PUnit.unit))

/-- The region returns no thread: the predicate `joined` of par 1.5. -/
def Joined (c : Tree S.R (X × Th 𝔸 S)) : Prop := ∃ c' : Tree S.R X, c = lift 𝔸 c'

/-- The loop whose body may spawn: the threads of the turns so far run beside the next. -/
noncomputable def iterS (c : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)) (p : X × Th 𝔸 S) :
    Tree S.R (Y × Th 𝔸 S) :=
  Tree.dagger (fun p : X × Th 𝔸 S => Tree.bind (𝒮.seqS (Tree.ret p) c) fun q =>
    Tree.ret (match q.1 with
      | Sum.inl y => Sum.inl (y, q.2)
      | Sum.inr x => Sum.inr (x, q.2))) p

/-- What `close` runs after `race`. -/
noncomputable def rest (q : (Y × Th 𝔸 S) × Th 𝔸 S) : Tree S.R Y :=
  Tree.bind (Tree.fs 𝔸 (𝒮.join2 q.2.1 q.1.2.1)).1 fun _ => Tree.ret q.1.1

end Sched

end Machine

end SSA
