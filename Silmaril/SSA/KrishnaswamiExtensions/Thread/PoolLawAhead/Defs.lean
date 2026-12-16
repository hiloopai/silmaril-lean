module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawAhead.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

/-!
# A pool that is ahead by a `join`, or by a `detach` (equations.md 4.12; theorems.md (L2))

The laws `join-join` and `detach-past` relate two pools of one thread, of which one has done a
`join a`, or a `detach a`, that the other has not done yet.  The table of the one that is behind
has an entry of `a`, and its thread has the handle of `a`.  The table of the one that is ahead has
no entry of `a`, and its thread has what `a` left.

A thread that has no entry may have a run token, so that the pool ahead fits says less than
that the pool behind fits: it does not say that no part has a run token of `a` when `a` has
stopped.  The run token of `a` is what an environment needs to stop `a`, and with no entry of `a`
this is the move `gone`.  So the relation between the two pools has that the pool behind fits.
It is kept, because a move changes the run tokens of the whole only at the id that it forks or
stops (`Move.whole_runs`), and the id that a `fork` makes is new.

* `Tbl.thIns_comm` and the others: the table, with two entries changed.
* `no_two_hdl`: two handles of one thread do not compose.
* `mem_supp_of_hdl`: the id of a handle of a part is a name of the part.
* `Behind sem a Q pq T`: the table `T` has an entry of `a` from which a thread with the handle `a ↦ Q` can
  take `a` off the table and get `pq`: `a` has stopped with `pq`, a part of `Q`; or `a` is running, `Q` has only
  the empty part, and `pq` is empty.  `Behind.tact`: the node that does it, a `join` or a `detach`.
* `TAct.thDel_down`: a node done on the table without `a`, which does not make `a`, is done on the
  table.  `Behind.act_up`: a node done on the table, with a part that composes with the handle
  of `a`, and that is not a `stop` of `a`, is done on the table without `a`.
* `Behind.eact_down`, `Behind.eact_up`: so for a node of the environment.  A `stop` of `a` on the table is
  the move `gone` on the table without `a`.
* `RunOk T a z`: the whole `z` has the run token of `a` exactly if `T` has `a` running.
* `Cfg.whole_env`, `Move.whole_runs`: **the run tokens of the whole after a move**: those before, with
  the token of the thread that a `fork` makes, and without the one that a `stop` takes.
* `Behind.fits_up`, `Behind.fits_down`: the pool ahead fits where the pool behind does; the pool
  behind fits where the pool ahead does, if the run tokens of the whole agree with its entry
  of `a`.
* `EMove.behind_up`: **a move beside the pool behind is a move beside the pool ahead.**
  `EMove.ahead_down`: **a move beside the pool ahead is a move beside the pool behind**, if the pool
  behind fits, the id `a` is known, and a move of the environment makes the names of its
  label.  The pool behind fits again.
* `Step.join_inv`, `Step.detach_inv`: the step of a thread at `join` and at `detach`.
  `FitsAt.join`, `FitsAt.detach`: a thread of a pool that fits, with the handle of a thread that has
  stopped, can join it; with a handle whose formula has only the empty part, it can detach.
* `joinN`, `detachN`: the trees `join a; r` and `detach a; r`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

/-! ## Tables -/

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {a b : 𝔸}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thIns_comm (h : a ≠ b) (e e' : Fml × ThrE (Part 𝔸 W Fml)) :
    (T.thIns a e).thIns b e' = (T.thIns b e').thIns a e := by
  show (⟨T.lk, (T.th.insert a e).insert b e'⟩ : Tbl 𝔸 W Fml) = ⟨T.lk, (T.th.insert b e').insert a e⟩
  rw [fmap_insert_comm T.th h e e']

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thDel_thIns_comm (h : a ≠ b) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    (T.thIns a e).thDel b = (T.thDel b).thIns a e := by
  show (⟨T.lk, (T.th.insert a e).erase b⟩ : Tbl 𝔸 W Fml) = ⟨T.lk, (T.th.erase b).insert a e⟩
  rw [fmap_erase_insert_comm T.th h e]

end Tbl

/-! ## The table behind -/

/-- The table `T` has an entry of `a` from which a thread with the handle `a ↦ Q` takes `a` off the
table and gets `pq`. -/
inductive Behind (sem : Fml → Set (Part 𝔸 W Fml)) (a : 𝔸) (Q : Fml) (pq : Part 𝔸 W Fml) :
    Tbl 𝔸 W Fml → Prop
  /-- `a` has stopped with `pq`: a `join` -/
  | stopped {T : Tbl 𝔸 W Fml} : pq ∈ sem Q → T.th.val a = some (Q, .stopped pq) →
      Behind sem a Q pq T
  /-- `a` is running, and `Q` has only the empty part: a `detach` -/
  | running {T : Tbl 𝔸 W Fml} : pq = emp → (∀ x ∈ sem Q, x = emp) →
      T.th.val a = some (Q, .running) → Behind sem a Q pq T

/-- The run tokens of the whole `z` agree with the entry of `a` in the table: the token of `a` if `a`
is running, and none if it has stopped. -/
def RunOk (T : Tbl 𝔸 W Fml) (a : 𝔸) (z : Part 𝔸 W Fml) : Prop :=
  (∀ Q, T.th.val a = some (Q, .running) → z.2.2.2.val a = some ⟨Q⟩) ∧
    ∀ Q x, T.th.val a = some (Q, .stopped x) → z.2.2.2.val a = none

/-- `join a; r` -/
noncomputable abbrev joinN (a : 𝔸) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => r

/-- `detach a; r` -/
noncomputable abbrev detachN (a : 𝔸) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => r

end Pool

end SSA
