module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAheadSim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkJoin.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# `fork-join` (equations.md 4.12; theorems.md (L2))

`fork[P, Q] c (a. join a; r) ≃ c ; r`, at each part with which both are safe, for a thread that does not
stop, and for a body `c` in which no child of a `fork` returns (`Tree.ChildStops`).  The tree of a
region has that; the trees of the two sides are not the same for a tree that has not, since `;`
goes into both branches of a `fork`.

From left to right the left forks `a`, which is no step of the right.  Then the child `a` of the left
and the thread of the right take the same steps (`FJMid.step_child`), and so do the threads that
the body forks, until `a` stops; the left is then behind by the `join` of `a` (`ahead_isim_join`).  The
body does not stop the thread: the right is safe.

From right to left the right forks first, with a name that the left may know (`PoolLe.of_sreach_le`).
Then the thread of the left and the child of the right take the same steps (`FJMid.step_body`);
when the body has returned, the child stops, the parent joins it, and the pools are the same.

* `Step.stop_inv`: the step of a thread at `stop` that the table has running.
* `FJMid.move_down`, `FJMid.move_up`: a move beside one pool is the move beside the other.
* `FJMid.stop_join_eq`, `FJMid.finish`: after the body, the child stops and the parent joins it.
* `FJRel`, `fj_isim`, `LeS.fork_join`: **what `fork c (a. join a; r)` shows, `c ; r` shows.**
* `PoolLe.of_sreach_le`: a pool that comes by steps to a pool above another, knowing more, is
  above it.
* `JFRel`, `jf_isim`, `LeS.join_fork`: **what `c ; r` shows, `fork c (a. join a; r)` shows.**
* `EquivS.fork_join`: **`fork-join`.**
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

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

/-- The pool of `fork c (a. join a; r)` and the pool of `c ; r`, along a run of the first: before the `fork`; in
the middle of the body; and after it, when the first is behind by the `join`. -/
inductive FJRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸)
    (P Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Z : Type u} (c : Tree (thrSigF 𝔸 Fml S).R Z) (r : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the `fork` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (Tree.bind c fun _ => r) p →
      FJRel M sem E t P Q κs c r p 3
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (Tree.bind c fun _ => r, p), tk, out, rest⟩, q)
  /-- in the middle of the body -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z} : D' ⊆ D → a ∈ D →
      FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (Tree.bind x fun _ => r) ps →
      FJRel M sem E t P Q κs c r p 2 (D, τ, q) (D', σ, q)
  /-- the child has stopped -/
  | ahead {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} : Join pp (hdl W a Q) pp' → Join pp px ps →
      AheadRelD16 sem E t a Q px (joinN a r) r pp' ps n u w → FJRel M sem E t P Q κs c r p n u w

section Sim

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- The pool of `c ; r` and the pool of `fork c (a. join a; r)` after its `fork`, along a run of the first: in
the middle of the body; and after it, when the pools are the same. -/
inductive JFRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (Z : Type u) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- in the middle of the body -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z} : D' ⊆ D → a ∈ D →
      FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind x fun _ => r) ps →
      M.SafeDRev sem (fun _ => ∅) (fun _ => sem Q) D (Tree.bind x fun _ => stopN κs) px →
      Known E D σ q → Fits sem τ (E.part q) →
      JFRel M sem E t Q κs Z r 0 (D, σ, q) (D', τ, q)
  /-- after the body -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      JFRel M sem E t Q κs Z r 0 u w

end Sim

end Pool

end SSA
