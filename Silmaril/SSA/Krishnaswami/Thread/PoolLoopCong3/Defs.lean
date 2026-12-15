module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong2.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The pool before the loop goes on (for (P4), loops)

Lemmas about the pool whose threads return, beside the environment that goes on with the loop
(`PoolResume`), for the infinite half of the congruence of `≤` for loops.

* `Tree.lift c`: the body `c` with its exits on the left twice: its loop is the loop of `c` that
  returns on the left (`Tree.dagger_lift`), and cut off it is the rounds of `c` (`Tree.cutOff_lift`).
  `Tree.lift_same`: followed by the loop of `c`, the two are the same tree.
* `FMap.mapVal`, `Cfg.inl`, `prel_inl`: the pool whose threads return on the left.
* `move_shadow`: a move of the environment beside one of two pools that go on is the move beside
  the other.
* `PRel.cont_of_shadow`: the loop that returns on the left and the loop cut off, followed by the loop.
* `only t Q`: the postconditions of a pool whose thread `t` only returns, in `Q`.  `Kept`: such a pool is
  good, and its outbox has only results of `t`, in `Q`.  `Kept.step`, `Kept.move`, `Kept.reach`.
  `GoodQ.only_setThr`: another tree for `t`.  `Kept.unret`: the pool before `t` returned.
* `FRel.setPool`, `BRel.of_cont`, `FRel.hybrid`: the two readings, for another first pool with the
  same threads.  `Unret.func`, `Unret.single`.
* `reach_names`: a run knows more names.
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- The body of a loop, with its exits on the left twice. -/
noncomputable def lift (c : X → Tree R (Y ⊕ X)) (x : X) : Tree R ((Y ⊕ X) ⊕ X) :=
  bind (c x) (Sum.elim (fun y => ret (Sum.inl (Sum.inl y))) fun x' => ret (Sum.inr x'))

end Tree

/-! ## A finite map, with its values changed -/

namespace FMap

variable {𝔸 β γ : Type*}

/-- The finite map with `f` at each value. -/
def mapVal (f : β → γ) (m : FMap 𝔸 β) : FMap 𝔸 γ :=
  ⟨m.dom, fun a => (m.val a).map f, fun a => by
    rw [m.hdom]
    cases m.val a <;> simp⟩

end FMap

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

/-- The pool whose threads return on the left. -/
noncomputable def Cfg.inl (σ : Cfg 𝔸 S W Fml Y) : Cfg 𝔸 S W Fml (Y ⊕ A) :=
  ⟨σ.toTbl, σ.pool.mapVal fun e => (Tree.bind e.1 fun y => Tree.ret (Sum.inl y), e.2), σ.tok,
    σ.out.mapVal fun e => (Sum.inl e.1, e.2), σ.rest⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-! ## A pool whose thread `t` only returns -/

/-- The postconditions at `ret` of the threads of a pool whose thread `t` only returns, in `Q`. -/
def only (t : 𝔸) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (s : 𝔸) (D : Finset 𝔸) :
    Set (X × Part 𝔸 W Fml) :=
  {e | s = t ∧ e ∈ Q D}

/-- The pool `σ` is good for a thread `t` that only returns, in `Q`, and its outbox has only results
of `t`, in `Q`. -/
structure Kept (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (g : Part 𝔸 W Fml) : Prop where
  /-- the pool is good -/
  good : GoodQ M sem (only t Q) D σ g
  /-- the outbox -/
  out : ∀ s x p, σ.out.val s = some (x, p) → s = t ∧ (x, p) ∈ Q D

end Pool

end SSA
