module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetachFork.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAheadSim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetachFork.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# `detach-past`, for `fork` (equations.md 4.12; theorems.md (L2))

`detach a; fork[P, Q] c r ≃ fork[P, Q] c (b. detach a; r b)`, at each part with which both are safe.

From left to right the pools have one thread until the left forks: the left detaches `a` and is
ahead by the `detach`; when it forks, the right forks the same child and its parent detaches `a`.

From right to left, when the left forks the right detaches `a` and forks the same child.  Then
the pools have two threads, and more as the child forks, and the right is ahead by the `detach`
of `a` until the parent of the left detaches `a` (`ahead_isim`, in `PoolAheadSim`).

* `detachK a κ`: the continuation `κ` of a `fork`, with `detach a` before the parent.
* `daf_mid`, `LeS.detach_fork`: **what `detach a; fork c r` shows, `fork c (b. detach a; r b)` shows.**
* `DFRel`, `dfb_isim`, `LeS.fork_detach`: **what `fork c (b. detach a; r b)` shows, `detach a; fork c r` shows.**
* `EquivS.detach_fork`: **`detach-past`, for `fork`.**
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
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} {t a : 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-! ## From right to left -/

/-- The pool of `fork c (b. detach a; r b)` and the pool of `detach a; fork c r`, along a run of the first:
before the `fork`, and after it, when the second is ahead by the `detach`. -/
inductive DFRelD16 (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t a : 𝔸) {P Qf : Fml}
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (Q : Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the `fork` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D → a ∈ D →
      DFRelD16 sem E t a κ p Q 2
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ), p), tk, out,
          rest⟩, q)
        (D', ⟨T, FMap.single t (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ), p), tk, out,
          rest⟩, q)
  /-- after it -/
  | ahead {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {c : Tree (thrSigF 𝔸 Fml S).R X}
      {p₁ p₁' : Part 𝔸 W Fml} : Join p₁' (hdl W a Q) p₁ →
      AheadRelD16 sem E t a Q emp (detachN a c) c p₁ p₁' n u w → DFRelD16 sem E t a κ p Q n u w

end Pool

end SSA
