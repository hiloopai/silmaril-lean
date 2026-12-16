module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawJoin.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

/-!
# `join-join` (equations.md 4.12; theorems.md (L2))

`join a; join b; r ≃ join b; join a; r`, at each part with which both are safe.

The left joins `a` when `a` has stopped; the right waits for `b`.  Until `b` has stopped the left is
ahead by the `join` of `a` (`Thread/PoolLawAhead.lean`): the moves of the environment beside the one
are moves beside the other.  When the left joins `b`, the right joins `b` and then `a`, and the two
pools are the same.

The thread has the handle of `a`, so no other thread joins `a` or detaches it; `a` has stopped, so
no part has its run token, and no move stops it; and its id is known, so no `fork` makes it
again.  The run token is what the pools without it lacked: there an environment could have
the move `gone a`, which saw whether the table had an entry of `a`.

* `JJRel`: the pool of `join a; join b; r` and the pool of `join b; join a; r`, along a run of the first.
* `jj_isim`: the relation is kept.
* `LeS.join_join`, `EquivS.join_join`: **`join-join`.**
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- The pool of `join a; join b; r` and the pool of `join b; join a; r`, along a run of the first. -/
inductive JJRel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t a b : 𝔸)
    (r : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the first `join` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D → a ∈ D →
      JJRel sem E t a b r p 2
        (D, ⟨T, FMap.single t (joinN a (joinN b r), p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (joinN b (joinN a r), p), tk, out, rest⟩, q)
  /-- the left has joined `a`, and the right has taken no step: it fits -/
  | mid {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} {Q : Fml}
      {pq p₀ p₁ : Part 𝔸 W Fml} : D' ⊆ D → a ∈ D → supp pq ⊆ D → pq ∈ sem Q →
      T.th.val a = some (Q, .stopped pq) → Join p₀ (hdl W a Q) p → Join p₀ pq p₁ →
      Fits sem (⟨T, FMap.single t (joinN b (joinN a r), p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X)
        (E.part q) →
      JJRel sem E t a b r p 1
        (D, ⟨T.thDel a, FMap.single t (joinN b r, p₁), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (joinN b (joinN a r), p), tk, out, rest⟩, q)
  /-- both have joined the two -/
  | done {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : v.1 ⊆ u.1 → v.2 = u.2 →
      JJRel sem E t a b r p 0 u v

end Pool

end SSA
