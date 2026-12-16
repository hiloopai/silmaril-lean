module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBeside.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetach.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

/-!
# `detach-past`, for a node of the table other than `fork` (equations.md 4.12; theorems.md (L2))

`detach a; N; r ≃ N; detach a; r`, for `N` a `join`, a `detach`, a `newlock`, an `acquire`, a `release` or a
`destroy`, at each part with which both are safe. For `release`, this version also assumes
`LocksPrecise sem p` in the initial part. At the original pin `80df7ea`,
`SafeD` does not ask for precision at `release`. Silmaril therefore supplies
it explicitly in `TAct.unframe_hdl`, `db_isim`, `LeS.past_detach` and
`EquivS.detach_past`. The forward direction `LeS.detach_past` needs no
such assumption.

From left to right, the left detaches `a` and is ahead by the `detach` until it does `N`
(`Thread/PoolLawAhead.lean`); then the right does `N` and the `detach`.  From right to left, when the
left does `N` the right does the `detach` and `N`, and is ahead by the `detach` until the left does
it.  The node `N` is done with the handle of `a` in the part, or without it: the handle is a
frame of it (`TAct.frame`, `TAct.unframe_hdl`).  A `newlock` and a `release` give up the same part with
the handle as without it, since the formula is precise and the thread is safe without the
handle.

* `not_mem_of_join_hdl`, `hdl_none_of_sub`, `join_split_hdl`, `join_hdl_left`: parts with a handle.
* `Step.node_inv`: the step of a thread at a node of the table other than `fork` and `stop`.
* `TAct.unframe_hdl`: a node done with a part that has the handle of `a` is done without the
  handle, by a thread that is safe without it.
* `DARel`, `DAMid`, `da_mid`, `da_isim`, `LeS.detach_past`: **what `detach a; N; r` shows, `N; detach a; r` shows.**
* `DBRel`, `db_isim`, `LeS.past_detach`: **what `N; detach a; r` shows, `detach a; N; r` shows.**
* `EquivS.detach_past`: **`detach-past`**, for a node of the table other than `fork`.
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
  {M : Machine 𝔸 S W}

/-! ## From left to right -/

/-- The pool of `detach a; N; κ` and the pool of `N; κ'`, along a run of the first.  For a node other
than `fork`, `κ'` is `detach a; κ`. -/
inductive DARel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t a : 𝔸)
    {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    (κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the `detach` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D → a ∈ D →
      DARel sem E t a κ κ' p 2
        (D, ⟨T, FMap.single t (detachN a (Tree.node ⟨.inr k, v⟩ κ), p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (Tree.node ⟨.inr k, v⟩ κ', p), tk, out, rest⟩, q)
  /-- the left has detached `a`, and the right has taken no step: it fits -/
  | mid {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} {Q : Fml}
      {p₀ : Part 𝔸 W Fml} : D' ⊆ D → a ∈ D → (∀ x ∈ sem Q, x = emp) → Behind sem a Q emp T →
      Join p₀ (hdl W a Q) p →
      Fits sem (⟨T, FMap.single t (Tree.node ⟨.inr k, v⟩ κ', p), tk, out, rest⟩ :
        Cfg 𝔸 S W Fml X) (E.part q) →
      DARel sem E t a κ κ' p 1
        (D, ⟨T.thDel a, FMap.single t (Tree.node ⟨.inr k, v⟩ κ, p₀), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (Tree.node ⟨.inr k, v⟩ κ', p), tk, out, rest⟩, q)
  /-- both have done the two -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      DARel sem E t a κ κ' p 0 u w

variable {E : Env 𝔸 W Fml X} {t a : 𝔸} {k : ThrKind.{u}}
  {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- What the right does when the left, which has detached `a`, does its node: steps to the pool of
the left, knowing fewer names. -/
def DAMid (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t a : 𝔸)
    {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    (κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Prop :=
  ∀ {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q} {Q : Fml} {p₀ : Part 𝔸 W Fml}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}, D' ⊆ D → a ∈ D → (∀ x ∈ sem Q, x = emp) →
    Behind sem a Q emp T → Join p₀ (hdl W a Q) p →
    Fits sem (⟨T, FMap.single t (Tree.node ⟨.inr k, v⟩ κ', p), tk, out, rest⟩ :
      Cfg 𝔸 S W Fml X) (E.part q) →
    (sys M sem E).step
      (D, ⟨T.thDel a, FMap.single t (Tree.node ⟨.inr k, v⟩ κ, p₀), tk, out, rest⟩, q) u' →
    ∃ w₁ w', (sys M sem E).step
        (D', ⟨T, FMap.single t (Tree.node ⟨.inr k, v⟩ κ', p), tk, out, rest⟩, q) w₁ ∧
      (sys M sem E).SReach w₁ w' ∧ w'.2 = u'.2 ∧ w'.1 ⊆ u'.1

/-! ## From right to left -/

/-- The pool of `N; detach a; κ` and the pool of `detach a; N; κ`, along a run of the first.  The part
`p` is `p₀` with the handle of `a`, whose formula is `Q`. -/
inductive DBRel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t a : 𝔸)
    {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml)
    (Q : Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the node -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D →
      DBRel sem E t a κ p Q 2
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x), p), tk, out,
          rest⟩, q)
        (D', ⟨T, FMap.single t (detachN a (Tree.node ⟨.inr k, v⟩ κ), p), tk, out, rest⟩, q)
  /-- the left has done the node, and the right the `detach` and the node: it is ahead by the
  `detach` -/
  | mid {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
      {c : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₁' : Part 𝔸 W Fml} : D' ⊆ D →
      Behind sem a Q emp T → Join p₁' (hdl W a Q) p₁ →
      DBRel sem E t a κ p Q 1
        (D, ⟨T, FMap.single t (detachN a c, p₁), tk, out, rest⟩, q)
        (D', ⟨T.thDel a, FMap.single t (c, p₁'), tk, out, rest⟩, q)
  /-- both have done the two -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      DBRel sem E t a κ p Q 0 u w

end Pool

end SSA
