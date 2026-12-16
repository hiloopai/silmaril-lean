module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBeside.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLawDetach

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetach.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

/-!
# `detach-past`, for a node of the table other than `fork` (equations.md 4.12; theorems.md (L2))

`detach a; N; r ≃ N; detach a; r`, for `N` a `join`, a `detach`, a `newlock`, an `acquire`, a `release` or a
`destroy`, at each part with which both are safe.

From left to right, the left detaches `a` and is ahead by the `detach` until it does `N`
(`Thread/PoolLawAhead.lean`); then the right does `N` and the `detach`.  From right to left, when the
left does `N` the right does the `detach` and `N`, and is ahead by the `detach` until the left does
it.  The node `N` is done with the handle of `a` in the part, or without it: the handle is a
frame of it (`TAct.frame`, `TAct.unframe_hdlRev`).  A `newlock` and a `release` give up the same part with
the handle as without it, since the formula is precise and the thread is safe without the
handle.

* `not_mem_of_join_hdl`, `hdl_none_of_sub`, `join_split_hdl`, `join_hdl_left`: parts with a handle.
* `Step.node_inv`: the step of a thread at a node of the table other than `fork` and `stop`.
* `TAct.unframe_hdlRev`: a node done with a part that has the handle of `a` is done without the
  handle, by a thread that is safe without it.
* `DARel`, `DAMid`, `da_mid`, `da_isim`, `LeSRev.detach_past`: **what `detach a; N; r` shows, `N; detach a; r` shows.**
* `DBRel`, `db_isimRev`, `LeSRev.past_detach`: **what `N; detach a; r` shows, `detach a; N; r` shows.**
* `EquivSRev.detach_past`: **`detach-past`**, for a node of the table other than `fork`.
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

/-! ## A node, without the handle -/

/-- **A node done with a part that has the handle of `a` is done without the handle**, and the part
after is the part after with the handle: for a thread at the node that is safe without the
handle.  The node is not a `join` or a `detach` of `a`, and a `newlock` or a `release` gives up a part
that has not the handle, because the formula is precise. -/
theorem TAct.unframe_hdlRev {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    {T T₁ : Tbl 𝔸 W Fml} {p p₀ p₁ : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hs₀ : M.SafeDRev sem Qr Sp D₀ c p₀) (hn : NodeOf c l B N c') (hact : TAct sem T p l T₁ p₁)
    (hj : Join p₀ (hdl W a Q) p) :
    ∃ p₁', TAct sem T p₀ l T₁ p₁' ∧ Join p₁' (hdl W a Q) p₁ :=
  TAct.proof_unframe_hdlRev hs₀ hn hact hj

variable {E : Env 𝔸 W Fml X} {t a : 𝔸} {k : ThrKind.{u}}
  {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **The relation is kept.**  When the left does the node, the right does the `detach` and the node:
it can do the node without the handle, since it is safe after the `detach`.  The `detach` of the
left is then no step of the right. -/
theorem db_isimRev {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hj : Join p₀ (hdl W a Q) p) (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : M.SafeDRev sem Qr Sp D₀ (Tree.node ⟨.inr k, v⟩ κ) p₀) :
    (sys M sem E).ISim (sys M sem E) (DBRel (S := S) sem E t a κ p Q) :=
  proof_db_isimRev hk hk' hj hQ hs₀

/-! ## The law -/

/-- **What `detach a; N; κ` shows, `N; detach a; κ` shows**, at each part with which both are safe: for
`N` a node of the table other than `fork` and `stop`. -/
theorem LeSRev.detach_past {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    LeSRev M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p :=
  LeSRev.proof_detach_past hk hk' hs hs'

/-- **What `N; detach a; κ` shows, `detach a; N; κ` shows**, at each part with which both are safe. -/
theorem LeSRev.past_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    LeSRev M sem Sp D (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x))
      (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p :=
  LeSRev.proof_past_detach hk hk' hs hs'

/-- **`detach-past`**, for a node of the table other than `fork`: `detach a; N; κ ≃ N; detach a; κ`, at
each part with which both are safe.  That `N` is not a `join` or a `detach` of `a` is not asked: then
the left is not safe. -/
theorem EquivSRev.detach_past {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    EquivSRev M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p :=
  ⟨LeSRev.detach_past hk hk' hs hs', LeSRev.past_detach hk hk' hs hs'⟩

end Pool

end SSA
