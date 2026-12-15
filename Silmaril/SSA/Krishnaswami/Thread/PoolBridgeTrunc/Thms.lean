module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeTrunc.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolBridgeTrunc

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeTrunc.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- A node of the model does not count. -/
theorem trunc_node (k : ℕ) (kd : S.Kind) (v : S.Arg kd)
    (κ : S.Ret kd → Tree (thrSigF 𝔸 Fml S).R X) :
    trunc (k + 1) (node (⟨.inl kd, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inl kd, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => trunc (k + 1) (κ r) :=
  proof_trunc_node k kd v κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- Under a thread node the depth is one less. -/
theorem trunc_thr (k : ℕ) (kd : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml kd)
    (κ : ThrKind.Ret 𝔸 kd → Tree (thrSigF 𝔸 Fml S).R X) :
    trunc (k + 1) (node (⟨.inr kd, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inr kd, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => trunc k (κ r) :=
  proof_trunc_thr k kd v κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- A tree of the model has no thread node: it is itself cut at each depth but `0`. -/
theorem trunc_thrF (k : ℕ) (c : Tree S.R X) :
    trunc (k + 1) (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = thrF c :=
  proof_trunc_thrF k c

/-- The cut at a depth is equivariant. -/
theorem smul_trunc (π : FinPerm 𝔸) (k : ℕ) (c : Tree (thrSigF 𝔸 Fml S).R X) :
    π • trunc k c = trunc k (π • c) :=
  proof_smul_trunc π k c

/-- A support of a thread tree supports the tree cut at a depth. -/
theorem supports_trunc {s : Set 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} (k : ℕ)
    (h : Supports s c) : Supports s (trunc k c) :=
  proof_supports_trunc k h

theorem smul_truncEnd (π : FinPerm 𝔸) (k : ℕ) (e : End 𝔸 Fml S X) :
    π • truncEnd k e = truncEnd k (π • e) :=
  proof_smul_truncEnd π k e

/-- The first segment of a tree cut at a depth: the first segment of the tree, with the tree at
each thread node cut. -/
theorem cut_trunc [Infinite 𝔸] {c : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸}
    (hc : Supports (↑s : Set 𝔸) c) (k : ℕ) :
    cut (trunc (k + 1) c) = bind (cut c) fun e => ret (truncEnd k e) :=
  proof_cut_trunc hc k

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- A safe tree cut at a depth is safe: `⊥` is safe, and the cut keeps the nodes. -/
theorem SafeD.trunc (k : ℕ) (hs : M.SafeD sem Q Sp D c p) :
    M.SafeD sem Q Sp D (Tree.trunc k c) p :=
  SafeD.proof_trunc k hs

/-- Two trees equal at a type, cut at `k + 1`, are in one unfolding of `≈_T` over the trees equal
at a type cut at `k`: the first segments are those of the trees, with the trees at the thread nodes
cut, and under a thread node the depth is one less. -/
theorem TEq.truncF (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hSp : Monotone Sp) (k : ℕ) (h : M.TEq sem Q Sp D c c' p) :
    M.TEqF sem (TEqTrunc M sem k) Q Sp D (Tree.trunc (k + 1) c) (Tree.trunc (k + 1) c') p :=
  TEq.proof_truncF hE hI hW hQ hSp k h

/-- **Two trees equal at a type, cut at the same depth, are in the order of pools.**  By induction on
the depth: at depth `0` both are `⊥`, and at depth `k + 1` they are in one unfolding of `≈_T` over the
trees at depth `k`, under which the order is closed (`TEqF.le`). -/
theorem TEq.le_trunc (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (k : ℕ) (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEq sem Q Sp D c c' p) :
    Pool.LeS M sem Sp D (Tree.trunc k c) (Tree.trunc k c') p :=
  TEq.proof_le_trunc hW hM hE hI hsem k hQ hSp h

end Machine

end SSA
