module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolBridgeNode

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeNode.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {G : Finset 𝔸}
  {p : Part 𝔸 W Fml}

/-- A thread node alone, other than `fork`, is safe for the results and the parts that its clause
gives, if the node followed by some `κ` is safe. -/
theorem safeD_op_givesRev {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hk : k ≠ .fork)
    (hs : M.SafeDRev sem Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p) :
    M.SafeDRev sem (givesPost sem G p k v) Sp G
      (Tree.op (R := (thrSigF 𝔸 Fml S).R) (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) p :=
  proof_safeD_op_givesRev hk hs

/-- **(P4) at a thread node, by what its clause gives.**  Let the node followed by `κ` and the node
followed by `κ'` be safe.  Let `κ r ≤ κ' r` at each result `r` and each part that the clause of the
node gives, knowing the names that it gives: for a thread that may stop with a part of `Sp`, and,
for a child of a `fork`, with a part of the formula of the `fork`.  Then the node followed by `κ` is
below the node followed by `κ'`. -/
theorem LeSRev.thr (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp G
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp G
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hle : ∀ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml) (G' : Finset 𝔸) (p' : Part 𝔸 W Fml),
      Gives sem G p k v r m G' p' → LeSRev M sem (m.stop sem Sp) G' (κ r) (κ' r) p') :
    LeSRev M sem Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  LeSRev.proof_thr hW hM hE hI hsem hSpm hs hs' hle

end Pool

end SSA
