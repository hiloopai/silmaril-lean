module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafe.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable (M : Machine 𝔸 S W)

variable {Fml : Type u} [Nominal 𝔸 Fml]
  (sem : Fml → Set (Part 𝔸 W Fml)) (Ψ : SegPred M)
  (gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop) {X : Type u} [Nominal 𝔸 X]

/-- One unfolding of `π`-safety.  `Ψ` is the predicate on segments, and `gen a p` says that the
generator of the thread node `a`, at the part `p`, has `π`. -/
structure PiSafeFRev (R : SafeRelD 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop where
  /-- the names known support the tree -/
  sup : Supports (↑D : Set 𝔸) c
  /-- the first segment has the predicate -/
  seg : Ψ (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1
  /-- an end that is an exit is in the postcondition -/
  exit : ∀ (D' : Finset 𝔸) (x : X) (h' : W),
    M.SegEnd D (Tree.cut c) p.1 D' (Sum.inl x) h' → (x, ((h', p.2) : Part 𝔸 W Fml)) ∈ Q D'
  /-- at an end that is a thread node, the generator has `π` and the clause of the node holds -/
  node : ∀ (D' : Finset 𝔸) (t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (h' : W),
    M.SegEnd D (Tree.cut c) p.1 D' (Sum.inr t) h' →
      (∀ a κ, t.1 = Tree.node a κ → gen a (h', p.2)) ∧ M.SafeDFRev sem R Q Sp D' t.1 (h', p.2)

/-- `π`-safety: the greatest relation with the clauses. -/
def PiSafeRev : SafeRelD 𝔸 S W Fml X := fun Q Sp D c p =>
  ∃ R : SafeRelD 𝔸 S W Fml X, R Q Sp D c p ∧
    ∀ Q Sp D c p, R Q Sp D c p → M.PiSafeFRev sem Ψ gen R Q Sp D c p

end Machine

end SSA
