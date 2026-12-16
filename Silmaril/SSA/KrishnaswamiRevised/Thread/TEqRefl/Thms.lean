module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqSmul.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqRefl

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRefl.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-! ## The clause gives one thing -/

/-- The clause of a thread node in safety, which is for one split of the part, holds of every part
that the clause gives: the split is determined.  At a `release` this uses that the formula of the
lock is precise, which the clause of `release` says.  The names of the parts are known. -/
theorem SafeDFRev.gives {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hW1 : NomSepAlg.W1 𝔸 W)
    (hF₀ : M.SafeDFRev sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hp : supp p ⊆ G) {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}
    {G' : Finset 𝔸} {p' : Part 𝔸 W Fml} (hg : Gives sem G p k v r m G' p') :
    R (m.post Q) (m.stop sem Sp) G' (κ r) p' ∧ supp p' ⊆ G' :=
  SafeDFRev.proof_gives hW1 hF₀ hp hg

/-! ## The bisimulation of the first segment, and reflexivity -/

/-- `~` is included in `≈_T` on the safe trees: two trees related by the bisimulation of the first
segment (`Thread/Bisim.lean`), both safe at a part whose names are known, are equal at the type
there.  The postconditions are monotone in the names known.

`~` relates the continuations of a thread node at every result, and `≈_T` asks them at the results
that the clause of the node gives, with the part it gives.  Safety is carried to the ends of the
first segments by `SafeD.aexits`, and through a thread node by `SafeDF.gives`. -/
theorem Bisim.tEqRev (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hQ : Monotone Q) (hSp : Monotone Sp)
    {c' : Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hb : M.Bisim c c') (hs : M.SafeDRev sem Q Sp D c p) (hs' : M.SafeDRev sem Q Sp D c' p) :
    M.TEqRev sem Q Sp D c c' p :=
  Bisim.proof_tEqRev hI hW hQ hSp hp hb hs hs'

/-- (G5) (a), reflexivity: a safe tree is equal to itself at the type, at a part whose names are
known.  The postconditions are monotone in the names known.  It is `Bisim.tEq` at the reflexivity
of `~`. -/
theorem TEqRev.refl (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (hs : M.SafeDRev sem Q Sp D c p) : M.TEqRev sem Q Sp D c c p :=
  Bisim.tEqRev hI hW hQ hSp hp (Bisim.refl ⟨D, hs.supports⟩) hs hs

end Machine

end SSA
