module

public import Silmaril.SSA.Krishnaswami.Thread.TEqTrans.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqSmul.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqTrans.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q Q₁ Q₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D₁ D₂ : Finset 𝔸} {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

variable (M sem) in
/-- The relation of the coinduction: `c` and `c''` are equal at the type to a middle tree, knowing
names that together have `D`, and both are safe knowing `D`. -/
def TransRelRev : TEqRel 𝔸 S W Fml X := fun Q Sp D c c'' p =>
  ∃ (c' : Tree (thrSigF 𝔸 Fml S).R X) (D₁ D₂ : Finset 𝔸)
    (Q₁ Q₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)),
    D ⊆ D₁ ∪ D₂ ∧ M.TEqRev sem Q₁ Sp₁ D₁ c c' p ∧ M.TEqRev sem Q₂ Sp₂ D₂ c' c'' p ∧ Monotone Q ∧
      Monotone Sp ∧ supp p ⊆ D ∧ M.SafeDRev sem Q Sp D c p ∧ M.SafeDRev sem Q Sp D c'' p

end Machine

end SSA
