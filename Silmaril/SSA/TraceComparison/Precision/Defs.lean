module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms

/-! A test of the lock-precision premise in **Neel Krishnaswami**'s
*ssa-v2*, (G5). New example for the pinned release rule.
See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace ReleaseTest

/-- All lock-free parts, including the empty part and single handles. -/
def sem (_ : Fml) : Set (Part 𝔸 W Fml) :=
  {p | p.2.2.1 = FMap.empty}

/-- An exit must keep no handle. This post ignores the known names. -/
def post (_ : Finset 𝔸) : Set (X × Part 𝔸 W Fml) :=
  {y | y.2.2.1 = FMap.empty}

/-- One handle and a full lock cell. -/
def owns (W : Type u) [NomSepAlg 𝔸 W] (i ℓ : 𝔸) (φ : Fml) (held : Bool) : Part 𝔸 W Fml :=
  (emp, FMap.single i ⟨φ⟩, FMap.single ℓ (LCell.full held φ), FMap.empty)

/-- Release the lock and return. No machine action is used. -/
noncomputable def releaseRet (Fml : Type u) (S : ActSig.{u}) (ℓ : 𝔸) (x : X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) (fun _ => Tree.ret x)

end ReleaseTest
end SSA
