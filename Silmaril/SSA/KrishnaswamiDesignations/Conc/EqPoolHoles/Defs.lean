module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHoles.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- The signature with one hole, for a region in `Γ` with the label type `l`: the argument is an
environment and an obligation token, and the results are the exits of `l`. -/
def _root_.SSA.Designated.SC.regHoles (I : Model 𝔸 𝒟 W) (Γ : Ctx S) (l : S.LTy) : ActSig.{0} where
  Kind := PUnit
  Arg := fun _ => I.env Γ × Obs
  Ret := fun _ => I.lab l

instance _root_.SSA.Designated.SC.regHoles.instArg (k : (regHoles I Γ l).Kind) : Nominal 𝔸
    ((regHoles I Γ l).Arg k) :=
  inferInstanceAs (Nominal 𝔸 (I.env Γ × Obs))

instance _root_.SSA.Designated.SC.regHoles.instRet (k : (regHoles I Γ l).Kind) : Nominal 𝔸
    ((regHoles I Γ l).Ret k) :=
  inferInstanceAs (Nominal 𝔸 (I.lab l))

/-- The type of the hole for a region of type `P` to `L`. -/
def regTy (L : LTyR T.parts Γ l) (P : CAssn T Γ) :
    Pool.HoleTy 𝔸 W T.Fml (regHoles I Γ l) where
  pre := fun _ γo => {p | ((p, γo.2) : LPart 𝔸 W T.Fml) ∈ P.sat γo.1}
  post := fun _ γo _ => postD L γo.1 γo.2

/-- The filling by a region: its tree at the environment. -/
noncomputable def regFill (r : CTm T Γ ξ l .reg) : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ l) :=
  fun _ γo => r.den γo.1

/-- The filling by a region has no name. -/
theorem regFill_supports (r : CTm T Γ ξ l .reg) :
    Pool.Fill.Supports (∅ : Finset 𝔸) (regFill r) := fun _ π _ γo =>
  CTm.den_smul π r γo.1

variable {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- The names of the environment are names of the argument of the hole. -/
theorem supp_env_subset {γo : I.env Γ × Obs} {D : Finset 𝔸} (h : supp γo ⊆ D) :
    supp γo.1 ⊆ D := by
  have e : supp (𝔸 := 𝔸) γo = supp γo.1 ∪ supp γo.2 := supp_prod (𝔸 := 𝔸) γo.1 γo.2
  exact (e ▸ Finset.subset_union_left).trans h

/-- A valid region has the type of the hole. -/
theorem _root_.SSA.Designated.SC.CValidReg.has (h : CValidReg L r P) :
    Pool.Fill.HasRev I.Mt T.sem (regTy L P) ∅ (regFill r) :=
  ⟨regFill_supports r, fun _ γo D p _ hγ hp hm =>
    h γo.1 (p, γo.2) hm D (supp_env_subset hγ) hp⟩

end Ref

end SSA.Designated
