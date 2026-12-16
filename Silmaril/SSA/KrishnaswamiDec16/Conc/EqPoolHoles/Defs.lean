module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong6.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHoles.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

/-- The signature with one hole, for a region in `Γ` with the label type `l`: the argument is an
environment and an obligation token, and the results are the exits of `l`. -/
def regHolesD16 (I : ModelD16 𝔸 S W) (Γ : Ctx S) (l : S.LTy) : ActSig.{0} where
  Kind := PUnit
  Arg := fun _ => I.env Γ × Obs
  Ret := fun _ => I.lab l

instance regHolesD16.instArg (k : (regHolesD16 I Γ l).Kind) : Nominal 𝔸 ((regHolesD16 I Γ l).Arg k) :=
  inferInstanceAs (Nominal 𝔸 (I.env Γ × Obs))

instance regHolesD16.instRet (k : (regHolesD16 I Γ l).Kind) : Nominal 𝔸 ((regHolesD16 I Γ l).Ret k) :=
  inferInstanceAs (Nominal 𝔸 (I.lab l))

/-- The type of the hole for a region of type `P` to `L`. -/
def regTyD16 (L : LTyRD16 T.parts Γ l) (P : CAssnD16 T Γ) :
    Pool.HoleTy 𝔸 W T.Fml (regHolesD16 I Γ l) where
  pre := fun _ γo => {p | ((p, γo.2) : LPart 𝔸 W T.Fml) ∈ P.sat γo.1}
  post := fun _ γo _ => postDD16 L γo.1 γo.2

/-- The filling by a region: its tree at the environment. -/
noncomputable def regFillD16 (r : CTmD16 T Γ l .reg) : Pool.Fill 𝔸 I.sig T.Fml (regHolesD16 I Γ l) :=
  fun _ γo => r.den γo.1

/-- The filling by a region has no name. -/
theorem regFill_supportsD16 (r : CTmD16 T Γ l .reg) :
    Pool.Fill.Supports (∅ : Finset 𝔸) (regFillD16 r) := fun _ π _ γo =>
  CTmD16.den_smul π r γo.1

variable {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}

/-- The names of the environment are names of the argument of the hole. -/
theorem supp_env_subsetD16 {γo : I.env Γ × Obs} {D : Finset 𝔸} (h : supp γo ⊆ D) :
    supp γo.1 ⊆ D := by
  have e : supp (𝔸 := 𝔸) γo = supp γo.1 ∪ supp γo.2 := supp_prod (𝔸 := 𝔸) γo.1 γo.2
  exact (e ▸ Finset.subset_union_left).trans h

/-- A valid region has the type of the hole. -/
theorem CValidRegD16.has (h : CValidRegD16 L r P) :
    Pool.Fill.HasRev I.Mt T.sem (regTyD16 L P) ∅ (regFillD16 r) :=
  ⟨regFill_supportsD16 r, fun _ γo D p _ hγ hp hm =>
    h γo.1 (p, γo.2) hm D (supp_env_subsetD16 hγ) hp⟩

end Ref

end SSA
