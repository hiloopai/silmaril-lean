module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolHolesAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHoles.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality of regions by programs with holes (notes/concurrent/model.md 5.12, (P6))

The programs with holes of `Thread/PoolHoles.lean`, for one region of the calculus.

* `regHoles I Γ l`: the signature with one hole.  Its argument is an environment `γ` of `Γ` and an
  obligation token `o`; its results are the exits of `l`.
* `regTy L P`: the type of the hole, for a region of type `P` to `L`: at `(γ, o)` the precondition has
  the parts `p` with `(p, o)` in `⟦P⟧_γ`, and the postcondition is the postcondition of `L` at `γ` for a
  part with the token `o`.
* `regFill r`: the filling by the region `r`: `⟦r⟧_γ` at `(γ, o)`.
* `CValidReg.has`: a valid region has the type.  `PoolEqAt.equiv`: two valid regions whose pools show
  the same are `≃` at the type.
* `PoolEqAt.ctxEq`: **(P6) for regions.**  Two valid regions whose pools show the same at each part of
  `⟦P⟧_γ`, for every `γ`, are equal by programs with holes: `r ≅ r' : P`.  `CEqReg.ctxEq`: so an equation that
  holds of the equality of pools is an equality by programs with holes.

The obligation token is an argument of the hole because the postcondition of a region depends on
the token of the part (`Conc/Valid.lean`, `postD`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- The signature with one hole, for a region in `Γ` with the label type `l`: the argument is an
environment and an obligation token, and the results are the exits of `l`. -/
def regHoles (I : Model 𝔸 S W) (Γ : Ctx S) (l : S.LTy) : ActSig.{0} where
  Kind := PUnit
  Arg := fun _ => I.env Γ × Obs
  Ret := fun _ => I.lab l

instance regHoles.instArg (k : (regHoles I Γ l).Kind) : Nominal 𝔸 ((regHoles I Γ l).Arg k) :=
  inferInstanceAs (Nominal 𝔸 (I.env Γ × Obs))

instance regHoles.instRet (k : (regHoles I Γ l).Kind) : Nominal 𝔸 ((regHoles I Γ l).Ret k) :=
  inferInstanceAs (Nominal 𝔸 (I.lab l))

/-- The type of the hole for a region of type `P` to `L`. -/
def regTy (L : LTyR T.parts Γ l) (P : CAssn T Γ) :
    Pool.HoleTy 𝔸 W T.Fml (regHoles I Γ l) where
  pre := fun _ γo => {p | ((p, γo.2) : LPart 𝔸 W T.Fml) ∈ P.sat γo.1}
  post := fun _ γo _ => postD L γo.1 γo.2

/-- The filling by a region: its tree at the environment. -/
noncomputable def regFill (r : CTm T Γ l .reg) : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ l) :=
  fun _ γo => r.den γo.1

/-- The filling by a region has no name. -/
theorem regFill_supports (r : CTm T Γ l .reg) :
    Pool.Fill.Supports (∅ : Finset 𝔸) (regFill r) := fun _ π _ γo =>
  CTm.den_smul π r γo.1

variable {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}

/-- The names of the environment are names of the argument of the hole. -/
theorem supp_env_subset {γo : I.env Γ × Obs} {D : Finset 𝔸} (h : supp γo ⊆ D) :
    supp γo.1 ⊆ D := by
  have e : supp (𝔸 := 𝔸) γo = supp γo.1 ∪ supp γo.2 := supp_prod (𝔸 := 𝔸) γo.1 γo.2
  exact (e ▸ Finset.subset_union_left).trans h

/-- A valid region has the type of the hole. -/
theorem CValidReg.has (h : CValidReg L r P) :
    Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ (regFill r) :=
  ⟨regFill_supports r, fun _ γo D p _ hγ hp hm =>
    h γo.1 (p, γo.2) hm D (supp_env_subset hγ) hp⟩

end Ref

end SSA
