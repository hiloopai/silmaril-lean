module

public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Thms
public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.PoolAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/AdequacyRuns.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vccc6d3b1

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.V63e9a0d7.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : SSA.RAV.Over I.Mt Mem)

variable {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

omit [NomSepAlg 𝔸 Mem] in
theorem proof_scRuns_validRuns_exit (hr : (scRuns T).ValidReg (.arr A Q φ) r P) {h : W}
    (hh : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    Pool.ValidRuns I.Mt T.sem (fun _ => exitPost Q (Obs.obs ⊤ ∅)) (fun _ => ∅) (supp h)
      (r.den (PUnit.unit : I.env [])) ((h, emp) : Part 𝔸 W T.Fml) := by
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  exact (scRuns_validReg.1 hr PUnit.unit _ hh (supp h) hγ hp).conseq (fun _ _ hy => hy)
    fun _ => subset_rfl

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → SSA.Ref.CRuleD16 → Prop}
  {ε : 𝓔.E []}

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open SSA.Vccc6d3b1.Ref SSA.RAV SSA.Designated.RAV SSA.Designated.SC.Std

end RAV

end SSA.Vccc6d3b1
