module

public import Silmaril.SSA.KrishnaswamiRoTot.RA.SafetyRunsTotCl.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.LevelEnds.Thms

/-!
# Closed guarded RA triples

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/AdequacyRuns.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Designated.SC.Std (thr specs specs_valid poolEqRuns ax model not_blocked)
open Vff77e904.SC.Std (eff)
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open V5f8fd950.Ref (scTotCl)
open scoped Pointwise ProdAlg

namespace Ref

export Vccc6d3b1.Ref (scRuns_validRuns_exit scRuns_run_triple_ra raRuns_run_triple_ra scRuns_exits_frame_ra)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

variable {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRule → Prop}
  {ε : 𝓔.E []}

/-- Closed partial triple. Total premises within laws and determinism use the guarded reading. -/
theorem CDerOn.run_triple_ra (E : Bool → EqSemRuns T)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → DetSoundOrderIn (E b) (scTotCl T)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  raRuns_run_triple_ra R
    (CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN h).1 hPre

/-- Closed total triple from the guarded reading, with the full observation returned. -/
theorem CDerOn.run_tripleTotal_ra (E : Bool → EqSemRuns T)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → DetSoundOrderIn (E b) (scTotCl T)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  raTotCl_run_tripleTotal_ra R hnb
    (CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN h).1 hPre

end Ref

namespace RAV

export V933cfb5a.RAV (validRuns_poolTripleTotalV)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Framed native partial triple via guarded soundness. -/
theorem run_triple_std {Rl : Bool → CRule → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Ref.raRuns_run_triple_ra (T := thr 𝔸) (overT 𝔸) (sound_ra_std hU h).1 hPre

/-- If neither equation flag enables full uniformity, the uniformity premise is discharged. -/
theorem run_triple_std_noUnif {Rl : Bool → CRule → Prop}
    (hU : ∀ b, ¬ Rl b .fixUnif)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  run_triple_std (fun b h => absurd h (hU b)) h hPre

/-- Framed native total triple for a closed total typing. Both read-only rules may be enabled. -/
theorem run_tripleTotal_std {Rl : Bool → CRule → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  Ref.raTotCl_run_tripleTotal_ra (T := thr 𝔸) (overT 𝔸) not_blocked (sound_ra_std hU h).1 hPre

end RAV

end SSA.V029ee33c
