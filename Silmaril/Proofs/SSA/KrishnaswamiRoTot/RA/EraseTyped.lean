module

public import Silmaril.SSA.KrishnaswamiRoTot.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.EraseTyped.Thms

/-!
# Ghost erasure for typed RA programs

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/EraseTyped.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Designated.SC.Std (model specs specs_valid thr)
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]

variable (R : RAV.Over I.Mt Mem) (hG : RAV.RStutters R.MR I.toInterpretation.IsGhost)

include hG

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRule → Prop}
    {ε : 𝓔.E []}

theorem CDerOn.proof_outR_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) :
    RAV.outR R.MR (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m =
        RAV.outR R.MR
          (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m :=
  Vff77e904.SC.CValidReg.outR_er_ra R hG (CDerOn.valid_std (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hA1 hR hR' h).1 hPre hp
    hcur hj

end Closed

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Std

variable {𝓔 : Ref.CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)} {Rl : Bool → CRule → Prop}

theorem proof_outR_er_std (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m =
      outR (overT 𝔸).MR
        (St.init (r.erased.tree (thr 𝔸)
          ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (r.erased.tree (thr 𝔸)
          ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))), Views.init V) m :=
  Ref.CDerOn.proof_outR_er_ra (overT 𝔸) Vff77e904.RAV.overT_rstutters specs_valid h𝓔 hA1 hR hR' h hPre hp hcur hj

theorem proof_outR_er_mach_std (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg)
    (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m =
      outR (mach 𝔸)
        (St.init (r.erased.den₀ (thr 𝔸)
          ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (mach 𝔸)
        (St.init (r.erased.den₀ (thr 𝔸)
          ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))), Views.init V) m :=
  have h := proof_outR_er_std h𝓔 hA1 hR hR' h hPre hp hcur hj
  ⟨h.1.trans (RelabelSound.ETm.outR_den₀ (T := thr 𝔸) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl _ m), h.2.1,
    fun hF => h.2.2 ((RelabelSound.ETm.faults_den₀_iff (T := thr 𝔸) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl).2 hF)⟩

end Std

end RAV

end SSA.V029ee33c
