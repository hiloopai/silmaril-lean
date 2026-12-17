module

public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageEraseRun.Thms
public import Silmaril.SSA.KrishnaswamiLift.RA.Atomic.StageSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageEraseRun.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.RAV.Atomic

open _root_.SSA.Ref (CRuleD16)
open Designated Designated.SC
open Designated.Ref hiding CEffAlg CJudg
open _root_.SSA.RAV _root_.SSA.RAV.Atomic _root_.SSA.RAV.Atomic.Counting
open Designated.RAV.Atomic
open Vff77e904.Ref (CEffAlg)
open V60339516.Ref (CDerOn)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) 𝒩}

variable {app : Fam → Val 𝔸 → T.Fml}
  {happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}

/-- Erase a native stage program, retaining the machine with ghost actions. -/
theorem CDerOn.run_triple_er_atomic [Nonempty T.Fml] (hRo : ¬ Rl false .roInv)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty}
    {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (machW 𝔸 Fam)
      (St.init (r.erased.tree T ((interp 𝔸 Fam).cenv .nil (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  RPoolTripleV.erases machW_equivariant RunOrder.RAV.Atomic.machW_rstutters_interp (CTm.perases_erased r PUnit.unit)
    (CDerOn.run_triple_atomic hRo hR hR' h hPre)

/-- Partial triple for the executable tree on the stage machine without ghost actions. -/
theorem CDerOn.run_triple_er_mach [Nonempty T.Fml] (hRo : ¬ Rl false .roInv)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty}
    {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init (r.erased.den₀ T ((interp 𝔸 Fam).cenv .nil (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  (Designated.ETm.poolTripleV_den₀_iff r.erased _).1 (CDerOn.run_triple_er_atomic hRo hR hR' h hPre)

section Inst

variable {𝓔 : CEffAlg (iThr 𝔸)} {Ax : CAx (iThr 𝔸)}

/-- Erased partial triple at the counting-family instance. -/
theorem CDerOn.run_triple_er_inst (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty} {Q : CAssn (iThr 𝔸) [A]} {φ : Fx}
    {P : CAssn (iThr 𝔸) []} {r : CTm (iThr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre,
      ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (iThr 𝔸).Fml) ∈
        P.sat (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env [])) :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init (r.erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_er_mach hRo hR hR' h hPre

end Inst

end SSA.V2cf150ea.RAV.Atomic
