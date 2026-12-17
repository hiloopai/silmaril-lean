module

public import Silmaril.SSA.KrishnaswamiRelabelSound.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageEraseRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageEraseRun.lean
   Revision b386361f1474bef0a1fa8e1767dde391a16f02b7. See docs/ssa/ssa-v2/krishnaswami-relabel-sound.md. -/

@[expose] public section

namespace SSA.RelabelSound.RAV.Atomic

open Nom SepAlg
open scoped Pointwise ProdAlg
open SSA.RAV SSA.RAV.Atomic
open SSA.Designated SSA.Designated.Ref SSA.Designated.RAV.Atomic
open SSA.Ref (CRuleD16)
open SSA.RelabelSound.ETm (outR_den₀ faults_den₀_iff poolTripleV_den₀_iff)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) 𝒩}

/-- An atomic region with no fault from these views and memory gives the same outputs
as its erasure on the physical machine. The erasure cannot fault either. -/
theorem CTm.outR_er_mach {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} (r : CTm T Γ ξ l .reg)
    (γ : (interp 𝔸 Fam).env Γ) (𝒱 : Views 𝔸) {m : Mem 𝔸}
    (hnf : ¬ RPoolFaults (machW 𝔸 Fam) (St.init (Tree.forget (r.den γ)), 𝒱) m) :
    outR (machW 𝔸 Fam) (St.init (Tree.forget (r.den γ)), 𝒱) m =
        outR (SSA.RAV.Atomic.mach 𝔸) (St.init (r.erased.den₀ T ((interp 𝔸 Fam).cenv ξ γ)), 𝒱) m ∧
      ¬ RPoolFaults (SSA.RAV.Atomic.mach 𝔸) (St.init (r.erased.den₀ T ((interp 𝔸 Fam).cenv ξ γ)), 𝒱) m :=
  have h := RunOrder.RAV.Atomic.CTm.outR_er_atomic r γ 𝒱 hnf
  ⟨h.1.trans (outR_den₀ (I := interp 𝔸 Fam) (T := T) r.erased _ machW_restrict_ghostIncl 𝒱 m),
    fun hF => h.2 ((faults_den₀_iff (I := interp 𝔸 Fam) (T := T) r.erased _ machW_restrict_ghostIncl).2 hF)⟩

variable {app : Fam → Val 𝔸 → T.Fml}
  {happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}

/-- For either typing mode, the erasure has a partial triple on the physical atomic
machine. The stage excludes `roInv` and both effect equations at flag `false`. -/
theorem CDerOn.run_triple_er_mach [Nonempty T.Fml] (hRo : ¬ Rl false .roInv)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty}
    {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : RunOrder.Ref.CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init (r.erased.den₀ T ((interp 𝔸 Fam).cenv .nil (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  (poolTripleV_den₀_iff (I := interp 𝔸 Fam) (T := T) r.erased _ machW_restrict_ghostIncl).1
    (RunOrder.RAV.Atomic.CDerOn.run_triple_er_atomic hRo hR hR' h hPre)

end SSA.RelabelSound.RAV.Atomic
