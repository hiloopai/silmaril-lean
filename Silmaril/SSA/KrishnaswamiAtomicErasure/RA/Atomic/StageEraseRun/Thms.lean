module

public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.EraseAct.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Atomic.StageSound.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.EraseTyped.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageEraseRun.lean
   Revision 689b6d0ecb6b53ec173fd19382d91d3a749f3f63. See docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RunOrder.RAV.Atomic

open _root_.SSA.RAV _root_.SSA.RAV.Atomic _root_.SSA.RAV.Atomic.Counting
open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.RAV.Atomic
open _root_.SSA.RunOrder.Ref
open _root_.SSA.Ref (CRuleD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) 𝒩}

/-- The ghost kinds of the stage are the ghost kinds of its interpretation.  The two are
definitions by cases on the sum of the kinds. -/
theorem isGhostW_eq : IsGhostW 𝔸 Fam = (interp 𝔸 Fam).IsGhost := by
  funext k
  cases k <;> rfl

/-- The ghost steps of the pool of the stage are ghost steps, at the ghost kinds of the
interpretation. -/
theorem machW_rstutters_interp : RStutters (machW 𝔸 Fam) (interp 𝔸 Fam).IsGhost :=
  isGhostW_eq (𝔸 := 𝔸) (Fam := Fam) ▸ machW_rstutters

/-! ## The tree of an erased region, on the machine with no ghost step -/

section Den₀

variable {Γ : Ctx sig} {l : sig.LTy} (e : Designated.ETm 𝒩 Γ l .reg) (γ : (interp 𝔸 Fam).env Γ)
  {𝒱 : Views 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {x : (interp 𝔸 Fam).lab l} {V : RA.View 𝔸}
  {PR : Set (RA.View 𝔸 × Mem 𝔸)} {QR : Set ((interp 𝔸 Fam).lab l × RA.View 𝔸 × Mem 𝔸)}

/-- **The pool of an erased region has on the machine of the stage with the ghost step the
`out_RA` that the pool of its tree over the actions alone has on the machine of the stage.** -/
theorem _root_.SSA.Designated.ETm.outR_den₀ (𝒱 : Views 𝔸) (m : Mem 𝔸) :
    outR (machW 𝔸 Fam) (St.init (e.tree T γ), 𝒱) m =
      outR (SSA.RAV.Atomic.mach 𝔸) (St.init (e.den₀ T γ), 𝒱) m :=
  (Designated.ETm.prelab_den₀ e γ).outR_eq ghostIncl_inj machW_restrict_ghostIncl 𝒱 m

theorem _root_.SSA.Designated.ETm.faults_den₀_iff :
    RPoolFaults (machW 𝔸 Fam) (St.init (e.tree T γ), 𝒱) m ↔
      RPoolFaults (SSA.RAV.Atomic.mach 𝔸) (St.init (e.den₀ T γ), 𝒱) m :=
  (Designated.ETm.prelab_den₀ e γ).faults_iff ghostIncl_inj machW_restrict_ghostIncl

theorem _root_.SSA.Designated.ETm.exitsV_den₀_iff :
    RPoolExitsV (machW 𝔸 Fam) (St.init (e.tree T γ), 𝒱) m B x V m' ↔
      RPoolExitsV (SSA.RAV.Atomic.mach 𝔸) (St.init (e.den₀ T γ), 𝒱) m B x V m' :=
  (Designated.ETm.prelab_den₀ e γ).exitsV_iff ghostIncl_inj machW_restrict_ghostIncl

/-- The two pools have the same triple. -/
theorem _root_.SSA.Designated.ETm.poolTripleV_den₀_iff :
    RPoolTripleV (machW 𝔸 Fam) (St.init (e.tree T γ)) PR QR ↔
      RPoolTripleV (SSA.RAV.Atomic.mach 𝔸) (St.init (e.den₀ T γ)) PR QR :=
  (Designated.ETm.prelab_den₀ e γ).poolTripleV_iff ghostIncl_inj machW_restrict_ghostIncl

end Den₀

/-! ## A region and its erasure -/

/-- **Erasure on the machine of the stage with the ghost step.**  If no run of the RA pool on a
region faults from the views `𝒱` and the memory `m`, the pool has the same `out_RA` on the region
and on its erasure, and no run on the erasure faults. -/
theorem CTm.outR_er_atomic {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} (r : CTm T Γ ξ l .reg)
    (γ : (interp 𝔸 Fam).env Γ) (𝒱 : Views 𝔸) {m : Mem 𝔸}
    (hnf : ¬ RPoolFaults (machW 𝔸 Fam) (St.init (Tree.forget (r.den γ)), 𝒱) m) :
    outR (machW 𝔸 Fam) (St.init (Tree.forget (r.den γ)), 𝒱) m =
        outR (machW 𝔸 Fam) (St.init (r.erased.tree T ((interp 𝔸 Fam).cenv ξ γ)), 𝒱) m ∧
      ¬ RPoolFaults (machW 𝔸 Fam) (St.init (r.erased.tree T ((interp 𝔸 Fam).cenv ξ γ)), 𝒱) m :=
  outR_eq_of_perases machW_equivariant machW_rstutters_interp (CTm.perases_erased r γ) 𝒱 hnf

/-- **Erasure, onto the machine of the stage with no ghost step.**  If no run of the RA pool on a
region faults on the machine with the ghost step, the `out_RA` of the region there is the
`out_RA` of its erasure on the machine of the stage, and no run of the erasure faults. -/
theorem CTm.outR_er_mach {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} (r : CTm T Γ ξ l .reg)
    (γ : (interp 𝔸 Fam).env Γ) (𝒱 : Views 𝔸) {m : Mem 𝔸}
    (hnf : ¬ RPoolFaults (machW 𝔸 Fam) (St.init (Tree.forget (r.den γ)), 𝒱) m) :
    outR (machW 𝔸 Fam) (St.init (Tree.forget (r.den γ)), 𝒱) m =
        outR (SSA.RAV.Atomic.mach 𝔸) (St.init (r.erased.den₀ T ((interp 𝔸 Fam).cenv ξ γ)), 𝒱) m ∧
      ¬ RPoolFaults (SSA.RAV.Atomic.mach 𝔸) (St.init (r.erased.den₀ T ((interp 𝔸 Fam).cenv ξ γ)), 𝒱) m :=
  have h := CTm.outR_er_atomic r γ 𝒱 hnf
  ⟨h.1.trans (Designated.ETm.outR_den₀ r.erased _ 𝒱 m), fun hF => h.2 ((Designated.ETm.faults_den₀_iff r.erased _).2 hF)⟩

variable {app : Fam → Val 𝔸 → T.Fml}
  {happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}

/-- **The erasure of a typed closed program of the stage has the triple of the program**, on the
machine of the stage with the ghost step.  The hypotheses are those of
`CDerOn.run_triple_atomic`. -/
theorem CDerOn.run_triple_er_atomic [Nonempty T.Fml] (hRo : ¬ Rl false .roInv)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty}
    {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : RunOrder.Ref.CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (machW 𝔸 Fam)
      (St.init (r.erased.tree T ((interp 𝔸 Fam).cenv .nil (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  RPoolTripleV.erases machW_equivariant machW_rstutters_interp (CTm.perases_erased r PUnit.unit)
    (CDerOn.run_triple_atomic hRo hR hR' h hPre)

/-- **The closed statement for the erasure, on the machine of the stage with no ghost step.**
The erasure of a closed program typed over the specifications of the stage, by a derivation
without `ro-inv` and `eq-effect`, has the triple of the program on `Atomic.mach 𝔸`: from a memory
`p · g` at a view `V` that is current for `p`, with the erasure of `p` a heap of `Pre`, no run of
the RA pool faults, so there is no race and no `cas` on a location that is not atomic; and each
exit is an outcome `νB₁. (x₁, V₁, p' · g)` with `V ≤ V₁` and `(x₁, V₁, p')` in `plusW` of the
postcondition.  The tree is that of the erasure over the actions of the stage alone
(`Designated.ETm.den₀`). -/
theorem CDerOn.run_triple_er_mach [Nonempty T.Fml] (hRo : ¬ Rl false .roInv)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty}
    {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : RunOrder.Ref.CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init (r.erased.den₀ T ((interp 𝔸 Fam).cenv .nil (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  (Designated.ETm.poolTripleV_den₀_iff r.erased _).1 (CDerOn.run_triple_er_atomic hRo hR hR' h hPre)

section Inst

variable {𝓔 : CEffAlg (iThr 𝔸)} {Ax : CAx (iThr 𝔸)}

/-- The closed statement for the erasure on the machine of the stage with no ghost step, at the
instance. -/
theorem CDerOn.run_triple_er_inst (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty} {Q : CAssn (iThr 𝔸) [A]} {φ : Fx}
    {P : CAssn (iThr 𝔸) []} {r : CTm (iThr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : RunOrder.Ref.CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε))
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

end RunOrder.RAV.Atomic

end SSA
