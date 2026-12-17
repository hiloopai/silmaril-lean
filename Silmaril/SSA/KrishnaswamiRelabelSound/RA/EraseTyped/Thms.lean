module

public import Silmaril.SSA.KrishnaswamiRelabelSound.Conc.EraseAct.Thms
public import Silmaril.SSA.KrishnaswamiRelabelSound.RA.Ghost.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.EraseTyped.Thms
import Silmaril.SSA.KrishnaswamiInterpErasure.Compatibility.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
   Revision b386361f1474bef0a1fa8e1767dde391a16f02b7. See docs/ssa/ssa-v2/krishnaswami-relabel-sound.md. -/

@[expose] public section

namespace SSA.RelabelSound

open Nom SepAlg
open scoped Pointwise ProdAlg
open SSA.Designated SSA.Designated.Ref
open SSA.Ref (actSigOf TyDen CRuleD16)

namespace ETm

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

export SSA.Designated.ETm (prelab_den₀)

variable {Mem : Type} [NomSepAlg 𝔸 Mem] {M' : Machine 𝔸 (I.sig.withView 𝔸) Mem}
  {MR : Machine 𝔸 ((actSigOf S I.base).withView 𝔸) Mem}
  {Γ : Ctx S} {l : S.LTy} (e : Designated.ETm 𝒩 Γ l .reg) (γ : I.env Γ)
  (hM : M'.restrict I.inclG.withView = MR)
  {𝒱 : RAV.Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : I.lab l} {V : RA.View 𝔸}
  {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (I.lab l × RA.View 𝔸 × Mem)}

include hM

/-- An erased region gives the same ordinary RA outputs on both machines. -/
theorem outR_den₀ (𝒱 : RAV.Views 𝔸) (m : Mem) :
    RAV.outR M' (St.init (e.tree T γ), 𝒱) m = RAV.outR MR (St.init (e.den₀ T γ), 𝒱) m :=
  (prelab_den₀ e γ).outR_eq ghostIncl_inj hM 𝒱 m

/-- Faults correspond at the same initial views and memory. -/
theorem faults_den₀_iff :
    RAV.RPoolFaults M' (St.init (e.tree T γ), 𝒱) m ↔
      RAV.RPoolFaults MR (St.init (e.den₀ T γ), 𝒱) m :=
  (prelab_den₀ e γ).faults_iff ghostIncl_inj hM

/-- Exits correspond with the same fresh names, result, main view and memory. -/
theorem exitsV_den₀_iff :
    RAV.RPoolExitsV M' (St.init (e.tree T γ), 𝒱) m B x V m' ↔
      RAV.RPoolExitsV MR (St.init (e.den₀ T γ), 𝒱) m B x V m' :=
  (prelab_den₀ e γ).exitsV_iff ghostIncl_inj hM

/-- The framed partial triple transfers in either direction. -/
theorem poolTripleV_den₀_iff :
    RAV.RPoolTripleV M' (St.init (e.tree T γ)) PR QR ↔
      RAV.RPoolTripleV MR (St.init (e.den₀ T γ)) PR QR :=
  (prelab_den₀ e γ).poolTripleV_iff ghostIncl_inj hM

/-- The framed total triple transfers in either direction, including absence of
divergence and deadlock. -/
theorem poolTripleTotalV_den₀_iff :
    RAV.RPoolTripleTotalV M' (St.init (e.tree T γ)) PR QR ↔
      RAV.RPoolTripleTotalV MR (St.init (e.den₀ T γ)) PR QR :=
  (prelab_den₀ e γ).poolTripleTotalV_iff ghostIncl_inj hM

end ETm

namespace RAV

open SSA.RAV
open SSA.Designated.SC.Std (model specs thr)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {𝓔 : CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- Restricting the extended standard machine to the base actions recovers `RAV.mach`. -/
theorem overT_restrict_ghostIncl :
    (overT 𝔸).MR.restrict
      (RelabelSound.ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)).withView = mach 𝔸 :=
  (over 𝔸).restrict_machT (El := TyDen (Std.base 𝔸))

-- The earlier standard triples are phrased using model-based erasure.
private theorem erased_tree {A : Std.sigD16.Ty} (r : CTm (thr 𝔸) [] .nil (.arr A) .reg) :
    r.er.den (thr 𝔸) ((model 𝔸).cenv .nil PUnit.unit) =
      r.erased.tree (thr 𝔸) ((model 𝔸).cenv .nil PUnit.unit) := by
  rw [CTm.erased_eq_er (I := model 𝔸), Designated.ETm.tree_eq_den (I := model 𝔸)]

/-- From a current owned part in the lifted precondition and any compatible frame,
the annotated program and its erasure give the same ordinary outputs. Neither faults. -/
theorem outR_er_mach_std (h𝓔 : 𝓔.ActValid) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m =
      outR (mach 𝔸)
        (St.init (r.erased.den₀ (thr 𝔸)
          ((model 𝔸).cenv .nil PUnit.unit)), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (mach 𝔸)
        (St.init (r.erased.den₀ (thr 𝔸)
          ((model 𝔸).cenv .nil PUnit.unit)), Views.init V) m :=
  have h := erased_tree r ▸ RunOrder.RAV.outR_er_std h𝓔 hR hR' h hPre hp hcur hj
  ⟨h.1.trans (RelabelSound.ETm.outR_den₀ (T := thr 𝔸) r.erased _ overT_restrict_ghostIncl _ m), h.2.1,
    fun hF => h.2.2 ((RelabelSound.ETm.faults_den₀_iff (T := thr 𝔸) r.erased _ overT_restrict_ghostIncl).2 hF)⟩

/-- RA-T1′ in partial mode on the standard machine without ghost steps. Every exit has
a fresh representative preserving the frame, increasing the view weakly and satisfying
the lifted postcondition. -/
theorem run_triple_er_mach_std (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    RPoolTripleV (mach 𝔸)
      (St.init (r.erased.den₀ (thr 𝔸)
        ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))))
      ((over 𝔸).upPre Pre) (plusR ((over 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (RelabelSound.ETm.poolTripleV_den₀_iff (T := thr 𝔸) r.erased _ overT_restrict_ghostIncl).1
    (erased_tree r ▸ RunOrder.RAV.run_triple_er_std h𝓔 hR hR' h hPre)

/-- RA-T1′ in total mode on the same machine. The derivation returns the initial
observation assertion alongside `Q`. Divergence and deadlock are excluded. -/
theorem run_tripleTotal_er_mach_std (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    RPoolTripleTotalV (mach 𝔸)
      (St.init (r.erased.den₀ (thr 𝔸)
        ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))))
      ((over 𝔸).upPre Pre) (plusR ((over 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  (RelabelSound.ETm.poolTripleTotalV_den₀_iff (T := thr 𝔸) r.erased _ overT_restrict_ghostIncl).1
    (erased_tree r ▸ RunOrder.RAV.run_tripleTotal_er_std h𝓔 hR hR' h hPre)

end RAV

end SSA.RelabelSound
