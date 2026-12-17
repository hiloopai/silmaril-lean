module

public import Silmaril.SSA.KrishnaswamiStartedRA.AdequacyRuns.Thms
public import Silmaril.SSA.KrishnaswamiUnifFalse.Std.SoundUnifFalse.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md),
*SSA-v2*, `lean/SSA/RA/SoundUnifFalse.lean` at
`75aa59107120adcbee0f0e0c519e08f731ad7f66`, with Claude Opus 5.5.
The [guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ra-unif-false.md)
explains the two flags and the closed-program premises.
-/

public section

namespace SSA.V75aa5910.RAV

open Designated.Ref Designated.SC Nom SepAlg
open Designated.SC.Std (thr specs ax specs_valid model poolEqRuns not_blocked)
open Vff77e904.SC.Std (eff)
open SSA.RAV (Mem Over overT plusR)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Read standard SC soundness in the erased RA interpretation with hereditary
total validity. Unrestricted pool uniformity is needed only if enabled at true. -/
theorem sound_ra_std_unifTrue {Rl : Bool → V029ee33c.Ref.CRule → Prop}
    (hU : Rl true .fixUnif → (poolEqRuns 𝔸).Unif) (hA1 : ∀ b, ¬ Rl b .acquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    {j : Vff77e904.Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : V029ee33c.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl j) :
    j.SemIn (V933cfb5a.Ref.raRunsTotClSafety (overT 𝔸) specs_valid) fun _ => poolEqRuns 𝔸 :=
  (V933cfb5a.Ref.CJudg.semIn_raRunsTotCl (overT 𝔸) specs_valid).2
    (Vc89fc0e2.SC.Std.CDerOn.sound_std_unifTrue hU hA1 hEE h)

/-- A closed partial typing gives fault freedom and the framed exit post on the RA scheduler. -/
theorem run_triple_std_unifTrue {Rl : Bool → V029ee33c.Ref.CRule → Prop}
    (hU : Rl true .fixUnif → (poolEqRuns 𝔸).Unif) (hA1 : ∀ b, ¬ Rl b .acquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : V029ee33c.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    letI R : Over (model 𝔸).Mt (Mem 𝔸) := overT 𝔸
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      (R.upPre Pre) (plusR (R.toErasure.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vccc6d3b1.Ref.raRuns_run_triple_ra (T := thr 𝔸) (overT 𝔸)
    (sound_ra_std_unifTrue hU hA1 hEE h).1 hPre

/-- A closed total typing returning the full obligation also excludes divergence
and deadlock on the RA scheduler. -/
theorem run_tripleTotal_std_unifTrue {Rl : Bool → V029ee33c.Ref.CRule → Prop}
    (hU : Rl true .fixUnif → (poolEqRuns 𝔸).Unif) (hA1 : ∀ b, ¬ Rl b .acquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : V029ee33c.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    letI R : Over (model 𝔸).Mt (Mem 𝔸) := overT 𝔸
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      (R.upPre Pre) (plusR (R.toErasure.upQ (fun _ => exitPostT Q) ∅)) :=
  V933cfb5a.Ref.raTotCl_run_tripleTotal_ra (T := thr 𝔸) (overT 𝔸) not_blocked
    (sound_ra_std_unifTrue hU hA1 hEE h).1 hPre

end SSA.V75aa5910.RAV
