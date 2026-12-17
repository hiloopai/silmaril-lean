module

import Silmaril.SSA.KrishnaswamiRAErasedRuns.Thms

/-! Neel Krishnaswami, *ssa-v2*, `notes/concurrent/total-runs.md` §5.2,
revision `d92c7ea60350d4e818fe68f39d23bc43f1a14b41`.
Check the three proposed conclusions against Silmaril's closed adequacy. -/

namespace SSA.RAErasedRuns.EndTargets

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Mem W : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W]

/-- The pool theorem even works without the support bound on the witness. -/
theorem pool_target {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {Fml X : Type} [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W} (R : RAV.Over M Mem)
    {sem : Fml → Set (Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {P : Set W} {Q : Set (X × Part 𝔸 W Fml)}
    (h : ∀ w ∈ P, ∃ D, supp w ⊆ D ∧ Pool.ValidRuns M sem (fun _ => Q) (fun _ => ∅) D c (w, emp)) :
    R.PoolTripleV (St.init c.forget) (R.upPre P) (RAV.plusR (R.upQ (fun _ => Q) ∅)) :=
  Refinement.ClosedOver.poolTripleV fun w hw => (h w hw).imp fun _ hD => hD.2

open Designated Designated.Ref Designated.SC

/-- Start with SC validity alone, using the author's section. -/
theorem region_target {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model 𝔸 B W}
    (R : RAV.Over I.Mt Mem) {T : ThrModel I.toInterpretation N}
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {r : CTm T [] .nil (.arr A) .reg}
    {P : CAssn T []} {Pre : Set W} (h : (scRuns T).ValidReg (.arr A Q φ) r P)
    (input : ∀ w ∈ Pre, ((w, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    R.PoolTripleV (St.init (r.den PUnit.unit).forget) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  run_triple R ((SSA.Ref.raRuns_validReg_sc R).2 h) input

open Designated.SC.Std

variable {K : Bool → SSA.Ref.CRuleD16 → Prop} {A : SSA.Std.sigD16.Ty}
  {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {r : CTm (thr 𝔸) [] .nil (.arr A) .reg}
  {P : CAssn (thr 𝔸) []} {ε : (eff 𝔸).E []} {Pre : Set (Heap 𝔸)}

/-- Use both enabled-rule hypotheses exactly where the author theorem asks for them. -/
theorem standard_target (hU : ∀ b, K b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, K b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    (d : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) K (.reg .part (.arr A Q φ) r P ε))
    (input : ∀ w ∈ Pre, ((w, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    (RAV.overT 𝔸).PoolTripleV (St.init (r.den PUnit.unit).forget) ((RAV.overT 𝔸).upPre Pre)
      (RAV.plusR ((RAV.overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  triple_of_semInOrder (RAV.overT 𝔸) specs_valid (SSA.RAV.sound_ra_order_runs_std_det hU hRoT d) input

/-- For derivations, Silmaril's existing theorem needs neither guard and
allows any release–acquire machine over the standard SC model. -/
theorem standard_any (R : RAV.Over (model 𝔸).Mt Mem)
    (d : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) K (.reg .part (.arr A Q φ) r P ε))
    (input : ∀ w ∈ Pre, ((w, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    R.PoolTripleV (St.init (r.den PUnit.unit).forget) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  triple_of_semInOrder R specs_valid (standard R d) input

end SSA.RAErasedRuns.EndTargets
