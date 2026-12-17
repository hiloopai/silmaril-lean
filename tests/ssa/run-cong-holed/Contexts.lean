module

import Silmaril.SSA.RunCong.Holed.Thms
import Silmaril.SSA.RunCong.Closed.Thms

/-! From the semantic region comparison in (T2) to closed contexts via (P4) and (P6).
Neel Krishnaswami, *ssa-v2*, refinement §4.15, rows 6 and 7. -/

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ} {X : Type} [Nominal A X]
  {Φ : Pool.Fill A I.sig T.Fml (regHoles I Γ l) → T.Tr X}
  {Q : Finset A → Set (X × Part A W T.Fml)} {D : Finset A} {h f w : W}

variable (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (ctx : Pool.HoledRuns I.Mt T.sem (regTy L P) Φ Q (fun _ => ∅) D (h, emp)) (j : Join h f w)

include hw hl he hi ctx j

/-- Ordinary closed observations need no exclusion of blocked base actions. -/
example (hv : (scRuns T).ValidReg L r' P) (le : RunEffects.RegLe r r' P) :
    Pool.OutLe (I.Mt.withSched.out (run (St.init (Φ (regFill r)).forget)) w)
      (I.Mt.withSched.out (run (St.init (Φ (regFill r')).forget)) w) := by
  have e := Model.mt_equivariant he
  have i := Model.mt_noInvent hi hw
  exact Pool.LeRet.out_closed_runs e i (le.holed_runs hw (Model.mt_persAct hl hw) e i hv ctx) j

/-- A typed region comparison in both directions, in every such closing context.
The extra premise I0 is on the underlying actions. No frame support bound is used. -/
example (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (hv : (scRuns T).ValidReg L r' P) (lr : RunEffects.RegLe r r' P) (rl : RunEffects.RegLe r' r P) :
    I.Mt.withSched.outPlus (run (St.init (Φ (regFill r)).forget)) w =
      I.Mt.withSched.outPlus (run (St.init (Φ (regFill r')).forget)) w ∧
    ¬ I.Mt.withSched.Faults (run (St.init (Φ (regFill r)).forget)) w ∧
    ¬ I.Mt.withSched.Faults (run (St.init (Φ (regFill r')).forget)) w := by
  have m := Model.mt_persAct hl hw
  have e := Model.mt_equivariant he
  have i := Model.mt_noInvent hi hw
  have v := SafeRel.ValidReg.sub_le (scRuns_sub_leRet hw) lr hv
  have eq : Pool.EquivRet I.Mt T.sem D (Φ (regFill r)) (Φ (regFill r')) (h, emp) :=
    ⟨lr.holed_runs hw m e i hv ctx, rl.holed_runs hw m e i v ctx⟩
  obtain ⟨out, left⟩ := Pool.EquivRet.outPlus_closed_runs e i (Model.mt_not_blocked h0) eq j
  exact ⟨out, left, eq.1.valid'.not_faults_closed e j⟩

end SSA.Designated.Ref
