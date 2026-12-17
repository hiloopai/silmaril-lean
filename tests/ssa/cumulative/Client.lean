module

import Silmaril.SSA.Krishnaswami2cf150ea.Thms

/-!
Silmaril clients of Neel Krishnaswami's SSA-v2 proofs.
One import suffices for the original syntax, the two presentations of
each model, both derivation tables and the hereditary scheduler theorem.
-/

namespace SSA.JointClient

open Nom SepAlg
open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped Pointwise ProdAlg

#check SSA.Tm.up_pure
#check SSA.Machine.SafeDRev.validRuns
#check SSA.Pool.ValidRuns.rounds
#check SSA.V2cf150ea.SC.Pool.ValidRuns.rounds
#check SSA.V2cf150ea.Ref.sat_poolS_iff
#check SSA.Vff77e904.Ref.CDerOn.roInv
#check SSA.V60339516.Ref.CDerOn.roInv
#check SSA.V60339516.Ref.CDerOn.eqEffectReg

#check SSA.V2cf150ea.Ref.CCtxDer.caseL
#check SSA.V2cf150ea.Ref.CDerOn.ctxEqAt_inner
#check SSA.V2cf150ea.SC.Std.CDerOn.effLabR_std
#check SSA.V2cf150ea.RAV.Atomic.CDerOn.run_triple_inst

#check SSA.Designated.Ref.ThrModel.flat_groupNames
#check SSA.Designated.Ref.NamedThrModel.groupNames_flat
#check SSA.RAV.Over.flat_groupErasure
#check SSA.RAV.OverErasure.groupErasure_flat

/-- The syntax descriptor has moved, while the tactic still rewrites numerals. -/
example {Γ Δ : Ctx SSA.Std.sigD16} (ρ : Ren Γ Δ) (n : Nat) :
    (SSA.Std.numTD16 n).ren ρ = SSA.Std.numTD16 n := by
  lg_simp

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Start with a label derivation in the table allowing total invariant framing.
Exclude that rule at the typing flag and unrestricted uniformity at either flag. -/
example {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (off : ¬ R false .roInv) (hu : ∀ b, ¬ R b .fixUnif)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (thr 𝔸).parts Γ k}
    (h : Vff77e904.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.lab .tot L t M)) :
    (SSA.Ref.scTotCl (thr 𝔸)).ValidLab L t M :=
  SSA.SC.Std.CDerOn.totCl_std_lab (fun b hb => (hu b hb).elim)
    (V60339516.Ref.CDerOn.ofPrevious off h)

/-- The stoup of the equation can differ from the total postcondition.
The same conclusion follows by passing through hereditary validity. -/
example {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {b : Bool} {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (heq : V60339516.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : V60339516.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) := by
  have hv := SSA.SC.Std.CDerOn.totCl_std hU ht
  have h := V60339516.SC.Std.CEq.sound_std hU (j := .reg L r r' P) heq
  exact SSA.SC.Std.scTotCl_run_tripleTotal_std
    (SSA.SC.CEqRegRuns.totCl SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 h hv)
    hPre

end SSA.JointClient
