module

import Silmaril.SSA.KrishnaswamiPartialRo.Std.Corollaries.Thms
import Silmaril.SSA.KrishnaswamiPartialRo.RA.AdequacyRuns.Thms

/-! Silmaril clients of Neel Krishnaswami's partial read-only rule.
At the standard initial token, the interchangeable lockset is unspecified
in the ramification premise. The underlying program returns seven. -/

namespace SSA.V60339516.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SepAlg
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Disable only full uniformity, at both flags. -/
abbrev rules (_ : Bool) (c : SSA.Ref.CRuleD16) := c ≠ .fixUnif

def input (A : Type) [DecidableEq A] [Infinite A] : CAssn (thr A) [] :=
  ((Designated.Ref.obsA (thr A) [] ⊤ ∅).and (obsAny (thr A) [])).star Assn.emp

def output (A : Type) [DecidableEq A] [Infinite A] :=
  (((lty7 (𝔸 := A)).and (obsAny (thr A) [])).star Assn.emp).seq Fx.one

theorem initialToken :
    ((emp, Obs.obs ⊤ ∅) : LPart A (Heap A) (thr A).Fml) ∈ (input A).sat PUnit.unit := by
  refine ⟨_, emp, ⟨⟨rfl, rfl⟩, rfl, ?_⟩, rfl, join_emp _⟩
  intro h
  cases h

theorem exitTyped :
    Ref.CDerOn (specs A).lift (Vff77e904.SC.Std.eff A) (ax A) rules
      (.reg .part (output A) exit7 (input A) (Fx.both Fx.one Fx.one)) := by
  have h := Ref.CDerOn.ofPrevious (fun h => h.2 rfl) (Vff77e904.SC.Std.exit7_der (𝔸 := A))
  have h' := h.mono (R' := rules) (fun _ _ hc => hc.1.2.2)
  exact Ref.CDerOn.roInv (by decide) h' ((Vff77e904.SC.Std.eff A).pred_one (Γ := []) .ro)
    _ _ CAssn.LocksetFree.obsAny Fx.one

theorem exitSound :
    (scRuns (thr A)).ValidReg (output A) exit7 (input A) ∧
    V4b3f8f5b.SC.CEffRegR (output A) exit7 (input A) (Fx.both Fx.one Fx.one) :=
  SC.Std.CDerOn.reg_std (fun _ h => (h rfl).elim) exitTyped

/-- The same derivation is valid with the erased RA safety relation. -/
theorem exitSoundRA :
    (Vff77e904.Ref.CJudg.reg (𝓔 := Vff77e904.SC.Std.eff A) .part (output A)
      exit7 (input A) (Fx.both Fx.one Fx.one)).SemIn
        (V63e9a0d7.Ref.raRunsSafety (SSA.RAV.overT A) specs_valid) (fun _ => poolEqRuns A) :=
  RAV.sound_ra_std (fun _ h => (h rfl).elim) exitTyped

/-- Decision 74 still strengthens total inputs if the caller needs only a partial result. -/
theorem strengthenToPartial {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (forget : R false .forgetReg) (inv : R false .roInv)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {r : CTm (thr A) Γ ξ l .reg}
    {P : CAssn (thr A) Γ} {ε : (Vff77e904.SC.Std.eff A).E Γ}
    (h : Ref.CDerOn (specs A).lift (Vff77e904.SC.Std.eff A) (ax A) R (.reg .tot L r P ε))
    (ro : (Vff77e904.SC.Std.eff A).pred .ro ε)
    (F' F : CAssn (thr A) Γ) (free : F'.LocksetFree) (δ : (Vff77e904.SC.Std.eff A).E Γ) :
    Ref.CDerOn (specs A).lift (Vff77e904.SC.Std.eff A) (ax A) R
      (.reg .part (((L.and F').star F).seq ((Vff77e904.SC.Std.eff A).fx δ))
        r ((P.and F').star F) ((Vff77e904.SC.Std.eff A).seq ε δ)) :=
  .roInv inv (.forgetReg forget h) ro F' F free δ

/-- This is a restriction on the last rule, independent of the premise relation. -/
theorem noTotalStep {X : Ref.CJudg (thr A) (Vff77e904.SC.Std.eff A) → Prop}
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {r : CTm (thr A) Γ ξ l .reg}
    {P : CAssn (thr A) Γ} {ε : (Vff77e904.SC.Std.eff A).E Γ} :
    ¬ Ref.CStep (specs A).lift (Vff77e904.SC.Std.eff A) (ax A) X .roInv (.reg .tot L r P ε) := by
  intro h
  cases h

/-- The original constructor still accepts a total premise with no lockset restriction. -/
theorem previousTotalStep (F' F : CAssn (thr A) []) :
    Vff77e904.Ref.CStep (specs A).lift (Vff77e904.SC.Std.eff A) (ax A)
      (fun j => .reg .tot lty7 exit7 (Designated.Ref.obsA (thr A) [] ⊤ ∅) Fx.one = j)
      .roInv (.reg .tot (((lty7.and F').star F).seq Fx.one) exit7
        (((Designated.Ref.obsA (thr A) [] ⊤ ∅).and F').star F) (Fx.both Fx.one Fx.one)) :=
  .roInv .tot rfl ((Vff77e904.SC.Std.eff A).pred_one (Γ := []) .ro)
    F' F (fun h => Mode.noConfusion h) Fx.one

theorem allocReadFree (b : Bool) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model A).Mt (thr A).sem
      (regTy lty7 (Designated.Ref.obsA (thr A) [] ⊤ ∅)) ∅ (regFill (prog3 (𝔸 := A))) (regFill exit7) :=
  SC.Std.CEq.ctxEq_std (R := rules) (fun _ h => (h rfl).elim)
    ((SC.Std.prog3_eq b).mono fun _ _ hc => hc.2.2)

end
end SSA.V60339516.Client
