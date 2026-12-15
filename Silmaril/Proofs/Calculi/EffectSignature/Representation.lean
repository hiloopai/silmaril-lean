module

public import Silmaril.Calculi.EffectSignature.Defs

public section

namespace Silmaril.Calculi.EffectSignature.Proofs

open SSABridge Isotope.LambdaSSA
open Isotope (Value)

variable {B Φ : Type} [types : HasTy Φ (Ty B)]

private theorem context_code (Γ : List (Ty B)) :
    (context (S := signature types) (Γ.map sourceType)).toList = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    change typeCode (sourceType A) :: (context (S := signature types) (Γ.map sourceType)).toList =
      A :: Γ
    rw [typeCode_sourceType, ih]

theorem represents {Γ : List (Ty B)} {A : Ty B} {r : Region Φ}
    (h : r.HasType Γ [A]) :
    ∃ a : Code types Γ A, Region.Obs.{0,0,0} (toRegion a) (r.mapInstr (inject types)) := by
  apply region_representable
  rw [context_code, typeCode_sourceType]
  let _ : HasTy (Op (signature types)) (Ty B) := instHasTyOpTyBase (S := signature types)
  exact h.mapInstr (inject types)
    ⟨fun p => typeCode_sourceType (types.src p), fun p => typeCode_sourceType (types.trg p)⟩

theorem term {Γ : List (Ty B)} {A : Ty B} {x : Tm Φ} (h : x.HasType Γ A) :
    ∃ a : Code types Γ A, ∀ {α σ : Type}
      (instr : Φ → Value α → σ → Value α → σ → Prop) (env : Semantics.Env α) s v s',
      Eval types instr env a s v s' ↔ Semantics.Tm.Eval instr env x s v s' := by
  obtain ⟨a, ha⟩ := represents (r := .br 0 x) (A := A) (.br rfl h)
  refine ⟨a, ?_⟩
  intro α σ instr env s v s'
  let run := fun p => instr (forget types p)
  have hc := toRegion_eval_iff (instr := run) (env := env) (s := s) (s' := s') a
    (bound := fun i => env i.val) (fun _ => rfl) (label := 0) (out := v)
  rw [ha.eval, Semantics.Region.Eval.mapInstr_iff (instr := instr) (inject types)
    (fun _ _ _ _ _ => Iff.rfl)] at hc
  constructor
  · intro h
    cases hc.mpr ⟨rfl, h⟩ with | br e => exact e
  · exact fun h => (hc.mp (.br h)).2

end Silmaril.Calculi.EffectSignature.Proofs
