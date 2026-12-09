module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms
import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedLifetime

open Silmaril.Cerberus.Bmc
open Silmaril.Cerberus Core Core.Dynamics
open Silmaril.Cerberus.Bmc.GlobalScalarInit Silmaril.Cerberus.Bmc.InitializedLifetime

private theorem fields_iff (env : Env) (ptr : Sym) (f : InitializedPointers.ObjectFields)
    (program : Program) (fuel : Nat) :
    killFields env ptr = some f ↔
      evalUpdate ∅ (fuel + 1) program (InitializedPointerEnv.symbolOperand ptr) env =
        .ok (.object (.pointer (.allocated f.provenance f.address.index))) := by
  rw [InitializedPointerEnv.eval_symbol_iff]
  unfold killFields
  cases h : InitializedPointerEnv.snapshot env ptr.key with
  | none => simp
  | some v => cases v <;> simp

private theorem pair_iff (loadId : Preexec.ActionId) (obs : PairFacts)
    (head kill : InitializedPointers.ObjectFields) :
    pair loadId obs head kill = true ↔
      (obs.loadGuard = true ∧ obs.killGuard = true ∧ loadId ≠ obs.id ∧ obs.beforeKill = false →
        head.provenance ≠ kill.provenance) := by
  rcases obs with ⟨id, lg, kg, hb⟩
  by_cases he : loadId = id <;> cases lg <;> cases kg <;> cases hb <;>
    simp [pair, singletonIntersects, he]

theorem checkPair_iff_eval {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}
    (p : BodyRead.Prepared file conversion fn o ambient) (obs : PairFacts)
    (killEnv : Env) (killOperand : Sym) (program : Program) (fuel : Nat) (b : Bool) :
    checkPair p obs killEnv killOperand = some b ↔
      ∃ (binds : Bindings) (k : InitializedPointers.ObjectFields),
        matchPattern p.load.pattern (BodyRead.value p.global) = some binds ∧
        evalUpdate ∅ (fuel + 1) program (.mk p.load.pointerAnn () (.sym p.load.pointer))
          (extendEnv binds (BodyRead.entryEnv p.global ambient)) = .ok (BodyRead.value p.global) ∧
        evalUpdate ∅ (fuel + 1) program (InitializedPointerEnv.symbolOperand killOperand) killEnv =
          .ok (.object (.pointer (.allocated k.provenance k.address.index))) ∧
        (b = true ↔
          (obs.loadGuard = true ∧ obs.killGuard = true ∧ p.id ≠ obs.id ∧ obs.beforeKill = false →
            (BodyRead.fields p.global).provenance ≠ k.provenance)) := by
  obtain ⟨bs, _, matchHead, evalHead⟩ := (BodyRead.actual_load p program fuel).2.2.2.2.1
  constructor
  · unfold checkPair
    cases h : killFields killEnv killOperand with
    | none => simp
    | some k =>
      intro he
      have hb := Option.some.inj he
      exact ⟨bs, k, matchHead, evalHead, (fields_iff _ _ _ _ _).mp h,
        hb ▸ pair_iff p.id obs (BodyRead.fields p.global) k⟩
  · rintro ⟨_, k, _, _, evalKill, hb⟩
    have hk := (fields_iff _ _ _ _ _).mpr evalKill
    rw [checkPair, hk, Option.map_some, Option.some.injEq]
    exact Bool.eq_iff_iff.mpr ((pair_iff p.id obs (BodyRead.fields p.global) k).trans hb.symm)

end Silmaril.Proofs.Cerberus.Bmc.InitializedLifetime
