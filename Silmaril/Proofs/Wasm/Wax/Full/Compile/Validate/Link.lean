module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclBot
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubLaws

public section

/-! # Module verdicts and body judgements -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem checkTypes_wf {gs : List BRecType} (h : checkTypes gs = .ok ()) :
    (TypeEnv.ofGroups gs).Wf := by
  obtain ⟨_, -, h⟩ := bind_ok h
  by_cases hw : (TypeEnv.ofGroups gs).checkWf = true
  · exact (_root_.Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.checkWf_iff).mp hw
  · simp [hw] at h

theorem checkCovered_parts {m : Module} {cd : Bool} (h : checkCovered m cd = .ok ()) :
    checkTypes m.types = .ok () ∧ checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () := by
  obtain ⟨u, h₁, h⟩ := bind_ok h
  obtain ⟨v, -, h⟩ := bind_ok h
  exact ⟨by cases u; exact h₁, h⟩

theorem checkCodes_mem {m : Module} {C : Ctx} :
    ∀ {cs : List (Code × Nat)}, checkCodes m C cs = .ok () → ∀ p ∈ cs, checkCode m C p.1 p.2 = .ok ()
  | [], _, _, hp => by cases hp
  | (c, k) :: rest, h, p, hp => by
    obtain ⟨u, h₁, h⟩ := bind_ok h
    rcases List.mem_cons.mp hp with rfl | hp
    · cases u; exact h₁
    · exact checkCodes_mem h p hp

theorem checkCode_body {m : Module} {C : Ctx} {c : Code} {k : Nat}
    (h : checkCode m C c k = .ok ()) : ∃ ps rs, C.funcType? m.functions[k]! = some (ps, rs) ∧
      checkBody { C with locals := (ps ++ c.locals).toArray, returns := rs } ps.length c.body
        = .ok () := by
  simp only [checkCode] at h
  split at h
  · rename_i ps rs hf
    refine ⟨ps, rs, hf, ?_⟩
    split at h
    · split at h
      · assumption
      · cases h
      · cases h
    · cases h
  · cases h

theorem checkModule_covered {m : Module} {cd : Bool} (h : checkModule m cd = .ok) :
    checkCovered m cd = .ok () := (checkModule_ok_iff.mp h).2

theorem checkModule_wf {m : Module} {cd : Bool} (h : checkModule m cd = .ok) :
    (TypeEnv.ofGroups m.types).Wf :=
  checkTypes_wf (checkCovered_parts (checkModule_covered h)).1

theorem checkModule_bodies {m : Module} {cd : Bool} (h : checkModule m cd = .ok) :
    ∀ p ∈ m.code.zipIdx, fragF3L p.1.body = true → ∃ ps rs,
      (moduleCtx m cd).funcType? m.functions[p.2]! = some (ps, rs) ∧
      BodyB { moduleCtx m cd with locals := (ps ++ p.1.locals).toArray, returns := rs }
        ps.length p.1.body := by
  intro p hp hf
  obtain ⟨ps, rs, hfn, hb⟩ :=
    checkCode_body (checkCodes_mem (checkCovered_parts (checkModule_covered h)).2 p hp)
  exact ⟨ps, rs, hfn, checkBody_sound hf hb⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
