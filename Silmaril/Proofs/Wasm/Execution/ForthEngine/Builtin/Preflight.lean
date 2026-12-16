module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Composition
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invariant.Thms

/-! Separate logical failures from the possible physical allocation outcomes. -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs

open Core Numerics
variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {ma a : Nat} {mi : MemInst} {im : Image} {b : Bounds} {ws : Words.Table}
  {ready : Bool} {r : Result} {d : Words.Descriptor}

def models (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (ma : Nat) (mi : MemInst) (im : Image) (b : Bounds) (ws : Words.Table)
    (ready : Bool) (code : Expr) : Prop :=
  Matches P host (Conforms P host s f ma mi im b ws ready) s f code
    (Effect P host s f ma mi im b ws ready)

private theorem stopped {x : Status}
    (ok : check P ma mi im b ws ready (.stop x))
    (only : ∀ y, check P ma mi im b ws ready y → y = .stop x) :
    models P host s f ma mi im b ws ready (Step.answer x) := by
  apply (answer x).congr
  intro t g r
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact .stop ok
  · intro h
    cases h with
    | stop h => cases only _ h; exact ⟨rfl, rfl, rfl⟩
    | call h => cases only _ h

theorem missing (skip : lookup ws ready (selector im) = none) :
    models P host s f ma mi im b ws ready (Step.answer .unavailable) := by
  apply stopped <;> simp only [check, skip]
  · exact .missing
  · intro y h; cases h; rfl

variable (word : lookup ws ready (selector im) = some d)
include word

theorem short (h : (im (.hdr .sp)).toNat < d.sig.inputs) :
    models P host s f ma mi im b ws ready (Step.answer .underflow) := by
  apply stopped <;> simp only [check, word]
  · exact .short h
  · intro y hy; cases hy <;> first | rfl | omega

theorem full (h : d.sig.inputs ≤ (im (.hdr .sp)).toNat)
    (h' : b.data.toNat < (im (.hdr .sp)).toNat - d.sig.inputs + d.sig.outputs) :
    models P host s f ma mi im b ws ready (Step.answer .dataLimit) := by
  apply stopped <;> simp only [check, word]
  · exact .full h h'
  · intro y hy; cases hy <;> first | rfl | omega

def after (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (ma : Nat) (im : Image) (a : Nat) (sig : Words.Signature) :
    Option MemInst → Store H → Frame → Result → Prop
  | none => status s f .allocation
  | some next => Invoke.Effect P host (s.setMem ma next) f ma next im a sig

theorem accepted (hx : f.module.funcs[(selector im).toNat]? = some a)
    (inp : d.sig.inputs ≤ (im (.hdr .sp)).toNat)
    (cap : (im (.hdr .sp)).toNat - d.sig.inputs + d.sig.outputs ≤ b.data.toNat) :
    Effect P host s f ma mi im b ws ready t g r ↔
      ∃ out, Step.Reserve P ma mi (need (im (.hdr .sp)).toNat d.sig) out ∧
        after P host s f ma im a d.sig out t g r := by
  constructor
  · intro h
    cases h with
    | stop chk =>
      rw [check, word] at chk
      cases chk with
      | short => omega
      | full => omega
      | refused _ _ hg => exact ⟨none, hg, rfl, rfl, rfl⟩
    | call chk addr run =>
      obtain ⟨hw, _, _, hg⟩ := check_call chk
      cases Option.some.inj (hx.symm.trans addr)
      cases Option.some.inj (word.symm.trans hw)
      exact ⟨some _, hg, run⟩
  · rintro ⟨out, hg, run⟩
    cases out with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact .stop (by rw [check, word]; exact .refused inp cap hg)
    | some next =>
      exact .call (by rw [check, word]; exact .granted inp cap hg) hx run

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs
