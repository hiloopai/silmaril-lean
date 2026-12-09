module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Defs

public section

/-! # Extension instruction typing: checker proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem checkHandler_iff {C : Ctx} {ts : List BValType} {h : OnClause Spelling.binary} :
    checkHandler C ts h = true ↔ HandlerOk C ts h := by
  constructor
  · intro hc
    cases h with
    | onLabel tag l =>
      simp only [checkHandler] at hc
      split at hc
      · rename_i g lts htag hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hlen, hp⟩, hrest⟩ := hc
        split at hrest
        · rename_i r hlast
          split at hrest
          · rename_i k hk
            exact .onLabel htag hl hlen hp hlast hk hrest
          · simp at hrest
        · simp at hrest
      · simp at hc
    | onSwitch tag =>
      simp only [checkHandler] at hc
      split at hc
      · rename_i g htag
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        exact .onSwitch htag hc.1 hc.2
      · simp at hc
  · intro hh
    cases hh with
    | onLabel htag hl hlen hp hlast hk hm =>
      simp [checkHandler, htag, hl, hlen, hp, hlast, hk, hm]
    | onSwitch htag hnil heq => simp [checkHandler, htag, hnil, heq]

theorem all_checkHandler_iff {C : Ctx} {ts : List BValType}
    {hs : List (OnClause Spelling.binary)} :
    hs.all (checkHandler C ts) = true ↔ ∀ h ∈ hs, HandlerOk C ts h := by
  simp [List.all_eq_true, checkHandler_iff]

theorem instrType?_eq_some_iff {C : Ctx} {i : BInstr} {s : Sig} :
    instrType? C i = some s ↔ HasType C i s := by
  constructor
  · intro h
    cases i <;> simp only [instrType?, reduceCtorEq] at h
    case add128 => cases h; exact .add128
    case sub128 => cases h; exact .sub128
    case mulWide => cases h; exact .mulWide _
    case atomicFence => cases h; exact .atomicFence
    case atomic mem op m =>
      split at h
      · rename_i l hl
        split at h
        · rename_i hc; cases h; exact .atomic hl hc.1 hc.2
        · simp at h
      · simp at h
    case contNew x =>
      split at h
      · rename_i y f hx; cases h; exact .contNew hx
      · simp at h
    case contBind x y =>
      split at h
      · rename_i x' f y' g hx hy
        split at h
        · rename_i hc; cases h; exact .contBind hx hy hc.1 hc.2
        · simp at h
      · simp at h
    case suspend t => exact .suspend h
    case resume x hs =>
      split at h
      · rename_i y f hx
        split at h
        · rename_i hc; cases h; exact .resume hx (all_checkHandler_iff.mp hc)
        · simp at h
      · simp at h
    case resumeThrow x t hs =>
      split at h
      · rename_i y f g hx ht
        split at h
        · rename_i hc; cases h; exact .resumeThrow hx ht (all_checkHandler_iff.mp hc)
        · simp at h
      · simp at h
    case resumeThrowRef x hs =>
      split at h
      · rename_i y f hx
        split at h
        · rename_i hc; cases h; exact .resumeThrowRef hx (all_checkHandler_iff.mp hc)
        · simp at h
      · simp at h
    case switch x t =>
      split at h
      · rename_i y f g hx ht
        split at h
        · rename_i r hlast
          split at h
          · rename_i k hk
            split at h
            · rename_i hc; cases h; exact .switch hx hlast hk ht hc.1 hc.2.1 hc.2.2
            · simp at h
          · simp at h
        · simp at h
      · simp at h
  · intro h
    cases h with
    | add128 | sub128 | mulWide | atomicFence => rfl
    | atomic hmem hop hm => simp [instrType?, hmem, hop, hm]
    | contNew hx => simp [instrType?, hx]
    | contBind hx hy hlen hm => simp [instrType?, hx, hy, hlen, hm]
    | suspend ht => exact ht
    | resume hx hh => simp [instrType?, hx, all_checkHandler_iff.mpr hh]
    | resumeThrow hx ht hh => simp [instrType?, hx, ht, all_checkHandler_iff.mpr hh]
    | resumeThrowRef hx hh => simp [instrType?, hx, all_checkHandler_iff.mpr hh]
    | switch hx hlast hk ht hnil h₁ h₂ => simp [instrType?, hx, ht, hlast, hk, hnil, h₁, h₂]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
