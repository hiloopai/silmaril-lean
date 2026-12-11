module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalSource

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal

variable (rs : List Row) (b : BitVec 32) (n : String)

public theorem validate (hv : ∀ r ∈ rs, r.2.Valid) :
    validate? (core rs b n) = some ⟨[], [.global ⟨.const, .num (.int .i32)⟩]⟩ := by
  have hm : (rs.map Prod.snd).all memCheck = true := by
    simpa [List.all_eq_true, memCheck, memTypeCheck] using hv
  simp [validate?, checkModule?, core, defaultCheckers, hm, allPairs]
  with_unfolding_all rfl

public theorem validates_iff : (validate? (core rs b n)).isSome ↔ ∀ r ∈ rs, r.2.Valid := by
  constructor
  · intro h
    by_contra bad
    have hm : (rs.map Prod.snd).all memCheck = false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      apply bad
      simpa [List.all_eq_true, memCheck, memTypeCheck] using ok
    simp [validate?, checkModule?, core, defaultCheckers, hm] at h
  · intro hv; rw [validate rs b n hv]; rfl

public theorem loweredExports :
    Convert.loweredExports (core rs b n) 0 0 = (core rs b n).exports := by
  have empty (is : List Nat) : is.flatMap (fun _ => ([] : List Wasm.Export)) = [] := by
    induction is <;> simp_all
  simp [Convert.loweredExports, core, List.flatMap_map, empty]
  with_unfolding_all rfl

public theorem decompile (hv : ∀ r ∈ rs, r.2.Valid) :
    Convert.decompile (core rs b n) = .ok (ast rs b n) := by
  have ho : ∃ v, Input.ofModule (core rs b n) = .ok v := by
    unfold Input.ofModule
    split
    · exact ⟨_, rfl⟩
    · rename_i h; rw [validate rs b n hv] at h; cases h
  obtain ⟨v, hi⟩ := ho
  have hf : Stack.foldModule? (core rs b n) = some [] := by with_unfolding_all rfl
  unfold Convert.decompile
  simp only [hi, hf, show (core rs b n).importedFunctions = [] from rfl,
    show (core rs b n).imports = [] from rfl, List.length_nil, List.filter_nil,
    loweredExports, beq_self_eq_true, ↓reduceIte]
  simp [core, ast, Convert.memField, Convert.exportAttrs, bind, Except.bind, pure, Except.pure]
  with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalSource
