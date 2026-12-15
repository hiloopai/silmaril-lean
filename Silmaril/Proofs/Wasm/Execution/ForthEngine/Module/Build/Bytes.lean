module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

/-! Successful generation validates precisely the syntax read back from the bytes. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs

variable {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat}
  {m : Wasm.Module} {bs : ByteArray}

theorem engine_interface (b : Bounds) (ws : Words.Table) (reg : Bool) (pages : Option Nat) :
    (engine b ws reg pages).start = none ∧
    (engine b ws reg pages).memories = [memory pages] ∧
    (∀ im ∈ (engine b ws reg pages).imports, ∃ ty, im.type = .func ty) ∧
    (∀ e ∈ (engine b ws reg pages).exports, ∃ i, e.index = .func i) := by
  refine ⟨rfl, by cases reg <;> rfl, ?_, ?_⟩
  · intro im h
    obtain ⟨⟨d, i⟩, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, rfl⟩
  · intro e h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      exact ⟨_, rfl⟩
    · cases reg
      · cases h
      · simp only [extra, ↓reduceIte, List.mem_singleton] at h
        subst e
        exact ⟨_, rfl⟩

theorem checkConfig_iff :
    checkConfig b ws reg pages = .ok () ↔ b.valid ∧
      (1 ≤ pages.getD 65536 ∧ pages.getD 65536 ≤ 65536) ∧
      ws.length + (if reg then 11 else 10) ≤ 2^32 ∧ Words.check ws = .ok () := by
  unfold checkConfig Bounds.valid
  split <;> rename_i hb
  · simp only [hb, false_and, reduceCtorEq]
  · rw [not_not] at hb
    split <;> rename_i hp
    · simp only [hp, false_and, and_false, reduceCtorEq]
    · rw [not_not] at hp
      by_cases hn : ws.length + (if reg then 11 else 10) ≤ 2^32
      · rw [ite_eq_right (Nat.not_lt.mpr hn)]
        cases Words.check ws <;> simp only [Except.mapError, reduceCtorEq, hb, hp, hn, true_and]
      · rw [ite_eq_left (Nat.lt_of_not_ge hn)]
        simp only [hn, false_and, and_false, reduceCtorEq]

theorem build_iff :
    build b ws reg pages = .ok m ↔ checkConfig b ws reg pages = .ok () ∧
      m = engine b ws reg pages ∧ (Validation.validate? m).isSome := by
  constructor
  · intro h
    obtain ⟨u, hc, hv⟩ := Binaryen.Exe.bind_ok h
    dsimp only at hv
    split at hv
    · rename_i ok
      have eq := Except.ok.inj hv
      subst m
      exact ⟨hc, rfl, ok⟩
    · cases hv
  · rintro ⟨hc, rfl, hv⟩
    unfold build
    rw [hc]
    simp only [hv, ↓reduceIte]
    rfl

theorem emit_parts (h : emit b ws reg pages = .ok bs) :
    build b ws reg pages = .ok (engine b ws reg pages) ∧
      Binaryen.Exe.encodeModule? (engine b ws reg pages) = .ok bs.data.toList := by
  obtain ⟨m, hm, hh⟩ := Binaryen.Exe.bind_ok h
  obtain ⟨bytes, hb, hbs⟩ := Binaryen.Exe.bind_ok hh
  have eq := (build_iff.mp hm).2.1
  subst m
  have eqbs := Except.ok.inj hbs
  subst bs
  exact ⟨hm, by simpa using hb⟩

theorem locals (b : Bounds) (ws : Words.Table) (reg : Bool) (pages : Option Nat) :
    Binary.Core.WithinLocalsLimit (engine b ws reg pages) := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
    cases e <;> first | exact Nat.zero_le _ | exact (show 1 ≤ 50000 by decide)
  · cases reg
    · cases h
    · simp only [extra, ↓reduceIte, List.mem_singleton] at h
      subst f
      exact Nat.zero_le _

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
