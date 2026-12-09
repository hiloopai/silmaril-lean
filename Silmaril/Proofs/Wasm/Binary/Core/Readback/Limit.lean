module

public import Silmaril.Wasm.Binary.Core.Decode.Leb
public import Silmaril.Proofs.Wasm.Binary.Core.Readback.Module

public section

/-! # Decoded modules respect the locals limit

The decoder checks every code entry against `maxLocals`, so every function of a module it
returns has at most `maxLocals` locals. -/

namespace Silmaril.Proofs.Wasm.Binary.Core.Readback

open Silmaril.Wasm Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core Silmaril.Wasm.Binary.Core.Decode

/-- Every code entry read so far is within the limit. -/
def CodeOK (s : Sections) : Prop := ∀ x ∈ s.code, x.1.length ≤ maxLocals

theorem decodeError_bind_ok {α β : Type} {msg : String} {f : α → DecodeM β} {c c' : Cursor}
    {b : β} (h : (decodeError msg >>= f).run c = .ok (b, c')) : False := by
  obtain ⟨_, _, he, _⟩ := run_bind_ok h
  exact decodeError_ok he

theorem readCode_limit {c c' : Cursor} {code : List Wasm.ValType × Wasm.Expr}
    (h : readCode.run c = .ok (code, c')) : code.1.length ≤ maxLocals := by
  unfold readCode at h
  obtain ⟨size, c₁, -, h⟩ := run_bind_ok h
  obtain ⟨r₀, c₂, -, h⟩ := run_bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨gs, c₃, -, h⟩ := run_bind_ok h
    split at h
    · rename_i hle
      obtain ⟨body, c₄, -, h⟩ := run_bind_ok h
      obtain ⟨r, c₅, -, h⟩ := run_bind_ok h
      split at h
      · obtain ⟨rfl, -⟩ := run_pure_ok h
        simpa [foldl_add_length] using hle
      · exact (decodeError_bind_ok h).elim
    · exact (decodeError_bind_ok h).elim
  · exact (decodeError_bind_ok h).elim

theorem readVec_go_all {α : Type} {f : DecodeM α} {P : α → Prop}
    (hf : ∀ {c a c'}, f.run c = .ok (a, c') → P a) (n : Nat) :
    ∀ {c xs c'}, (readVec.go f n).run c = .ok (xs, c') → ∀ x ∈ xs, P x := by
  induction n with
  | zero =>
    intro c xs c' h
    obtain ⟨rfl, -⟩ := run_pure_ok h
    simp
  | succ n ih =>
    intro c xs c' h
    rw [readVec.go] at h
    obtain ⟨a, c₁, ha, h⟩ := run_bind_ok h
    obtain ⟨as, c₂, has, h⟩ := run_bind_ok h
    obtain ⟨rfl, -⟩ := run_pure_ok h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf ha
    · exact ih has x hx

theorem readVec_all {α : Type} {f : DecodeM α} {P : α → Prop}
    (hf : ∀ {c a c'}, f.run c = .ok (a, c') → P a) {c c' : Cursor} {xs : List α}
    (h : (readVec f).run c = .ok (xs, c')) : ∀ x ∈ xs, P x := by
  unfold readVec at h
  obtain ⟨n, c₁, -, h⟩ := run_bind_ok h
  exact readVec_go_all hf n h

theorem readSectionBody_codeOK {id : Nat} {s s' : Sections} {c c' : Cursor}
    (h : (readSectionBody id s).run c = .ok (s', c')) (hs : CodeOK s) : CodeOK s' := by
  unfold readSectionBody at h
  split at h
  case h_10 =>
    obtain ⟨xs, c₁, hxs, h⟩ := run_bind_ok h
    obtain ⟨rfl, -⟩ := run_pure_ok h
    exact readVec_all readCode_limit hxs
  all_goals first
    | exact (decodeError_ok h).elim
    | (obtain ⟨xs, c₁, hxs, h⟩ := run_bind_ok h
       obtain ⟨rfl, -⟩ := run_pure_ok h
       exact hs)

theorem readModule_go_codeOK (fuel : Nat) :
    ∀ {last : Nat} {s s' : Sections} {c c' : Cursor},
      (readModule.go fuel last s).run c = .ok (s', c') → CodeOK s → CodeOK s' := by
  induction fuel with
  | zero =>
    intro last s s' c c' h hs
    obtain ⟨rfl, -⟩ := run_pure_ok h
    exact hs
  | succ fuel ih =>
    intro last s s' c c' h hs
    rw [readModule.go] at h
    obtain ⟨r, c₁, -, h⟩ := run_bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨rfl, -⟩ := run_pure_ok h
      exact hs
    obtain ⟨id, c₂, -, h⟩ := run_bind_ok h
    obtain ⟨size, c₃, -, h⟩ := run_bind_ok h
    obtain ⟨r₀, c₄, -, h⟩ := run_bind_ok h
    split at h
    · split at h
      · obtain ⟨_, c₅, -, h⟩ := run_bind_ok h
        exact ih h hs
      · split at h
        · obtain ⟨s₁, c₅, h₁, h⟩ := run_bind_ok h
          obtain ⟨r', c₆, -, h⟩ := run_bind_ok h
          split at h
          · exact ih h (readSectionBody_codeOK h₁ hs)
          · exact (decodeError_bind_ok h).elim
        · exact (decodeError_bind_ok h).elim
    · exact (decodeError_bind_ok h).elim

theorem mem_zipFuncs {xs : List TypeIdx} {codes : List (List Wasm.ValType × Wasm.Expr)}
    {f : Wasm.Func} (h : f ∈ zipFuncs xs codes) : ∃ x ∈ codes, f.locals = x.1 := by
  induction xs generalizing codes with
  | nil => simp [zipFuncs] at h
  | cons y ys ih =>
    cases codes with
    | nil => simp [zipFuncs] at h
    | cons x xs' =>
      simp only [zipFuncs, List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨x, List.mem_cons_self .., rfl⟩
      · obtain ⟨x', hx', e⟩ := ih h
        exact ⟨x', List.mem_cons_of_mem _ hx', e⟩

theorem readModule_limit {c c' : Cursor} {m : Wasm.Module} (h : readModule.run c = .ok (m, c')) :
    ∀ f ∈ m.funcs, f.locals.length ≤ maxLocals := by
  unfold readModule at h
  obtain ⟨_, c₁, -, h⟩ := run_bind_ok h
  obtain ⟨c₂, c₃, -, h⟩ := run_bind_ok h
  obtain ⟨s, c₄, hs, h⟩ := run_bind_ok h
  have hok := readModule_go_codeOK _ hs (fun x hx => by simp at hx)
  obtain ⟨r, c₅, -, h⟩ := run_bind_ok h
  dsimp only at h
  split at h <;> try exact (decodeError_bind_ok h).elim
  split at h <;> try exact (decodeError_bind_ok h).elim
  split at h <;> try exact (decodeError_bind_ok h).elim
  split at h <;> try exact (decodeError_bind_ok h).elim
  obtain ⟨rfl, -⟩ := run_pure_ok h
  intro f hf
  obtain ⟨x, hx, e⟩ := mem_zipFuncs hf
  rw [e]
  exact hok x hx

theorem decode?_limit {b : ByteArray} {m : Wasm.Module} (h : decode? b = some m) :
    ∀ f ∈ m.funcs, f.locals.length ≤ maxLocals := by
  unfold decode? decodeModule at h
  split at h
  · rename_i m' hm
    cases h
    rw [StateT.run'_eq] at hm
    cases hr : readModule.run ⟨b, 0⟩ with
    | error e => rw [hr] at hm; cases hm
    | ok p => rw [hr] at hm; cases hm; exact readModule_limit hr
  · cases h

end Silmaril.Proofs.Wasm.Binary.Core.Readback
