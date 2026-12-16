module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Defs
import Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Thms
import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Wasm.SingleThreaded.Soundness

/-! Validation, exact allocation and resolution of the two memory words. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Proofs

open Core Numerics Validation SingleThreaded

variable {H : Type} {n : Nat} {P : Profile} {host : HostSemantics H}

theorem memory_min (hn : Device.valid n) : (memory n).limits.min.val = pages n := by
  have hp := Memory.pages_le hn
  change pages n % 2 ^ 64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem module_ok (hn : Device.valid n) : ModuleOk (module n) moduleType := by
  have hle : (memory n).limits.min.val ≤ 65536 := (memory_min hn).le.trans (Memory.pages_le hn)
  have hm : (memory n).Valid := ⟨hle, Nat.le_refl _, hle⟩
  have hms : (module n).memories.all defaultCheckers.mem = true := by
    change [memory n].all memCheck = true
    simp [memCheck, memTypeCheck, hm]
  apply validate?_sound
  unfold validate? checkModule?
  rw [hms]
  rfl

private theorem alloc (n : Nat) (s : Store H) :
    allocModule? s (module n) [] [] [] [] =
      some (initStore n s, modInst s.funcs.length s.mems.length) := by
  let fn : Word → FuncInst H := fun w => w.instance_ n s.funcs.length s.mems.length
  have h : allocModule? s (module n) [] [] [] [] = some
      ({s with funcs := (s.funcs ++ [fn .fetch]) ++ [fn .store], mems := s.mems ++ [fresh n]},
        modInst s.funcs.length s.mems.length) := rfl
  rw [List.append_assoc] at h
  exact h

theorem instantiate (P : Profile) (host : HostSemantics H) (hn : Device.valid n) (s : Store H) :
    Instantiate P host s (module n) []
      ⟨initStore n s, {module := modInst s.funcs.length s.mems.length}, []⟩ := by
  refine ⟨⟨_, _, module_ok hn, .nil⟩, ?_, ?_⟩
  · simp [module]
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, .nil, .nil, .nil, alloc n s, rfl⟩

theorem instantiate_iff {s : Store H} {c : Config H} (hn : Device.valid n) :
    Instantiate P host s (module n) [] c ↔
      c = ⟨initStore n s, {module := modInst s.funcs.length s.mems.length}, []⟩ := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hg, ht, he, ha, rfl⟩ := h.run
    cases hg
    cases ht
    cases he
    rw [alloc n s] at ha
    cases Option.some.inj ha
    rfl
  · rintro rfl
    exact instantiate P host hn s

theorem ready_iff {s : Store H} {r : Entry.Ready H} (hn : Device.valid n) :
    Entry.ReadyAfter P host ⟨s, module n, []⟩ r ↔
      r = ⟨initStore n s, modInst s.funcs.length s.mems.length⟩ := by
  constructor
  · rintro ⟨c, d, hi, hs, rfl⟩
    cases (instantiate_iff hn).mp hi
    rcases Relation.ReflTransGen.cases_head hs.1 with rfl | ⟨_, step, _⟩
    · rfl
    · exact (Step.not_vals (vs := []) step).elim
  · rintro rfl
    exact ⟨_, _, instantiate P host hn s, ⟨.refl, rfl⟩, rfl⟩

theorem store_ok (hn : Device.valid n) {s : Store H} (hs : StoreOk s) : StoreOk (initStore n s) :=
  ConfigOk.storeOk (Instantiate.ok divHost_ok hs (instantiate (profile neverFail) divHost hn s))

theorem installed_of_prefix {s t : Store H} {base addr : Nat}
    (hi : Installed n s base addr) (hp : s.funcs <+: t.funcs) : Installed n t base addr := by
  obtain ⟨tail, h⟩ := hp
  intro w
  rw [← h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp (hi w)).1, hi w]

end Silmaril.Wasm.Execution.ForthEngine.Device.Proofs
