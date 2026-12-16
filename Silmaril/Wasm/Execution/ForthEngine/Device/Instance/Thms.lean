module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Instance.Link

/-! # Validation and linking of the private memory provider -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

open Core Numerics Validation

variable {H : Type} {n base addr : Nat} {P : Profile} {host : HostSemantics H} {s t : Store H}

theorem memory_min (hn : Device.valid n) : (memory n).limits.min.val = pages n :=
  Proofs.memory_min hn

theorem module_ok (hn : Device.valid n) : ModuleOk (module n) moduleType :=
  Proofs.module_ok hn

theorem instantiate (P : Profile) (host : HostSemantics H) (hn : Device.valid n) (s : Store H) :
    Instantiate P host s (module n) []
      ⟨initStore n s, {module := modInst s.funcs.length s.mems.length}, []⟩ :=
  Proofs.instantiate P host hn s

/-- Allocation is unique, including the absence of segment or start code. -/
theorem instantiate_iff {c : Config H} (hn : Device.valid n) :
    Instantiate P host s (module n) [] c ↔
      c = ⟨initStore n s, {module := modInst s.funcs.length s.mems.length}, []⟩ :=
  Proofs.instantiate_iff hn

theorem ready_iff {r : Entry.Ready H} (hn : Device.valid n) :
    Entry.ReadyAfter P host ⟨s, module n, []⟩ r ↔
      r = ⟨initStore n s, modInst s.funcs.length s.mems.length⟩ :=
  Proofs.ready_iff hn

theorem ready (P : Profile) (host : HostSemantics H) (hn : Device.valid n) (s : Store H) :
    Entry.ReadyAfter P host ⟨s, module n, []⟩ ⟨initStore n s, modInst s.funcs.length s.mems.length⟩ :=
  (ready_iff hn).mpr rfl

theorem store_ok (hn : Device.valid n) (hs : StoreOk s) : StoreOk (initStore n s) :=
  Proofs.store_ok hn hs

/-- Loading the provider preserves every already allocated engine memory and table. -/
theorem init_preserves (n : Nat) (s : Store H) (vm : ModuleInst)
    (hm : ∀ a ∈ vm.mems, a < s.mems.length) : Words.Preserves vm s (initStore n s) :=
  ⟨⟨_, rfl⟩, fun a ha => List.getElem?_append_left (hm a ha), fun _ _ => rfl⟩

theorem mem_init (n : Nat) (s : Store H) : (initStore n s).mems[s.mems.length]? = some (fresh n) := by
  simp [initStore]

theorem installed (n : Nat) (s : Store H) : Installed n (initStore n s) s.funcs.length s.mems.length := by
  intro w
  cases w <;> simp [initStore, words, Word.index]

theorem installed_of_prefix (hi : Installed n s base addr) (hp : s.funcs <+: t.funcs) :
    Installed n t base addr :=
  Proofs.installed_of_prefix hi hp

theorem export_eq (base addr : Nat) (w : Word) :
    Game.Accept.exportFunc? (modInst base addr) w.descriptor.exportName = some (base + w.index) := by
  cases w <;> rfl

/-- Independent of the bindings for other modules in the same dictionary. -/
theorem resolves {dict : Words.Dictionary} (hi : Installed n s base addr)
    (hd : dict "device" = some (modInst base addr)) (w : Word) :
    Words.Resolves s dict w.descriptor (base + w.index) :=
  ⟨modInst base addr, by cases w <;> exact hd, export_eq base addr w, modInst base addr, w.func n, hi w⟩

theorem resolveAll_of_lookup {dict : Words.Dictionary} (hi : Installed n s base addr)
    (hd : dict "device" = some (modInst base addr)) :
    Words.resolveAll? s dict table = some (addresses base) :=
  Words.resolveAll?_iff.mpr (.cons (resolves hi hd .fetch) (.cons (resolves hi hd .store) .nil))

theorem resolveAll (hi : Installed n s base addr) :
    Words.resolveAll? s (dictionary base addr) table = some (addresses base) :=
  resolveAll_of_lookup hi rfl

end Silmaril.Wasm.Execution.ForthEngine.Device
