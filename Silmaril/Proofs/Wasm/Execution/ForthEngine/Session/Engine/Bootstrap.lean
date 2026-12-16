module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Machine
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Startup
import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Thms

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs

open Core
variable {H W : Type} {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat}
  {s : Store H} {as : List Nat} {ready : Entry.Ready H} {view : Store H → W} {inv : Store H → Prop}

private theorem word_type (h : Prepared b ws reg pages s as ready)
    (i : Nat) (d : Words.Descriptor) (hd : ws[i]? = some d) :
    ready.instance_.types[i]? = some d.sig.defined := by
  rw [h.allocated.types]
  obtain ⟨rest, hr⟩ := Module.types_prefix ws (Module.bodies b ws reg) (Module.extra ws.length reg pages)
  have lt := (List.getElem?_eq_some_iff.mp hd).1
  rw [← hr, List.append_assoc, List.getElem?_append_left (by simpa using lt), List.getElem?_map, hd]
  rfl

private theorem linked (h : Prepared b ws reg pages s as ready) :
    Builtin.Linked ready.store ready.instance_ ws reg (!reg) := by
  have width := h.width
  refine ⟨by omega, h.words, ?_, ?_, fun _ => word_type h⟩
  · rintro rfl; rfl
  · rintro rfl; exact h.fresh rfl

private theorem maximum (h : pages.getD 65536 ≤ 65536) :
    (Module.initialMemory pages).type.limits.max.map Fin.val = pages := by
  cases pages with
  | none => rfl
  | some n =>
    change n ≤ 65536 at h
    change some (n % (2 ^ 64)) = some n
    rw [Nat.mod_eq_of_lt (by omega)]

private theorem initial_pages (pages : Option Nat) : (Module.initialMemory pages).pages = 1 := by
  simp [Module.initialMemory, MemInst.pages, Execution.Memory.pageSize, ByteArray.size]

theorem initial_rep (h : Prepared b ws reg pages s as ready) (ok : inv ready.store) :
    Rep (atLoad b ws reg pages s ready) view inv
      ((atLoad b ws reg pages s ready).initial (view ready.store)) ready.store := by
  have mem : ready.instance_.mems[0]? = some s.mems.length := by rw [h.allocated.memories]; rfl
  have space : Memory.pagesFor Machine.reset.size ≤ (Module.initialMemory pages).pages := h.zero.positive
  exact ⟨⟨h.abi.resident, linked h, mem, ⟨_, _, h.memory,
    ⟨h.zero, Machine.Rep.initial, Machine.reset_fits, space⟩, initial_pages pages, maximum h.limit⟩,
    rfl, ok⟩, h.abi.names, h.abi.init⟩

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs
