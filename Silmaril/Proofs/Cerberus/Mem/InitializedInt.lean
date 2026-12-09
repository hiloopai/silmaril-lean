module

public import Silmaril.Cerberus.Mem.InitializedInt.Defs
import Silmaril.Cerberus.Mem.TypedAggregateLaws.Defs

@[expose] public section
namespace Silmaril.Cerberus.Mem.Concrete.InitializedInt.Proofs

theorem store (tags : Tags) (ann : List Annot) (s : State) (id addr value : Int)
    (aligned : addr % 4 = 0) (live : LiveInt s id addr) (bounded : IntRange value) :
    ∃ written, storeTyped tags s (intType ann) (.allocated id addr) (.integer (.signed .int) value) =
      .ok ((addr, 4), written) ∧ Holds written id addr value := by
  let bs := encodeInteger 4 value
  let w := writeRepresentation addr (plainBytes bs) s
  refine ⟨{w with lastUsed := some id}, store_int tags ann live bounded, ⟨aligned, ?_, bounded, ?_, ?_⟩⟩
  · have h := writeRepresentation_allocations addr (plainBytes bs) s
    exact ⟨h.2.1 ▸ live.alive, h.1 ▸ live.found⟩
  · change fetchBytes 4 addr w.bytes = bs
    rw [writeRepresentation_bytes]
    simpa [plainBytes, List.map_map, Function.comp_def, bs, encodeInteger_length] using
      fetch_write addr bs s.bytes
  · intro i hi
    exact plain_pointer_none s addr bs i (by simpa [bs, encodeInteger_length] using hi)

theorem allocate (tags : Tags) (ann : List Annot) (s : State)
    (space : 0 < nextIntAddress s) (fresh : s.nextId ∉ s.dead) :
    ∃ allocated, allocateTyped tags s 4 (intType ann) =
      .ok (.allocated s.nextId (nextIntAddress s), allocated) ∧
      nextIntAddress s % 4 = 0 ∧ LiveInt allocated s.nextId (nextIntAddress s) := by
  refine ⟨_, allocate_int tags ann s space, ?_, ?_⟩
  · unfold nextIntAddress
    omega
  · let slot : Allocation := {base := nextIntAddress s, size := 4, objectType := some (intType ann)}
    refine ⟨?_, slot, ?_, rfl, rfl, rfl, rfl⟩
    · rw [(writeRepresentation_allocations _ _ _).2.1]
      exact fresh
    · exact Map.lookup_insert _ _ _

end Silmaril.Cerberus.Mem.Concrete.InitializedInt.Proofs
