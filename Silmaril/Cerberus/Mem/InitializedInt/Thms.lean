module

public import Silmaril.Cerberus.Mem.InitializedInt.Defs
import Silmaril.Proofs.Cerberus.Mem.InitializedInt

@[expose] public section
namespace Silmaril.Cerberus.Mem.Concrete.InitializedInt

/-- Local allocation result under explicit cursor-space and lifetime premises.
This does not relate the allocator's result to a pointer selected elsewhere. -/
theorem allocate (tags : Tags) (ann : List Annot) (s : State)
    (space : 0 < nextIntAddress s) (fresh : s.nextId ∉ s.dead) :
    ∃ allocated, allocateTyped tags s 4 (intType ann) =
      .ok (.allocated s.nextId (nextIntAddress s), allocated) ∧
      nextIntAddress s % 4 = 0 ∧ LiveInt allocated s.nextId (nextIntAddress s) :=
  Proofs.allocate tags ann s space fresh

/-- Typed store establishes the invariant on any live writable signed-int slot. -/
theorem store (tags : Tags) (ann : List Annot) (s : State) (id addr value : Int)
    (aligned : addr % 4 = 0) (live : LiveInt s id addr) (bounded : IntRange value) :
    ∃ written, storeTyped tags s (intType ann) (.allocated id addr) (.integer (.signed .int) value) =
      .ok ((addr, 4), written) ∧ Holds written id addr value :=
  Proofs.store tags ann s id addr value aligned live bounded

/-- The literal bounds in this invariant are those of the registered pinned ABI. -/
theorem bounds (tags : Tags) : registeredIntegerBounds tags (.signed .int) =
    some (-2147483648, 2147483647) := rfl

theorem Holds.preserved {s t : State} {id addr value : Int}
    (h : Holds s id addr value) (frame : Preserved s t id addr) : Holds t id addr value :=
  ⟨h.aligned, frame.live, h.bounded, frame.bytes.trans h.bytes,
    fun i hi => (frame.provenance i hi).trans (h.plain i hi)⟩

theorem of_store {tags : Tags} {ann : List Annot} {s written : State} {id addr value : Int}
    (aligned : addr % 4 = 0) (live : LiveInt s id addr) (bounded : IntRange value)
    (result : storeTyped tags s (intType ann) (.allocated id addr) (.integer (.signed .int) value) =
      .ok ((addr, 4), written)) : Holds written id addr value := by
  obtain ⟨w, hw, held⟩ := store tags ann s id addr value aligned live bounded
  rw [result] at hw
  cases hw
  exact held

theorem Holds.location {s : State} {id addr value : Int} (h : Holds s id addr value) (loc : Loc) :
    Holds {s with currentLocation := loc} id addr value :=
  ⟨h.aligned, ⟨h.live.alive, h.live.found⟩, h.bounded, h.bytes, h.plain⟩

theorem Holds.access {s : State} {id addr value : Int} (h : Holds s id addr value)
    (tags : Tags) (ann : List Annot) : accessTyped tags s (intType ann) (.allocated id addr) =
      .ok (id, addr, 4) :=
  access_int tags ann h.live

theorem Holds.load {s : State} {id addr value : Int} (h : Holds s id addr value)
    (tags : Tags) (ann : List Annot) : loadTyped tags s (intType ann) (.allocated id addr) =
      .ok (.integer (.signed .int) value, {s with lastUsed := some id}) :=
  load_int tags ann h.live h.plain h.bounded h.bytes

end Silmaril.Cerberus.Mem.Concrete.InitializedInt
