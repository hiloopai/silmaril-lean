module

import Silmaril.Formats.Lemon.Runtime.Memory.Thms

namespace Silmaril.Formats.Lemon.Runtime.Tests

open Memory

private def machine : Machine Nat Nat Unit Nat Nat where
  initial := 0
  decide
    | _, .token 9 _ => .error
    | _, .token _ _ => .shift 1
    | 1, .eof _ => .reduce () 1
    | 2, .eof _ => .accept
    | _, .eof _ => .error
  shiftValue := id
  lhs := fun _ => 3
  goto := fun _ _ => 2

private def handler : Handler Nat Nat Nat Nat Unit Nat Nat Nat Nat where
  reduce c a _ _ _ w value w' effects := value = c + a ∧ w' = w ∧ effects = [value]
  accept _ a w w' effects := w' = w ∧ effects = [a]
  syntaxError _ a _ w w' effects := w' = w ∧ effects = [a]
  discardInput _ _ _ w w' effects := w' = w ∧ effects = []
  overflow _ _ w w' effects := w' = w ∧ effects = []
  discard _ a entry w w' effects := w' = w ∧ effects = [entry.minor + a.getD 0]

private def initialized : Parser Nat Nat Nat Nat Nat := .init 10
private def shifted : Parser Nat Nat Nat Nat Nat := ⟨10, some 5, [⟨1, 2, 11⟩]⟩
private def accepted : Parser Nat Nat Nat Nat Nat := ⟨10, some 6, []⟩
private def reused : Parser Nat Nat Nat Nat Nat := ⟨10, some 7, [⟨1, 2, 12⟩]⟩

private theorem accepts_then_reuses :
    Trace machine handler 2 [(.token 2 11, 5), (.eof 0, 6), (.token 2 12, 7)]
      initialized 0 reused 0
      [.shift 2, .reduce (), .effect 16, .accept, .effect 6, .shift 2] := by
  change Trace machine handler 2 [(.token 2 11, 5), (.eof 0, 6), (.token 2 12, 7)]
    initialized 0 reused 0
    ([.shift 2] ++ ([.reduce (), .effect 16, .accept, .effect 6] ++ ([.shift 2] ++ [])))
  apply Trace.cons (middle := shifted) (world' := 0)
  · exact ⟨rfl, rfl, .shift rfl (by decide) rfl⟩
  apply Trace.cons (middle := accepted) (world' := 0)
  · refine ⟨rfl, rfl, ?_⟩
    change Feed machine handler 2 10 6 (.eof 0) shifted.stack 0 accepted.stack 0
      (.reduce () :: [16].map Event.effect ++ [.accept, .effect 6])
    refine Feed.reduce (rule := ()) (arity := 1) (stack := shifted.stack) (value := 16)
      (middle := 0) (effects := [16]) (events := [.accept, .effect 6])
      rfl (by decide) (by decide) ⟨rfl, rfl, rfl⟩ ?_
    apply Feed.accept (root := ⟨2, 3, 16⟩) (effects := [6])
    · rfl
    · exact ⟨rfl, rfl⟩
  refine Trace.cons (middle := reused) (world' := 0) (events := [.shift 2]) (rest := [])
    ?_ (.nil _ _)
  exact ⟨rfl, rfl, .shift rfl (by decide) rfl⟩

example : reused.stack.length < 2 := accepts_then_reuses.preservesCapacity (by decide)

-- Syntax errors discard the lookahead and leave the stack for later cleanup.
example : Push machine handler 2 (.token 9 12) 7 shifted 0 { shifted with lastExtra := some 7 } 0
    [.syntaxError, .effect 7, .discardInput] := by
  exact ⟨rfl, rfl, .error rfl (report := [7]) (discard := []) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩

-- A full fixed stack is drained before the overflow hook, with the current extra argument.
example : Push machine handler 2 (.token 2 12) 7 shifted 0 ⟨10, some 7, []⟩ 0
    [.discard 2, .effect 18, .overflow] := by
  refine ⟨rfl, rfl, ?_⟩
  change Feed machine handler 2 10 7 (.token 2 12) shifted.stack 0 [] 0
    ((.discard 2 :: [18].map Event.effect ++ []) ++ [.overflow] ++ [].map Event.effect)
  exact .overflow rfl (.inl ⟨2, 12, 1, rfl, rfl⟩) (.cons ⟨rfl, rfl⟩ (.nil _)) ⟨rfl, rfl⟩

/- A toy byte layout. The 8-bit addresses here keep the concrete memory example small. -/
private def layout : Layout where
  pointerBits := 8
  allocSizeBits := 8
  convention := "test"
  objectSize := 16
  objectAlign := 2
  entrySize := 4
  entryAlign := 2
  capacity := 2
  inlineOffset := 8
  topPtr := ⟨0, 1⟩
  basePtr := ⟨1, 1⟩
  endPtr := ⟨2, 1⟩
  context := none
  extra := none
  control := ⟨0, 1⟩
  major := ⟨1, 1⟩
  minor := ⟨2, 1⟩
  heapAPI := true
  nullFree := false

private theorem layoutWF : layout.WellFormed := by
  simp [layout, Layout.WellFormed, Layout.stack, Layout.headerFields, Layout.entryFields,
    Field.fits, Field.disjoint, List.pairwise_cons, List.mem_cons]

private def startMem : Memory Bool :=
  ⟨fun addr => if addr = 4 then some 99 else none, fun _ => none, fun _ => none⟩

private def parserMem (active : Bool) : Memory Bool where
  bytes addr := if 32 ≤ addr ∧ addr < 48 then
    some (if addr = 32 ∨ addr = 33 then 40 else if addr = 34 then 44 else 0)
    else startMem.bytes addr
  owner addr := if addr = 32 then some true else none
  activeObject addr := if active && addr == 32 then some (16, .heap true) else none

private def malloc : Callback := ⟨120, "test", .allocate 8 8⟩
private def release : Callback := ⟨121, "test", .release 8⟩

private theorem mallocValid : malloc.valid layout (.allocate 8 8) :=
  ⟨by decide, by decide, rfl, rfl⟩

private theorem releaseValid : release.valid layout (.release 8) :=
  ⟨by decide, by decide, rfl, rfl⟩

private def spec : Spec Nat Nat Nat Nat Unit Nat Nat Nat Nat Bool where
  layout := layout
  wellFormed := layoutWF
  encoding := ⟨fun p => [UInt8.ofNat p], fun _ => [], fun _ => [], fun k => [UInt8.ofNat k],
    fun s => [UInt8.ofNat s], fun _ v => [some (UInt8.ofNat v)], [0], fun _ _ => True⟩
  machine := machine
  handler := handler
  allocator := {
    allocates := fun callback domain => callback.address = 120 ∧ domain = true
    releases := fun callback domain => callback.address = 121 ∧ domain = true
    alloc := fun _ _ _ w result _ w' => w' = w + 1 ∧ (result = some 32 ∨ result = none)
    free := fun _ base _ w _ w' => base = 32 ∧ w' = w + 1 }

private theorem parserBlock (active : Bool) : Block layout (.heap true) 32 (parserMem active) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, rfl, ?_⟩
  · intro i hi
    have inside : 32 ≤ 32 + i ∧ 32 + i < 48 := by
      change i < 16 at hi
      omega
    simp [parserMem, inside]
  · intro addr width storage different present
    simp [parserMem, different] at present

private theorem parserFrame (before after : Bool) :
    Memory.sameObjectFrame layout 32 (parserMem before) (parserMem after) := by
  refine ⟨fun _ _ => rfl, rfl, ?_⟩
  intro addr h
  simp [parserMem, h]

private theorem frameFromStart (active : Bool) :
    Memory.outside 32 layout.objectSize startMem (parserMem active) := by
  intro addr h
  change addr < 32 ∨ 48 ≤ addr at h
  have outside : ¬ (32 ≤ addr ∧ addr < 48) := by omega
  simp [parserMem, outside]

private theorem freshAtStart : Memory.absent startMem 32 layout.objectSize := by
  intro i _
  have outside : 32 + i ≠ 4 := by omega
  simp [startMem, outside]

private theorem readsByte (mem : Memory Bool) (address : Nat) (field : Field) (value : UInt8)
    (width : field.width = 1) (read : mem.bytes (address + field.offset) = some value) :
    mem.reads address field [value] := by
  refine ⟨width.symm, ?_⟩
  intro i hi
  have hzero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  subst i
  exact read

private theorem liveInit : spec.live (.heap true) 32 initialized (parserMem true) 1 := by
  refine ⟨parserBlock true, rfl, by decide, readsByte _ _ _ _ rfl rfl,
    readsByte _ _ _ _ rfl rfl, readsByte _ _ _ _ rfl rfl, readsByte _ _ _ _ rfl rfl,
    readsByte _ _ _ _ rfl rfl, ?_, ?_, ?_, trivial⟩
  · simp [Memory.readsOptional, spec, layout]
  · simp [initialized, Parser.init]
  · simp [initialized, Parser.init]

private theorem allocOK : spec.alloc malloc true 10 startMem 0 (some 32) (parserMem true) 1 := by
  refine ⟨rfl, parserMem false, ?_, ⟨⟨parserBlock false, rfl⟩, liveInit, parserFrame false true⟩⟩
  refine ⟨mallocValid, ⟨rfl, rfl⟩, ⟨rfl, Or.inl rfl⟩, rfl, rfl, freshAtStart,
    ⟨parserBlock false, rfl⟩, frameFromStart false, ?_, ?_⟩
  · intro addr h
    simp [parserMem, startMem, h]
  · intro _ _
    rfl

private theorem freeOK : spec.free release (some 32) (parserMem true) 1 startMem 2 [] := by
  apply Spec.free.heap (domain := true) (parser := initialized) (cleaned := parserMem false)
    (middle := 1) rfl
  · exact ⟨liveInit, .nil _, trivial, ⟨parserBlock false, rfl⟩, parserFrame true false⟩
  refine ⟨releaseValid, ⟨rfl, rfl⟩, ⟨parserBlock false, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl,
    freshAtStart, fun addr h => (frameFromStart false addr h).symm, ?_, ?_⟩
  · intro addr h
    simp [parserMem, startMem, h]
  · intro _ _
    rfl

example : startMem = startMem ∧ spec.allocator.releases release true :=
  spec.alloc_free_restores_storage allocOK freeOK

example : spec.alloc malloc true 10 startMem 0 none startMem 1 :=
  ⟨rfl, startMem, ⟨mallocValid, ⟨rfl, rfl⟩, ⟨rfl, Or.inr rfl⟩, rfl⟩, rfl⟩

example : ¬ spec.free release none startMem 0 startMem 0 [] := by
  intro h
  cases h with
  | null _ nullable => cases nullable

private def callerMem (active : Bool) : Memory Bool :=
  { parserMem active with
    activeObject := fun addr => if active && addr == 32 then some (16, .borrowed 16) else none }

private theorem callerBlock (active : Bool) : Block layout (.borrowed 16) 32 (callerMem active) := by
  obtain ⟨address, aligned, covers, limit, present, _, _⟩ := parserBlock active
  refine ⟨address, aligned, covers, limit, present, trivial, ?_⟩
  intro addr width storage different token
  simp [callerMem, different] at token

private theorem callerRaw : Raw layout (.borrowed (Domain := Bool) 16) 32 (callerMem false) :=
  ⟨callerBlock false, rfl⟩

private theorem callerLive : spec.live (.borrowed 16) 32 initialized (callerMem true) 1 :=
  ⟨callerBlock true, rfl, liveInit.2.2⟩

private theorem callerFrame (before after : Bool) :
    Memory.sameObjectFrame layout 32 (callerMem before) (callerMem after) := by
  refine ⟨fun _ _ => rfl, rfl, ?_⟩
  intro addr h
  simp [callerMem, h]

-- Finalize relinquishes the live token and leaves the caller's block available for Init.
example : spec.finalize (.borrowed 16) 32 initialized (callerMem true) 1 (callerMem false) 1 [] ∧
    spec.init (.borrowed 16) 32 10 (callerMem false) (callerMem true) 1 :=
  ⟨⟨callerLive, .nil _, trivial, callerRaw, callerFrame true false⟩,
    ⟨callerRaw, callerLive, callerFrame false true⟩⟩

-- The caller may lend heap bytes. The owner's token alone does not license ParseFree.
example {after : Memory Bool} {world : Nat} {events : List (Event Nat Unit Nat)} :
    ¬ spec.free release (some 32) (callerMem true) 1 after world events := by
  intro h
  cases h with
  | heap _ finalize _ =>
    have token := finalize.1.2.1
    cases token

end Silmaril.Formats.Lemon.Runtime.Tests
