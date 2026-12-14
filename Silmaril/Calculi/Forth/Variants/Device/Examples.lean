module

public import Silmaril.Calculi.Forth.Variants.Device.Thms
public import Silmaril.Calculi.Forth.Variants.Indexed.Resources
meta import Silmaril.Calculi.Forth.Variants.Device.Defs

/-! # Buffered devices and indexed Forth programs -/

namespace Silmaril.Calculi.Forth.Variants.Device

private meta def check (src : String) (fuel : Nat) (st : Store) (expected : Effects.Reply Int World)
    (vocab : Vocabulary := standard) : Bool :=
  match parseWith vocab src with
  | .error _ => false
  | .ok p =>
    let im := Indexed.compile p
    let actual := fun n => Indexed.view (im.run (rules p).test handler n st)
    decide (actual fuel = .inl expected) &&
      (List.range (fuel + 1)).all fun n => decide (actual n = run p n st)

private meta def initial : World := { heap := #[0, -7], input := [65, 66, 67, 10] }

#guard check ": save key 0 ! ; save 0 @ dup emit" 32 ⟨[], initial⟩
  (.ok ⟨[65], { heap := #[65, -7], input := [66, 67, 10], output := #[65] }⟩)

#guard check ": copy dup 0= if drop else key emit 1 - recurse then ; 3 copy" 96 ⟨[], initial⟩
  (.ok ⟨[], { initial with input := [10], output := #[65, 66, 67] }⟩)

-- Rebinding sees the previous definition. Alternate vocabularies use the same reader.
#guard check ": emit 1 + emit ; 64 emit" 16 ⟨[], {}⟩ (.ok ⟨[], { output := #[65] }⟩)
#guard check "READ dup write" 8 ⟨[], { input := [255] }⟩ (.ok ⟨[255], { output := #[255] }⟩)
  [("read", .key), ("write", .emit)]

-- Faults preserve the current store. Earlier effects survive.
#guard check "65 emit 256 emit" 10 ⟨[], {}⟩ (.error .invalidOperand ⟨[256], { output := #[65] }⟩)
#guard check "-1 @" 3 ⟨[], initial⟩ (.error .invalidOperand ⟨[-1], initial⟩)
#guard check "99 2 !" 4 ⟨[], initial⟩ (.error .invalidOperand ⟨[2, 99], initial⟩)
#guard check "0 !" 3 ⟨[], initial⟩ (.error .underflow ⟨[0], initial⟩)
#guard check "key" 2 ⟨[], {}⟩ (.error .invalidOperand ⟨[], {}⟩)
#guard check "3 0 /" 3 ⟨[], initial⟩ (.error .invalidOperand ⟨[0, 3], initial⟩)
#guard match interpret ": f if emit ;" 0 with
  | .error (.missingEnd "then") => true
  | _ => false

-- Suspend inside the native word after consuming exactly one byte. Resume
-- directly on the same image without repeating the effect.
#guard match parse "key emit" with
  | .error _ => false
  | .ok p =>
    let im := Indexed.compile p
    match im.run (rules p).test handler 2 ⟨[], { input := [65, 66] }⟩ with
    | .inl _ => false
    | .inr c =>
      let r : Indexed.Result Int Nat Op World := Indexed.runM (m := Id) im.dict (rules p).test handler 5 c
      c.current.pc == 1 && c.saved.length == 1 &&
        decide (r = .inl (.ok ⟨[], { input := [66], output := #[65] }⟩))

-- Sparse keys, duplicate addresses, an empty body, then a missing name.
private meta def sparse : Program Int Op :=
  ⟨[(1000000000, []), (1000000000, [.prim .emit])], [.call 1000000000, .call 0]⟩
#guard runIndexed sparse 3 ⟨[7], {}⟩ = .inl (.error .unknown ⟨[7], {}⟩)

-- Monadic refusal is different from a terminal language error.
#guard match parse "key" with
  | .error _ => false
  | .ok p =>
    let im := Indexed.compile p
    let h : Effects.HandlerM Option Int Op World := fun _ _ => none
    (im.runM (rules p).test h 1 ⟨[], {}⟩).isSome && (im.runM (rules p).test h 2 ⟨[], {}⟩).isNone

end Silmaril.Calculi.Forth.Variants.Device
