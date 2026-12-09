module

public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs

@[expose] public section

/-! # Wax full lowering: expanding Wax notations in a text module

`expand` replaces every `Instr.sugar` node (`(@string …)`, `(@char …)`) by its expansion.
Plain WAT and the binary path both expand the **whole module** first, before declaring
referenced functions or anything else. So both see the same instructions, and neither
has a per-instruction rule.

**Invariant (`check`).** An expansion is accepted only in the following shape, modelled
on what the production lowering emits (`Lower/Body/Defs.lean` for characters,
`Lower/GC/Defs.lean` for string arrays):
- a **character** `c` expands to exactly `i32.const n`, with `n` the decimal code point
  of `c`;
- a **string** expands to `k` constants `i32.const n₁ … i32.const nₖ` in decimal, then
  `array.new_fixed $t k`. The `nᵢ` are either the bytes of the literal or its UTF-16 code
  units. When the form names a type, `$t` is that type.

**What `check` does not establish.** It is a shape check, not a check against the
module's types:
- it accepts bytes or UTF-16 units without looking at `$t`'s element width (`i8` or
  `i16`);
- when the form names no type (`ty = none`), it does not check that `$t` is the actual
  default string type.

That is enough for what is claimed here, which is about the supplied expansion only: plain
WAT and binary output are those of the expansion alone. Agreement of the expansion with
the source literal — its inferred or default type, and the encoding that type's width
selects — is an **obligation of the lowering**, not a checked invariant.

**Hints.** A hint on a character applies to its one instruction. A hint on a string,
whose expansion is several instructions, is rejected: no instruction would carry it
without a choice the reference does not make.

So the claim that plain WAT and binary output are those of the expansion is made for
checked modules. An expansion of any other shape, including one holding a guard, a call
or a conditional, is rejected by `check`, which runs before both outputs.
-/

namespace Silmaril.Wasm.Wax.Full.SugarExpand

open Target Target.Text

mutual

def instr : TInstr → List TInstr
  | .sugar _ _ e => instrs e
  -- A checked module hints only one-instruction expansions (`check`), so the hint is kept;
  -- the other branch is reached only by input that `check` rejects.
  | .hinted h i =>
    match instr i with
    | [j] => [.hinted h j]
    | js => js
  | .block l bt b => [.block l bt (instrs b)]
  | .loop l bt b => [.loop l bt (instrs b)]
  | .if l bt t e => [.if l bt (instrs t) (instrs e)]
  | .tryTable l bt cs b => [.tryTable l bt cs (instrs b)]
  | .try l bt b cs ca => [.try l bt (instrs b) (catches cs) (opt ca)]
  | .ifAnnotation c t e => [.ifAnnotation c (instrs t) (opt e)]
  | i => [i]

def instrs : List TInstr → List TInstr
  | [] => []
  | i :: is => instr i ++ instrs is

def catches : List (TIdx × List TInstr) → List (TIdx × List TInstr)
  | [] => []
  | (t, b) :: cs => (t, instrs b) :: catches cs

def opt : Option (List TInstr) → Option (List TInstr)
  | none => none
  | some b => some (instrs b)

end

def field : ModuleField → ModuleField
  | .func id tu locals body ex p => .func id tu locals (instrs body) ex p
  | .global id g init ex => .global id g (instrs init) ex
  | .table id t (.expr e) ex => .table id t (.expr (instrs e)) ex
  | .table id t (.segment es) ex => .table id t (.segment (es.map instrs)) ex
  | .elem id t init m =>
    .elem id t (init.map instrs) (match m with | .active i off => .active i (instrs off) | m => m)
  | .data id init (.active i off) => .data id init (.active i (instrs off))
  | .moduleIf c th el => .moduleIf c (fields th) (match el with | some e => some (fields e) | none => none)
  | f => f
where
  fields : List ModuleField → List ModuleField
    | [] => []
    | f :: fs => field f :: fields fs

/-- The module with every Wax notation replaced by its expansion. -/
def expand (m : Text.Module) : Text.Module := { m with fields := m.fields.map field }

/-! ## The shape invariant (see the module doc for what it does not check) -/

/-- The UTF-16 code units of a string. -/
def utf16 (s : String) : List Nat :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 0x10000 then [n]
    else [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400]

/-- `i32.const` with a decimal literal, as the lowering writes it. -/
def decimalConst? : TInstr → Option Nat
  | .const (.i32 l) =>
    if !l.isEmpty && l.all Char.isDigit && (l == "0" || !l.startsWith "0") then l.toNat? else none
  | _ => none

/-- An expansion has the production shape for its form. -/
def wellFormed : Sugar TIdx → List TInstr → Bool
  | .char c, [i] => decimalConst? i == some c.toNat
  | .string ty parts, e =>
    match e.reverse with
    | .arrayNewFixed t k :: rconsts =>
      let vals := rconsts.reverse.map decimalConst?
      let bytes := parts.flatten
      let units := (String.fromUTF8? ⟨bytes.toArray⟩).map utf16
      vals.all Option.isSome && k == vals.length && (ty.all (· == t)) &&
        (vals.filterMap id == bytes.map (·.toNat) || some (vals.filterMap id) == units)
    | _ => false
  | _, _ => false

mutual

def checkInstr : TInstr → Except String Unit
  | .sugar _ f e => if wellFormed f e then pure () else
      throw "a (@string …)/(@char …) expansion is not in the accepted shape"
  | .hinted _ (.sugar _ (.string ..) _) =>
      throw "a hint on (@string …) has no instruction to attach to"
  | .hinted _ i => checkInstr i
  | .block _ _ b | .loop _ _ b | .tryTable _ _ _ b => checkInstrs b
  | .if _ _ t e => do checkInstrs t; checkInstrs e
  | .try _ _ b cs ca => do
    checkInstrs b; checkCatches cs
    match ca with
    | some c => checkInstrs c
    | none => pure ()
  | .ifAnnotation _ t e => do
    checkInstrs t
    match e with
    | some b => checkInstrs b
    | none => pure ()
  | _ => pure ()

def checkInstrs : List TInstr → Except String Unit
  | [] => pure ()
  | i :: is => do checkInstr i; checkInstrs is

def checkCatches : List (TIdx × List TInstr) → Except String Unit
  | [] => pure ()
  | (_, b) :: cs => do checkInstrs b; checkCatches cs

end

/-- Every expansion of the module has the production shape (see the module doc). -/
def check (m : Text.Module) : Except String Unit :=
  checkFields m.fields
where
  checkFields : List ModuleField → Except String Unit
    | [] => pure ()
    | f :: fs => do checkField f; checkFields fs
  checkField : ModuleField → Except String Unit
    | .func _ _ _ body _ _ => checkInstrs body
    | .global _ _ init _ => checkInstrs init
    | .table _ _ (.expr e) _ => checkInstrs e
    | .table _ _ (.segment es) _ => es.forM checkInstrs
    | .elem _ _ init m => do
      init.forM checkInstrs
      match m with
      | .active _ off => checkInstrs off
      | _ => pure ()
    | .data _ _ (.active _ off) => checkInstrs off
    | .moduleIf _ th el => do
      checkFields th
      match el with
      | some e => checkFields e
      | none => pure ()
    | _ => pure ()

/-- Check, then expand: the one entry point both outputs use. -/
def expandChecked (m : Text.Module) : Except String Text.Module := do
  check m
  pure (expand m)

end Silmaril.Wasm.Wax.Full.SugarExpand
