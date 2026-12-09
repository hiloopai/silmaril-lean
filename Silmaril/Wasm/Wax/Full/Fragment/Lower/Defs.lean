module

public import Silmaril.Wasm.Wax.Full.Fragment.Defs
public import Silmaril.Wasm.Wax.Compile.Defs

@[expose] public section

/-! # Lowering commutation for the Wax Core Fragment: the interface

**Observation.** Both lowerings are compared at the repository's Core module
`Silmaril.Wasm.Module`:

* fragment: `Wax.lowerValid : Wax.Module → Except String Wasm.Module` (lowering, then
  `Validation.validate?`);
* full: `fullLower : Full.Module Loc → Except ε Wasm.Module`. With the full-layer pipeline this
  is `Lower.lowerModule` (#7730, AST → `Target.Text.Module`), then the resolver to the binary
  target module (#7744, T3), then `Bridge.toCoreModule` (#7760), keeping the Core module and
  dropping the `Layout`. Name sections and the other layout metadata are not observed.

`LowerAgreesOn fullLower m` is commutation on one fragment module, for every full AST that
retracts to it, whatever its locations. `LoweringSound` (`Fragment.Thms`) is the same at
every module (`loweringSound_iff`). Neither is assumed by any theorem.

**Common supported profile.** `#7730` at `8964eb77` lowers instruction bodies through four
lanes:
* numeric: literals, `char`, unary and binary operators, numeric casts;
* locals: `get`, `set`, `tee`, `let`, `nop`, sequences;
* control: `block`, `loop`, `if`, `while`, `br`, `br_if`, `return`, `unreachable`, `?:`;
* calls: `call`.

Module level: the full lowering reports declared subtyping (`type b : a = …`) as the gc lane's,
so such type definitions are outside the profile too.

The fragment supports more, mainly the GC lane: structs, arrays, reference casts and tests,
`br_on_*`, `null`, strings, tail calls and `br_table`. `inProfile` is the intersection, as an
executable predicate. Commutation is to be established on `inProfile` modules first, and
extended as lanes are added.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

/-- Commutation of the two lowerings on one fragment module. -/
def LowerAgreesOn {ε : Type} (fullLower : Full.Module Loc → Except ε Wasm.Module)
    (m : Wax.Module) : Prop :=
  ∀ w, Wax.lower m = .ok w → ∀ y, retractModule y = some m → fullLower y = .ok w

/-- The same, for the validated lowering behind `toWasm`/`toWat`. -/
def LowerValidAgreesOn {ε : Type} (fullLower : Full.Module Loc → Except ε Wasm.Module)
    (m : Wax.Module) : Prop :=
  ∀ w, Wax.lowerValid m = .ok w → ∀ y, retractModule y = some m → fullLower y = .ok w

/-- A numeric cast target (the numeric lane), not a reference cast (the GC lane). -/
def numericCast : Wax.CastType → Bool
  | .val .i32 | .val .i64 | .val .f32 | .val .f64 | .signed .. => true
  | .ascribed .i32 | .ascribed .i64 | .ascribed .f32 | .ascribed .f64 => true
  | _ => false

mutual

/-- An instruction in the common profile of the fragment and the full lowering lanes. -/
def inProfile : Wax.Instr → Bool
  | .block _ _ b | .loop _ _ b | .sequence b => inProfileList b
  | .while_ _ c s b => inProfile c && inProfileOpt s && inProfileList b
  | .if_ _ _ c t e => inProfile c && inProfileList t && inProfileOptList e
  | .unreachable | .nop | .get _ | .int _ | .float _ | .char _ => true
  | .set _ _ v | .tee _ v | .unop _ v | .brIf _ v => inProfile v
  | .call f args => inProfile f && inProfileList args
  | .cast v t => numericCast t && inProfile v
  | .binop _ a b => inProfile a && inProfile b
  | .let_ _ init | .br _ init | .return_ init => inProfileOpt init
  | .select c a b => inProfile c && inProfile a && inProfile b
  | .hole | .null | .string .. | .tailCall .. | .test .. | .nonNull _ | .struct .. | .structDefault _
  | .structGet .. | .structSet .. | .array .. | .arrayDefault .. | .arrayFixed .. | .arrayGet ..
  | .arraySet .. | .brTable .. | .brOnNull .. | .brOnNonNull .. | .brOnCast .. | .brOnCastFail .. =>
    false

def inProfileList : List Wax.Instr → Bool
  | [] => true
  | i :: is => inProfile i && inProfileList is

def inProfileOpt : Option Wax.Instr → Bool
  | none => true
  | some i => inProfile i

def inProfileOptList : Option (List Wax.Instr) → Bool
  | none => true
  | some is => inProfileList is

end

/-- A module in the common profile. Every body and global initializer is in the profile, and no
type declares a supertype: the full lowering leaves declared subtyping to the gc lane. -/
def inProfileModule (m : Wax.Module) : Bool :=
  m.all fun
    | .func _ _ _ _ body _ => inProfileList body
    | .global _ _ _ init _ => inProfile init
    | .types g => g.all fun d => d.supertype.isNone
    | _ => true

end Silmaril.Wasm.Wax.Full.Fragment
