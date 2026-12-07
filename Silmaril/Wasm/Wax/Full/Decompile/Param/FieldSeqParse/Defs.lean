module

public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Two.Defs

/-! # Module-field cursors and field segments

`FieldCursor toks c target` is the per-field interface that `FieldSeqParse.Thms` composes. It
says that the production `moduleField`, at any fuel at least `c`, reads the token window `toks`
to a plain field that relocates to `target`. This holds in every token array and at every
position, whatever follows the window.

`FieldSeg` packages one module field: its token kinds, fuel offset and target. `ExprCursor` is the
analogous interface for an expression that stops at `;`, used by the global-field cursor.

The drop-window parser model (`KL`, `frun`) comes from the fragment lane's `ParseGrammar`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **A module-field cursor.** At every fuel `k + c`, production `moduleField` reads exactly the
window `toks`, whatever follows it, to a plain field relocating to `target`. -/
def FieldCursor (toks : List Token) (c : Nat) (target : Located (ModuleField Loc)) : Prop :=
  ∀ (ts : Array LToken) (i k : Nat) (r : List Token), (KL ts).drop i = toks ++ r →
    ∃ lf, frun (Parse.moduleField ts (k + c)) i = .ok (.plain lf, i + toks.length) ∧
      relocLocatedField Loc.dummy lf = target

/-- One module field of a token stream: its token kinds, the fuel offset its cursor needs, and
the field it reads to up to locations. -/
structure FieldSeg where
  toks : List Token
  fuel : Nat
  target : Located (ModuleField Loc)

/-- A segment the sequencing theorem accepts: it starts with a token that can start a field and
is not `;`; its fuel offset is at most `64` per token; and it has a field cursor. -/
def FieldSeg.Ok (s : FieldSeg) : Prop :=
  (∃ t rest, s.toks = t :: rest ∧ t ≠ .semi ∧ Parse.startsField? t = true) ∧
    s.fuel ≤ 64 * s.toks.length ∧ FieldCursor s.toks s.fuel s.target

/-- The token kinds of a field sequence. -/
def segsToks (segs : List FieldSeg) : List Token := segs.flatMap FieldSeg.toks

/-- **An expression cursor stopping at `;`.** At every fuel `k + c`, production
`expr ts (k + c) 0 false` reads exactly `toks` before a `;`, to an expression relocating to
`target`. -/
def ExprCursor (toks : List Token) (c : Nat) (target : Instr Loc) : Prop :=
  ∀ (ts : Array LToken) (i k : Nat) (r : List Token), (KL ts).drop i = toks ++ .semi :: r →
    ∃ e kd, frun (Parse.expr ts (k + c) 0 false) i = .ok ((e, kd), i + toks.length) ∧
      relocInstr Loc.dummy e = target

/-- `let` for a mutable global, `const` for an immutable one. -/
def mutTok : Bool → Token
  | true => .let_
  | false => .const

/-- The tokens of the global definition `let|const x : T = e;`, with `etoks` the kinds of `e`. -/
def globalToks (isMut : Bool) (x : String) (T : SType) (etoks : List Token) : List Token :=
  [mutTok isMut, .ident x, .colon, .ident T.name, .equal] ++ etoks ++ [.semi]

/-- The global definition field, at `Loc.dummy`, with no attributes. -/
def globalTarget (isMut : Bool) (x : String) (T : SType) (e : Instr Loc) :
    Located (ModuleField Loc) :=
  ⟨.global ⟨x, Loc.dummy⟩ isMut (some T.full) e [], Loc.dummy⟩

/-- The global definition as a field segment, with the expression's fuel offset `ce`. -/
def globalSeg (isMut : Bool) (x : String) (T : SType) (etoks : List Token) (ce : Nat)
    (e : Instr Loc) : FieldSeg :=
  ⟨globalToks isMut x T etoks, ce + 2, globalTarget isMut x T e⟩

/-! ## Two instances, for mixed modules -/

/-- The `f64` global `let|const x: f64 = ±mag;`. -/
def f64GlobalSeg (isMut : Bool) (x : String) (neg : Bool) (mag : String) : FieldSeg :=
  globalSeg isMut x .f64 (floatSignedKinds neg mag) 4 (signedFloat neg mag)

/-- The exported constant `i32` function `#[export = name] fn f_i: t_0() -> i32 { ±n; }`. -/
def constFnSeg (i : Nat) (name : String) (b : BitVec 32) : FieldSeg :=
  ⟨fieldKinds i name b, 9, constFnField i (Convert.intLit .i32 b) name⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
