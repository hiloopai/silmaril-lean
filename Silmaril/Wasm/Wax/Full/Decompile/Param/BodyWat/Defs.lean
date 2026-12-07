module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeDriver.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource

@[expose] public section

/-! # One exported function with named locals and any WAT body

`DWatLayout`, `DWatLex` and `DWatModule` read back the declared-local family `DFn`. They use the
function body only through a few facts. A `WatBody` packages a body with exactly those facts.

The module shell is `DFn`'s and `LFn`'s: one type `$t_0 = (t, t) → t`, and one function `$f_0`
exported as `"run"`, with parameters `$x_0`, `$x_1` and declared locals `$x_2 … $x_{nl+1}`
(`dlLocals t nl`).

The body is three things:
* **`B`**, the lowered instructions, with these facts:
  * every instruction is one flat printer line at depth `1` (`flat`);
  * the printer's pre-layout passes leave it unchanged (`fixed`);
  * it is non-empty (`ne`).
* **`T`**, its word atoms (`toks`), with these facts:
  * every token is an atom (`atoms`);
  * the hint pass finds no implicit type uses in it (`hints`).
* **`C`**, the Core code that production `Source.expr?` reads `T` as, in any context naming the
  locals `x_0 … x_{nl+1}` (`read`).

`bLowered b`, `bWatText b chunks`, `bDoc b` and `bCore b` are the shell's lowered module, printed
text, bracketed document and Core module.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- The local names `x_0, …, x_{n-1}`. -/
def localNames (n : Nat) : List (Option String) :=
  (List.range n).map fun j => some (Convert.localName j)

/-- A WAT body for the named-locals shell, with what its read-back needs. -/
structure WatBody where
  t : Silmaril.Wasm.IntType
  nl : Nat
  B : List Target.TInstr
  T : List SExp
  C : List Silmaril.Wasm.Instr
  bounded : 2 + nl < 2 ^ 32
  flat : ∀ i ∈ B, FlatAt 1 i (dWords i)
  fixed : BodyFixed B
  ne : B ≠ []
  toks : flatAtoms dWords B = T
  atoms : ∀ x ∈ T, ∃ a, x = .atom a
  hints : ∀ R : IdCtx, Source.syntaxTypeHints R T = []
  read : ∀ I : IdCtx, I.locals = localNames (2 + nl) →
    (Source.expr? I T).map Subtype.val = some C

/-- The lowered module. -/
def bLowered (b : WatBody) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types (dTypeRec b.t),
        .func (some "f_0") (dTypeUse b.t) (dlLocals b.t b.nl) b.B ["run"] none ] }

/-- The declared locals' printed items. -/
def bLocalItems (b : WatBody) : List String :=
  (dlLocals b.t b.nl).map fun (n, t) => Wat.paren ("local" :: Wat.optId n ++ [Wat.valType t])

/-- All printed lines, for a chunking `chunks` of the local items. -/
def bWatLines (b : WatBody) (chunks : List (List String)) : List Wat.Line :=
  Wat.recLines 0 (dTypeRec b.t) ++ Wat.funcHeadLines 0 dHead (Wat.sigItems (dTypeUse b.t)) ++
    chunks.map (fun c => (⟨1, " ".intercalate c⟩ : Wat.Line)) ++
    b.B.map (fun ins => (⟨1, flatText (dWords ins)⟩ : Wat.Line)) ++ [⟨0, ")"⟩]

/-- The printed text. -/
def bWatText (b : WatBody) (chunks : List (List String)) : String :=
  String.join ((bWatLines b chunks).map fun l => l.render ++ "\n")

/-- The function field's tree. -/
def bFnTree (b : WatBody) : SExp :=
  listOf (dFnHead b.t ++ (List.range b.nl).map (fun j => dLocalTree b.t (2 + j)) ++ b.T)

/-- The bracketed document. -/
def bDoc (b : WatBody) : SExp := doc [dTypeTree b.t, bFnTree b]

/-- The Core module. -/
def bCore (b : WatBody) : Silmaril.Wasm.Module :=
  { treeMod b.t b.C with
    funcs := [Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ (List.replicate b.nl (.num (.int b.t))) b.C] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
