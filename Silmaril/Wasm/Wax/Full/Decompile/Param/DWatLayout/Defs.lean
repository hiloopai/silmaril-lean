module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs

@[expose] public section

/-! # Wax's native `.plain` layout of the declared-local model: the text, by chunks

`dLowered f` is printed as:
* the type field's lines;
* the function head and its signature (`Wat.funcHeadLines`);
* the declared locals' items `(local $x_k T)`, **filled** into lines at depth `1`;
* one flat line per body instruction;
* `)`.

The filling (`Wat.fill`, margin `78`) breaks lines according to the widths of the local names.
So the text is stated for a **chunking** of the local items: `dWatText f chunks` puts each chunk
on one line, its items joined by single spaces. The layout theorem says the printer's output is
`dWatText f chunks` for some chunking of `dLocalItems f`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The declared locals' items `(local $x_k T)`, in order. -/
def dLocalItems (f : DFn) : List String :=
  (dLocals f).map fun (n, t) => Wat.paren ("local" :: Wat.optId n ++ [Wat.valType t])

/-- Flat words of a declared-local body instruction: `straightWords`, extended with
`local.set x`. -/
def dWords : Target.TInstr → List String
  | .localSet x => ["local.set", Wat.idx x]
  | i => straightWords i

/-- The type entry `$t_0 = (t, t) → t`. -/
def dTypeRec (t : Silmaril.Wasm.IntType) : Target.RecType Target.TIdx String :=
  #[(some "t_0",
    { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The function's type use: `$t_0`, with parameters `$x_0`, `$x_1`. -/
def dTypeUse (t : Silmaril.Wasm.IntType) : Target.TTypeUse :=
  (some (.id "t_0"), some { params := #[(some (Convert.localName 0), tval t),
    (some (Convert.localName 1), tval t)], results := #[tval t] })

/-- The function head's words. -/
def dHead : List String :=
  "func" :: Wat.optId (some "f_0") ++ Wat.exportToks ["run"] ++
    [Wat.paren ["type", Wat.idx (.id "t_0")]]

/-- All lines, for a chunking `chunks` of the local items. -/
def dWatLines (f : DFn) (chunks : List (List String)) : List Wat.Line :=
  Wat.recLines 0 (dTypeRec f.t) ++ Wat.funcHeadLines 0 dHead (Wat.sigItems (dTypeUse f.t)) ++
    chunks.map (fun c => (⟨1, " ".intercalate c⟩ : Wat.Line)) ++
    (dTcode f).map (fun ins => (⟨1, flatText (dWords ins)⟩ : Wat.Line)) ++ [⟨0, ")"⟩]

/-- The module text: every line followed by a newline, as `renderModule` joins them. -/
def dWatText (f : DFn) (chunks : List (List String)) : String :=
  String.join ((dWatLines f chunks).map fun l => l.render ++ "\n")

end Silmaril.Wasm.Wax.Full.Decompile.Param
