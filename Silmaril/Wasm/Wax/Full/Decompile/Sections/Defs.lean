module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs
public import Mathlib.Data.List.Forall2

@[expose] public section

/-! # Section contracts for production Core → Wax conversion

`Fields` specifies the exact output, including generated names, attributes and locations.
`Admissible` describes the domain without constructing a module of Wax fields. The only
conversion obligation there is local to each recovered expression tree. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections

open ExportOrder

/-- Module-wide conditions. Validation includes the typing of the start function.
The additional test excludes imported starts, which have no start attribute. -/
def Layout (m : Wasm.Module) : Prop :=
  Validation.ModuleValid m ∧ ExportsInFieldOrder m ∧
  (∀ s, m.start = some s → nfi m ≤ s.toNat) ∧
  m.tables = [] ∧ m.data = [] ∧ m.elems = [] ∧ m.tags = []

/-- Thread the function/global counters through each import, in source order. -/
inductive Imports (m : Wasm.Module) :
    Nat × Nat → List Wasm.Import → Module Loc → Prop where
  | nil {c} : Imports m c [] []
  | cons {c im f c' ims fs} :
      Convert.importField m c im = .ok (f, c') →
      Imports m c' ims fs → Imports m c (im :: ims) (f :: fs)

/-- Exact field correspondence. Flattening witnesses that zipping loses no functions.
The memory section is total, even for memory64. -/
def Fields (m : Wasm.Module) (d : Module Loc) : Prop :=
  Layout m ∧ ∃ bodies,
    Stack.foldModule? m = some bodies ∧
    bodies.map Fold.flattenList = m.funcs.map Wasm.Func.body ∧
    ∃ types imports globals funcs,
    List.Forall₂ (fun x f => Convert.typeField x.2 x.1 = .ok f) m.types.zipIdx types ∧
    Imports m (0, 0) m.imports imports ∧
    List.Forall₂ (fun x f => Convert.globalField m (ngi m + x.2) x.1 = .ok f)
      m.globals.zipIdx globals ∧
    List.Forall₂ (fun x f => Convert.funcField m (nfi m + x.2) x.1.1 x.1.2 = .ok f)
      (m.funcs.zip bodies).zipIdx funcs ∧
    d = types ++ imports ++
      m.memories.zipIdx.map (fun x => Convert.memField m x.2 x.1) ++ globals ++ funcs

def Numeric : Wasm.ValType → Prop
  | .num _ => True
  | _ => False

def Signature (ft : Wasm.FuncType) : Prop :=
  (∀ t ∈ ft.params, Numeric t) ∧ ∀ t ∈ ft.results, Numeric t

def TypeGroup : Wasm.RecType → Prop
  | ⟨[⟨true, [], .func ft⟩]⟩ => Signature ft
  | _ => False

def Importable (m : Wasm.Module) (im : Wasm.Import) : Prop :=
  match im.type with
  | .func t => (Convert.funcTypeAt m.typeDefinitions t.toNat).isSome
  | .global gt => Numeric gt.value
  | .memory _ => (Convert.memoryImports m).length = 1 ∧ m.memories = []
  | _ => False

def Initializer : Wasm.Expr → Prop
  | [.intConst ..] | [.floatConst ..] | [.globalGet _] => True
  | _ => False

def FunctionDecl (m : Wasm.Module) (f : Wasm.Func) : Prop :=
  (∃ ft, Convert.funcTypeAt m.typeDefinitions f.type.toNat = some ft ∧ Signature ft) ∧
  ∀ t ∈ f.locals, Numeric t

def Body (m : Wasm.Module) (ts : List Fold.Term) : Prop :=
  ∀ t ∈ ts, ∃ c, Convert.term m.typeDefinitions 1 t = .ok c

/-- The body obligation is pointwise, at function label depth one, with the module's
type definitions. Validation guarantees recovery, so the universal quantifier over
recovered bodies cannot hold vacuously because of a failed fold. -/
def Admissible (m : Wasm.Module) : Prop :=
  Layout m ∧ (∀ r ∈ m.types, TypeGroup r) ∧ (∀ im ∈ m.imports, Importable m im) ∧
  (∀ g ∈ m.globals, Numeric g.type.value ∧ Initializer g.init) ∧
  (∀ f ∈ m.funcs, FunctionDecl m f) ∧
  ∀ bodies, Stack.foldModule? m = some bodies →
    ∀ ts ∈ bodies, Body m ts

end Silmaril.Wasm.Wax.Full.Decompile.Sections
