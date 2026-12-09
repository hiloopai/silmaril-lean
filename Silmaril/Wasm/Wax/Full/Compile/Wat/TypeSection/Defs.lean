module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Aliases.Defs

@[expose] public section

/-! # Wax full lowering, portable WAT, F1: the type section in binary index order

A type use written inline, `(param …) (result …)` with no `(type x)`, names a function
type of that shape; when no defined type has it, the encoder interns a fresh one after the
explicit types. **Readers number those implicit types differently:**
- the reference compiler and `Resolve.module_` intern them in resolver order: imports,
  then function declarations, bodies and the other fields, with **tags last**;
- a WAT reader such as `wasm-tools` interns them in **text order**.

So a module whose WAT declares a tag before its functions (upstream prints fields in
source order) reads back with a permuted type section. Upstream's `--desugar` output has
this defect: 10 corpus cases record it as a WAT limit (F1 of the conformance inventory).

`hoist` rewrites the module:
1. value-type aliases are expanded (`Aliases.expand`, as plain rendering does anyway), so
   every spelling below is final;
2. the type section comes first, in binary index order: every explicit `(type …)`/`(rec …)`
   field in source order, then one unnamed `(type (func …))` per implicit type, read from
   the resolver's own type section; every other field follows, in order;
3. an inline use is **pinned** with an explicit `(type x)`, the resolver's index, when a
   reader would resolve it elsewhere (`Pins`).

**The reader model behind the pins.** A reader is assumed to resolve an inline use to the
first defined function type *spelled* like it (parameter names aside), or to append a new
type when there is none. `wasm-tools` 1.262 compares spellings: `(ref 0)` does not match
`(ref $point)`, even for the same type. The resolver compares resolved signatures, so it
can pick a type that the reader does not. `hoist` pins every use where the first
same-spelled defined type is not the resolver's index. A type reference in an added type is
spelled `$name` when the type has a name, as the lowering spells inline uses, so the
lowering's own uses need no pin.

**What is and is not established.** By `#guard` (`Wat.TypeSectionTests`), `Resolve.module_`
gives the same bytes before and after `hoist` on its fixtures. Those fixtures include
adversarial spellings: mixed numeric and named references to one type, duplicate explicit
signatures, a recursion-group member of the same shape, and numeric block and
`call_indirect` signatures. Reassembly under a reader is **external evidence only**:
- `modules.py` item 14 reads those fixtures back with the pinned `wasm-tools`;
- the conformance harness and `sweep.py` cover the corpus.

There is no proof that `hoist` preserves every index for every module or reader. The reader
model is an assumption checked on those cases. A reader that matched more loosely than by
spelling would need no pins. Like `Resolve.explicitTypes` (and the GC text format's
abbreviation rule), the model matches only types alone in their recursion group, final and
without a supertype, so a same-shaped recursion-group member never causes a pin.

`hoist` runs `Resolve.module_`. So it fails, and portable WAT is refused, for a module
that the resolver rejects even though upstream's plain printer would print it.
`Wat.renderModule .plain` alone remains upstream's output.
-/

namespace Silmaril.Wasm.Wax.Full.Wat.TypeSection

open Target Target.Text

/-- A type index as the lowering spells it: by name when the type has one. -/
def idx (names : List (Nat × String)) (i : Nat) : TIdx :=
  match names.lookup i with
  | some n => .id n
  | none => .num i

def heapType (names : List (Nat × String)) : Target.HeapType Nat → Target.HeapType TIdx
  | .func => .func | .noFunc => .noFunc | .exn => .exn | .noExn => .noExn
  | .cont => .cont | .noCont => .noCont | .extern => .extern | .noExtern => .noExtern
  | .any => .any | .eq => .eq | .i31 => .i31 | .struct => .struct | .array => .array
  | .none => .none
  | .type i => .type (idx names i)
  | .exact i => .exact (idx names i)

def valType (names : List (Nat × String)) : BValType → TValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | .v128 => .v128
  | .ref r => .ref ⟨r.nullable, heapType names r.typ⟩
  | .alias a => nomatch a

/-- A binary function type as a text one, without parameter names. -/
def funcType (names : List (Nat × String)) (f : BFuncType) : TFuncType :=
  ⟨f.params.map fun (_, t) => (none, valType names t), f.results.map (valType names)⟩

/-- The number of type definitions written in the module: one per `(type …)`/`(rec …)`
field, as `Resolve.module_` counts them. -/
def explicitCount (m : Text.Module) : Nat :=
  (m.fields.filter fun f => f matches .types _).length

/-- The implicit function types of the module, in the binary's numbering, and the names
of the defined types. -/
def implicitTypes (ro : Resolve.Options) (m : Text.Module) :
    Except String (List BFuncType × List (Nat × String)) := do
  let out ← Resolve.module_ ro m
  let fs ← (out.payload.types.drop (explicitCount m)).mapM fun r =>
    match r.toList with
    | [(_, { typ := .func f, supertype := none, final := true, .. })] => pure f
    | _ => throw "an implicit type is not a final function type in its own group"
  pure (fs, out.metadata.names.types)

/-! ## Pinning type uses

A reader resolves an inline use (no `(type x)`) to the **first defined function type
spelled the same way**, parameter names aside, and appends a new type when there is none.
The resolver instead compares the *resolved* signatures. The two disagree when a use
spells a type reference differently from the defined type it resolves to: `(ref 0)`
against `(ref $t)` for the same type, for instance. `pin` gives such a use an explicit
`(type x)`, the resolver's index, which a reader takes as written; it leaves every other
use as it is. -/

/-- A signature as a reader compares it: parameter names dropped. -/
def shape (f : TFuncType) : TFuncType := ⟨f.params.map fun (_, t) => (none, t), f.results⟩

structure Pins where
  env : Resolve.Env
  /-- The resolver's index of each signature: the first eligible explicit type, then the
  implicit ones. -/
  known : List (BFuncType × Nat)
  /-- Every defined function type in the hoisted text that a reader can match an inline use
  against (alone in its recursion group, final, no supertype), in index order, as spelled. -/
  decls : List (Nat × TFuncType)
  names : List (Nat × String)

/-- An inline use, with `(type x)` added where a reader's first match would not be the
resolver's index. -/
def Pins.use (p : Pins) : TTypeUse → Except String TTypeUse
  | (none, s?) => do
    let s := s?.getD ⟨#[], #[]⟩
    let f ← Resolve.funcType p.env s
    match p.known.find? (·.1 == f) with
    | none => throw "an inline signature resolves to no type"
    | some (_, i) =>
      if (p.decls.find? (·.2 == shape s)).map (·.1) == some i then pure (none, s?)
      else pure (some (idx p.names i), s?)
  | tu => pure tu

/-- A block type: only a use that the resolver interns (`Resolve.normBlockType`) is pinned. -/
def Pins.blockType (p : Pins) (bt : Option (Target.BlockType Spelling.text)) :
    Except String (Option (Target.BlockType Spelling.text)) :=
  match Resolve.normBlockType bt with
  | some (.typeUse tu) => do
    let tu' ← p.use tu
    pure (if tu' == tu then bt else some (.typeUse tu'))
  | _ => pure bt

mutual

def Pins.instr (p : Pins) : TInstr → Except String TInstr
  | .block l bt b => do pure (.block l (← p.blockType bt) (← p.instrs b))
  | .loop l bt b => do pure (.loop l (← p.blockType bt) (← p.instrs b))
  | .if l bt t e => do pure (.if l (← p.blockType bt) (← p.instrs t) (← p.instrs e))
  | .tryTable l bt cs b => do pure (.tryTable l (← p.blockType bt) cs (← p.instrs b))
  | .try l bt b cs ca => do
    let ca ← match ca with
      | none => pure none
      | some c => some <$> p.instrs c
    pure (.try l (← p.blockType bt) (← p.instrs b) (← p.catches cs) ca)
  | .hinted h i => .hinted h <$> p.instr i
  | .callIndirect t tu => .callIndirect t <$> p.use tu
  | .returnCallIndirect t tu => .returnCallIndirect t <$> p.use tu
  | i => pure i

def Pins.instrs (p : Pins) : List TInstr → Except String (List TInstr)
  | [] => pure []
  | i :: is => do pure ((← p.instr i) :: (← p.instrs is))

def Pins.catches (p : Pins) : List (TIdx × List TInstr) → Except String (List (TIdx × List TInstr))
  | [] => pure []
  | (t, b) :: cs => do pure ((t, ← p.instrs b) :: (← p.catches cs))

end

def Pins.importDesc (p : Pins) : Text.ImportDesc → Except String Text.ImportDesc
  | .func e tu => .func e <$> p.use tu
  | .tag tu => .tag <$> p.use tu
  | d => pure d

def Pins.field (p : Pins) : ModuleField → Except String ModuleField
  | .func id tu locals body ex prio => do
    pure (.func id (← p.use tu) locals (← p.instrs body) ex prio)
  | .import_ m n id d ex => do pure (.import_ m n id (← p.importDesc d) ex)
  | .importGroup1 m items => do
    pure (.importGroup1 m (← items.mapM fun (n, id, d) => do pure (n, id, ← p.importDesc d)))
  | .importGroup2 m d items => do pure (.importGroup2 m (← p.importDesc d) items)
  | .tag id tu ex => do pure (.tag id (← p.use tu) ex)
  | f => pure f

/-- The module with its type section first, in binary index order (the explicit type
fields, then the implicit function types, then every other field), value-type aliases
expanded, and each inline use pinned where a reader would resolve it differently. -/
def hoist (ro : Resolve.Options) (m0 : Text.Module) : Except String Text.Module := do
  let m ← Aliases.expand m0
  let (implicit, names) ← implicitTypes ro m
  let env ← Resolve.spaces m.fields
  let (_, _, eligible) ← Resolve.explicitTypes env m.fields
  let base := env.types.size
  let known := (Resolve.TypeUses.ofTypes base eligible).known ++
    implicit.zipIdx.map fun (f, k) => (f, base + k)
  let typeFields := m.fields.filter (· matches .types _)
  -- A reader matches an inline use only against a type that forms its own recursion
  -- group, final and without a supertype: the eligibility rule of `Resolve.explicitTypes`.
  let explicitDecls := (typeFields.flatMap fun
    | .types r => r.toList.map fun (_, st) => (r.size == 1 && st.final && st.supertype.isNone, st)
    | _ => []).zipIdx.filterMap fun ((ok, st), k) =>
      match st.typ with
      | .func f => if ok then some (k, shape f) else none
      | _ => none
  let added := implicit.map (funcType names)
  let decls := explicitDecls ++ added.zipIdx.map fun (f, k) => (base + k, shape f)
  let p : Pins := { env, known, decls, names }
  let decl (f : TFuncType) : ModuleField :=
    .types #[(none, { typ := .func f, supertype := none, final := true })]
  let rest ← (m.fields.filter (!· matches .types _)).mapM p.field
  pure { m with fields := typeFields ++ added.map decl ++ rest }

end Silmaril.Wasm.Wax.Full.Wat.TypeSection
