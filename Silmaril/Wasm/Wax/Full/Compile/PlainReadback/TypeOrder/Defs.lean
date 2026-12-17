module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Defs
public import Silmaril.Wasm.Execution.Core.Instantiation

@[expose] public section

/-! # Changing the order of implicit function types

The WAT reader collects signatures in field order. Wax resolves function declarations
before bodies and tags. Compare the two Core trees by pairing singleton final function
types by signature. The explicit prefix, when present, uses the same shape. A signature cannot
refer to a type index, even through a reference parameter or result. Other Core sections
may use type indices. The traversal below changes only the type index space.

This is a structural comparison. No production entry point calls this code.
-/

namespace Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder

open Silmaril.Wasm.Text.Core Validation

/-- Non-recursive signatures, including numeric, vector and abstract reference types. -/
def Closed (f : Wasm.FuncType) : Prop := (liftRec (funcRec f)).Closed

/-- Two allocations of the same distinct implicit signatures. -/
structure Tables (a b : List Wasm.FuncType) : Prop where
  unique : a.Nodup
  perm : a.Perm b
  closed : ∀ f ∈ a, Closed f
  bound : a.length ≤ 2 ^ 32

/-- Index of a signature in an allocation. Used only with membership and a size bound. -/
def slot (a : List Wasm.FuncType) (f : Wasm.FuncType) : TypeIdx := mkIdx (a.idxOf f)

/-- Map each allocated slot to the slot of that signature. Out-of-range uses stay
out of range, so the comparison cannot make a dangling index refer to a definition. -/
def move (a b : List Wasm.FuncType) (i : TypeIdx) : TypeIdx :=
  match a[i.toNat]? with
  | some f => slot b f
  | none => i

namespace Rename

variable (ρ : TypeIdx → TypeIdx)

def heap : Wasm.HeapType → Wasm.HeapType
  | .typeIdx i => .typeIdx (ρ i)
  | .abstract a => .abstract a

def ref (r : Wasm.RefType) : Wasm.RefType := ⟨r.nullable, heap ρ r.heap⟩

def val : Wasm.ValType → Wasm.ValType
  | .ref r => .ref (ref ρ r)
  | t => t

def block : BlockType → BlockType
  | .empty => .empty
  | .value t => .value (val ρ t)
  | .typeIdx i => .typeIdx (ρ i)

def instr : Wasm.Instr → Wasm.Instr
  | .select ts => .select (ts.map (List.map (val ρ)))
  | .block t xs => .block (block ρ t) (xs.map instr)
  | .loop t xs => .loop (block ρ t) (xs.map instr)
  | .if_ t xs ys => .if_ (block ρ t) (xs.map instr) (ys.map instr)
  | .tryTable t cs xs => .tryTable (block ρ t) cs (xs.map instr)
  | .brOnCast l s t => .brOnCast l (ref ρ s) (ref ρ t)
  | .brOnCastFail l s t => .brOnCastFail l (ref ρ s) (ref ρ t)
  | .callRef i => .callRef (ρ i)
  | .callIndirect x i => .callIndirect x (ρ i)
  | .returnCallRef i => .returnCallRef (ρ i)
  | .returnCallIndirect x i => .returnCallIndirect x (ρ i)
  | .refNull h => .refNull (heap ρ h)
  | .refTest r => .refTest (ref ρ r)
  | .refCast r => .refCast (ref ρ r)
  | .structNew i => .structNew (ρ i)
  | .structNewDefault i => .structNewDefault (ρ i)
  | .structGet s i x => .structGet s (ρ i) x
  | .structSet i x => .structSet (ρ i) x
  | .arrayNew i => .arrayNew (ρ i)
  | .arrayNewDefault i => .arrayNewDefault (ρ i)
  | .arrayNewFixed i n => .arrayNewFixed (ρ i) n
  | .arrayNewData i x => .arrayNewData (ρ i) x
  | .arrayNewElem i x => .arrayNewElem (ρ i) x
  | .arrayGet s i => .arrayGet s (ρ i)
  | .arraySet i => .arraySet (ρ i)
  | .arrayFill i => .arrayFill (ρ i)
  | .arrayCopy i j => .arrayCopy (ρ i) (ρ j)
  | .arrayInitData i x => .arrayInitData (ρ i) x
  | .arrayInitElem i x => .arrayInitElem (ρ i) x
  | i => i

def globalType (g : GlobalType) : GlobalType := ⟨g.mutability, val ρ g.value⟩

def tableType (t : TableType) : TableType := { t with element := ref ρ t.element }

def external : ExternType → ExternType
  | .func i => .func (ρ i)
  | .tag i => .tag (ρ i)
  | .global g => .global (globalType ρ g)
  | .table t => .table (tableType ρ t)
  | .memory m => .memory m

def elemMode : Wasm.ElemMode → Wasm.ElemMode
  | .active t xs => .active t (xs.map (instr ρ))
  | m => m

def dataMode : Wasm.DataMode → Wasm.DataMode
  | .active t xs => .active t (xs.map (instr ρ))
  | .passive => .passive

/-- Rewrite all uses while installing the destination type section. -/
def uses (types : List Wasm.RecType) (m : Wasm.Module) : Wasm.Module :=
  { types
    imports := m.imports.map fun i => { i with type := external ρ i.type }
    tags := m.tags.map ρ
    globals := m.globals.map fun g => ⟨globalType ρ g.type, g.init.map (instr ρ)⟩
    memories := m.memories
    tables := m.tables.map fun t => ⟨tableType ρ t.type, t.init.map (instr ρ)⟩
    funcs := m.funcs.map fun f => ⟨ρ f.type, f.locals.map (val ρ), f.body.map (instr ρ)⟩
    data := m.data.map fun d => ⟨d.bytes, dataMode ρ d.mode⟩
    elems := m.elems.map fun e => ⟨ref ρ e.type, e.init.map (List.map (instr ρ)), elemMode ρ e.mode⟩
    start := m.start
    exports := m.exports }

end Rename

def reorder (a b : List Wasm.FuncType) : Wasm.Module → Wasm.Module :=
  Rename.uses (move a b) (b.map funcRec)

namespace Explicit

/-! A common prefix of distinct, final singleton function definitions. The reader
filters out uses covered by the explicit context. The resolver starts with their
indices in its reuse map, but its output array contains only *new* signatures. -/

/-- The reader's implicit suffix after elaborating the explicit fields. -/
def extra (pre xs : List Wasm.FuncType) : List Wasm.FuncType :=
  implicitTypes (pre.map fun f => some (funcRec f, 0)) xs

def table (pre xs : List Wasm.FuncType) := pre ++ extra pre xs

/-- Initialize the production interner with every prefix slot eligible for reuse. -/
def seed (pre : List Wasm.FuncType) : Resolve.TypeUses :=
  Resolve.TypeUses.ofTypes pre.length ((pre.map Bridge.toTargetFunc).zipIdx.map Prod.swap)

/-- Predicted final resolver state, computed from the reader's allocation rule. -/
def result (pre xs : List Wasm.FuncType) : Resolve.TypeUses :=
  let a := table pre xs
  ⟨a.length, (a.map Bridge.toTargetFunc).zipIdx, ((extra pre xs).map Bridge.toTargetFunc).toArray⟩

end Explicit

/-! # Implicit signatures in interleaved tag and function fields

A field records its name, signature and, for functions, the uses contributed by
its body. The WAT side supplies Core instructions in textual numbering. The binary
side supplies target instructions in resolver numbering. Within the section comparison,
body translation is checked locally. Both signature tables and all declaration indices are
computed independently, including shared signatures and repeated uses.
-/
structure Function where
  signature : Wasm.FuncType
  uses : List Wasm.FuncType := []
  locals : List Wasm.ValType := []
  body : Wasm.Expr := []
  code : List Target.BInstr := []

inductive Field where
  | tag (name : Option String) (signature : Wasm.FuncType)
  | func (name : Option String) (fn : Function)

def functions (fs : List Field) : List Function :=
  fs.filterMap fun | .func _ fn => some fn | _ => none

def tags (fs : List Field) : List Wasm.FuncType :=
  fs.filterMap fun | .tag _ t => some t | _ => none

def Field.uses : Field → List Wasm.FuncType
  | .tag _ t => [t]
  | .func _ fn => fn.signature :: fn.uses

def textOrder (fs : List Field) := implicitTypes [] (fs.flatMap Field.uses)

def binaryOrder (fs : List Field) :=
  implicitTypes [] ((functions fs).map Function.signature ++
    (functions fs).flatMap Function.uses ++ tags fs)

def Function.core (a : List Wasm.FuncType) (fn : Function) : Wasm.Func :=
  ⟨slot a fn.signature, fn.locals, fn.body⟩

def Field.out (a : List Wasm.FuncType) : Field → FieldOut
  | .tag n t => ([.tag (slot a t)], {tags := [n]}, [t])
  | .func n f => ([.func (f.core a)], {funcs := [n]}, f.signature :: f.uses)

def outputs (fs : List Field) := fs.map (Field.out (textOrder fs))

def entry (f : Wasm.FuncType) : Target.BRecType :=
  #[(none, { typ := .func (Bridge.toTargetFunc f), supertype := none, final := true })]

/-- The type, function and tag sections use first occurrence in resolver order.
Only the body instructions are supplied separately. -/
def payload (fs : List Field) : Target.Module :=
  let b := binaryOrder fs
  let ρ := move (textOrder fs) b
  { types := b.map entry
    functions := (functions fs).map fun fn => b.idxOf fn.signature
    tags := (tags fs).map b.idxOf
    code := (functions fs).map fun fn =>
      ⟨fn.locals.map (fun v => Bridge.toTargetVal (Rename.val ρ v)), fn.code⟩ }

/-- A local comparison per function, with all typed operands relocated. -/
def Bodies (fs : List Field) : Prop :=
  ∀ fn ∈ functions fs, Bridge.toTargetInstrs
    (fn.body.map (Rename.instr (move (textOrder fs) (binaryOrder fs)))) = .ok fn.code

structure Domain (fs : List Field) : Prop where
  closed : ∀ t ∈ fs.flatMap Field.uses, Closed t
  bound : (textOrder fs).length ≤ 2 ^ 32
  bodies : Bodies fs

/-- The exact emitted string and the projection of the actual resolver output
are related by the indicated allocation change. Includes both table identities. -/
def Readback (opts : Options) (src : ByteArray) (fs : List Field) : Prop :=
  ∃ p t o s m m', frontEnd opts src = .ok p ∧
    Lower.lowerModule p (Pipeline.moduleOptions opts) = .ok t ∧
    Resolve.module_ (Pipeline.resolveOptions opts) t = .ok o ∧
    Pipeline.compileWat opts .plain src = .ok s ∧ CoreWat.textCore s = some m ∧
    Encodes s m ∧ Bridge.toCoreModule o.payload = .ok (m', {}) ∧
    Tables (textOrder fs) (binaryOrder fs) ∧ m = assemble (outputs fs) ∧
    m.types = (textOrder fs).map funcRec ∧
    reorder (textOrder fs) (binaryOrder fs) m = m' ∧
    reorder (binaryOrder fs) (textOrder fs) m' = m

end Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder
