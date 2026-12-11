module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitness.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Defs

@[expose] public section

/-! # Two ordered definition sections

The lists are independent. Neither section requires the other to be present.
There are no references, imports, exports, or other sections. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations

open Param

/-- Mutability and exact initializer bits. -/
structure Cell where
  isMut : Bool
  bits : BitVec 32

def Cell.global (g : Cell) : Wasm.Global :=
  ⟨⟨if g.isMut then .var else .const, .num (.int .i32)⟩, [.intConst .i32 g.bits]⟩

def core (ms : List Wasm.MemoryType) (gs : List Cell) : Wasm.Module :=
  { memories := ms, globals := gs.map Cell.global }

/-- Global number and independent parser locations. -/
structure Site where
  key : Cell × Nat
  decl : Loc := .dummy
  name : Loc := .dummy
  outer : Loc := .dummy
  op : Loc := .dummy
  inner : Loc := .dummy

def Site.field (s : Site) : Located (ModuleField Loc) :=
  ⟨.global ⟨Convert.globalName s.key.2, s.name⟩ s.key.1.isMut (some .i32)
    (intLitAt s.key.1.bits s.outer s.op s.inner) [], s.decl⟩

def ast (ms : List Wasm.MemoryType) (gs : List Cell) : Module Loc :=
  MemPrefix.fields ms 0 ++ gs.zipIdx.map (fun x => Site.field { key := x })

def symbolic (g : Cell) (name : Option String) : Target.Text.ModuleField :=
  .global name ⟨g.isMut, .i32⟩ [.const (.i32 (Literal.intSpelling g.bits))] []

def lowered (ms : List Wasm.MemoryType) (gs : List Cell) : Target.Text.Module :=
  { fields := ms.zipIdx.map (fun x => MemGlobal.memory (MemPrefix.named x)) ++
      gs.zipIdx.map (fun x => symbolic x.1 (some (Convert.globalName x.2))) }

/-- Effect of a run of constant globals on either lowering pass. -/
def advance (ss : List Site) (st : Lower.FieldState) (C : Lower.FieldCtx) : Lower.FieldState :=
  let rows := ss.map fun s => (Convert.globalName s.key.2, s.key.1.isMut, ValType.i32)
  { st with
    env := { st.env with globals := st.env.globals ++ rows }
    defined := st.defined ++ rows.map (·, C.path)
    out := st.out ++ ss.map fun s => symbolic s.key.1 (some (Convert.globalName s.key.2))
    prov := st.prov ++ ss.map fun _ => .leaf C.run }

/-- No field refers to another, so even anonymous bindings suffice at resolution. -/
def text (ms : List MemGlobal.Row) (gs : List (Option String × Cell)) : Target.Text.Module :=
  { fields := ms.map MemGlobal.memory ++ gs.map (fun x => symbolic x.2 x.1) }

open Silmaril.Wasm.Binaryen.Exe

def Cell.bytes (g : Cell) : List UInt8 :=
  [0x7f, if g.isMut then 1 else 0, 0x41] ++ encS g.bits.toInt ++ [0x0b]

def body {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  encU xs.length ++ xs.flatMap f

/-- Exact u32 checks for the entry counts and the two section payloads. -/
def Fits (ms : List Wasm.MemoryType) (gs : List Cell) : Prop :=
  ms.length < 2^32 ∧ gs.length < 2^32 ∧
  (body MemPlain.memBytes ms).length < 2^32 ∧ (body Cell.bytes gs).length < 2^32

def frame (id : UInt8) (n : Nat) (bs : List UInt8) : List UInt8 :=
  if n = 0 then [] else [id] ++ encU bs.length ++ bs

def bytes (ms : List Wasm.MemoryType) (gs : List Cell) : List UInt8 :=
  header ++ frame 5 ms.length (body MemPlain.memBytes ms) ++ frame 6 gs.length (body Cell.bytes gs)

end Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
