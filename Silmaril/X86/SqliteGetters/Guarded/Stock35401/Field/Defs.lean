module

public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Defs

/-! # Normalized observations for single-field getters -/

@[expose] public section

namespace Silmaril.X86.SqliteGetters.Guarded.Stock35401

inductive FieldQuery where
  | stmtReadonly | stmtIsExplain | valueFromBind | valueNoChange

def FieldQuery.query : FieldQuery → Query
  | .stmtReadonly => .stmtReadonly
  | .stmtIsExplain => .stmtIsExplain
  | .valueFromBind => .valueFromBind
  | .valueNoChange => .valueNoChange

def FieldQuery.offset : FieldQuery → Nat
  | .stmtReadonly | .stmtIsExplain => Layout.stmtBitsOffset
  | .valueFromBind | .valueNoChange => Layout.flagsOffset

/-- The number of low bytes needed for the projection. -/
def FieldQuery.prefixBytes : FieldQuery → Nat
  | .valueNoChange => 2
  | _ => 1

def FieldQuery.readBytes (field : FieldQuery) : Compiler → Nat
  | .gcc => field.prefixBytes
  | .clang => 4

def FieldQuery.nullable : FieldQuery → Bool
  | .stmtReadonly | .stmtIsExplain => true
  | _ => false

/-- The execution premise covers just the bytes loaded by the selected body.
A null statement takes the branch without reading object memory. -/
def FieldQuery.Readable (field : FieldQuery) (cc : Compiler) (m : MState) (raw : BitVec 32) : Prop :=
  let arg := m.core.read .rdi
  let span := ReadSpan m.memory arg field.offset (field.readBytes cc) (raw.setWidth 64)
  if field.nullable then arg ≠ 0 → span else span

/-- The common observation is the zero-extended little-endian prefix used by
the instructions, or `none` on the null statement path. -/
def FieldQuery.observe (field : FieldQuery) (arg : Word) (raw : BitVec 32) : Option (BitVec 32) :=
  if field.nullable = true ∧ arg = 0 then none
  else some ((raw.setWidth (8 * field.prefixBytes)).setWidth 32)

/-- The machine projection on the normalized observation. The shift counts,
immediates and complemented zero test come from the instruction recipes. -/
def FieldQuery.result (field : FieldQuery) (observation : Option (BitVec 32)) : Word :=
  match field, observation with
  | .stmtReadonly, none => 1
  | _, none => 0
  | .stmtReadonly, some bits | .valueFromBind, some bits => (bits >>> 6 &&& 1).setWidth 64
  | .stmtIsExplain, some bits => (bits >>> 2 &&& 3).setWidth 64
  | .valueNoChange, some bits => if ~~~bits &&& 0x0401 = 0 then 1 else 0

/-- The bytes of each body are checked independently. Its execution has the
exact architectural trace and frame, and returns the projection of the
normalized observation from its own readable span. -/
def FieldQuery.Executes (field : FieldQuery) (cc : Compiler) (body : Body) : Prop :=
  ∀ {bias m exit raw}, Mapped body bias m → PureLeaf.CallReady m exit →
    field.Readable cc m raw →
    Observes body bias m exit (field.result (field.observe (m.core.read .rdi) raw))
      (field.query.trace cc m raw) field.query.maxReads field.query.maxSteps (field.query.clobbersRCX cc)

end Silmaril.X86.SqliteGetters.Guarded.Stock35401
