module

public import Silmaril.Wasm.Validation.Intrinsic.Defs

/-! Numeric function signatures and builders for the existing intrinsic Core terms.
Stacks are bottom first. These helpers use only defaultable, already initialized locals. -/

@[expose] public section

namespace Silmaril.Wasm.Validation.Intrinsic.Numeric

def types (ts : List NumType) : Ty (.list .val) := Ty.ofList (ts.map Ty.num)

abbrev stack (ts : List NumType) := (types ts).toList

structure Signature where
  params : List NumType
  results : List NumType
  deriving DecidableEq

def Signature.group (s : Signature) : RecType :=
  ⟨[⟨true, [], .func ⟨s.params.map ValType.num, s.results.map ValType.num⟩⟩]⟩

def Signature.closed (s : Signature) : DefType :=
  .defn (.group (.cons (.sub true .nil (.func (types s.params) (types s.results))) .nil)) 0

theorem types_subst (ts : List NumType) (σ : Subst) : (types ts).subst σ = types ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (Ty.cons (.num t)) ih

theorem Signature.expands (s : Signature) :
    Expand s.closed (.func (types s.params) (types s.results)) := by
  apply Expand.iff.mpr
  simp [closed, DefType.expand?, unrolldt, unrollrt, Ty.subst, types_subst, Ty.subs, Ty.body]

def Signature.callee (s : Signature) {C : Context} (r : Ref .func C.funcs s.closed) :
    FunctionRef C (types s.params) (types s.results) := ⟨s.closed, r, s.expands⟩

/-- Appending entries preserves an existing index. Inserting entries before it does not. -/
def extend {kind α} {xs : List α} {v : α} (r : Ref kind xs v) (ys : List α) :
    Ref kind (xs ++ ys) v :=
  ⟨r.index, by
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp r.resolves
    rw [List.getElem?_append_left bound]
    exact r.resolves⟩

/-- Prepending entries (including a new label) shifts the index. No modular wraparound. -/
def shift {kind α} {xs : List α} {v : α} (r : Ref kind xs v) (ys : List α)
    (bound : ys.length + r.index.toNat < 2 ^ 32) : Ref kind (ys ++ xs) v :=
  ⟨⟨⟨ys.length + r.index.toNat, bound⟩⟩, by
    change (ys ++ xs)[ys.length + r.index.toNat]? = some v
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact r.resolves⟩

abbrev Code (C : Context) (input output : List CValType) :=
  Body C (.plain input output)

abbrev Local (C : Context) (t : NumType) := LocalRef C ⟨.set, .num t⟩

/-- Forget the redundant initialization effect of writing an already set local. -/
def write {C t} (r : Local C t) : Code C [.num t] [] :=
  .sub (.single (.localSet r)) ⟨.cons .num .nil, .nil, by simp⟩
    ⟨by simpa [ResultOk] using (TyOk.num (Δ := C.toTypeCtx) t), by simp [ResultOk], by simp⟩

def localTypes (ts : List NumType) : List LocalType := ts.map fun t => ⟨.set, .num t⟩

theorem localsOk (C : Context) (ts : List NumType) :
    List.Forall₂ (LocalOk C) (ts.map ValType.num) (localTypes ts) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (.set (.num t) trivial) ih

def Signature.scope (s : Signature) (C : Context) (locals : List NumType) :=
  C.funcBody (stack s.params) (stack s.results) (localTypes locals)

/-- The type slot is distinct from the function index. Several functions can share a slot. -/
structure Slot (table : List Signature) where
  sig : Signature
  ref : Ref .type_ (table.map Signature.closed) sig.closed

structure Incoming (table : List Signature) where
  provider : String
  name : String
  slot : Slot table

structure Outgoing where
  name : String
  index : FuncIdx
  sig : Signature

/-- Freeze declarations before checking bodies. Only function imports and exports here. -/
structure Header where
  table : List Signature
  imports : List (Incoming table)
  defs : List (Slot table)
  exports : List Outgoing

def Header.sections (h : Header) : ModuleSections where
  types := h.table.map Signature.group
  imports := h.imports.map fun i => ⟨i.provider, i.name, .func i.slot.ref.index⟩
  exports := h.exports.map fun e => ⟨e.name, .func e.index⟩

def Header.interface (h : Header) : CModuleType :=
  ⟨h.imports.map fun i => .func i.slot.sig.closed, h.exports.map fun e => .func e.sig.closed⟩

def assigned {table} (slots : List (Slot table)) := slots.map fun d => d.sig.closed

def Header.base (h : Header) : Context :=
  sectionBaseContext h.sections (h.table.map Signature.closed) h.interface.imports (assigned h.defs)

def Header.context (h : Header) := sectionContext h.sections h.base h.interface.imports [] [] [] []

structure Ready (h : Header) : Prop where
  types : TypesOk {} h.sections.types (h.table.map Signature.closed)
  imports : List.Forall₂ (ImportOk { types := h.table.map Signature.closed })
    h.sections.imports h.interface.imports
  exports : List.Forall₂ (ExportOk h.context) h.sections.exports h.interface.exports
  distinct : (h.sections.exports.map Export.name).Nodup

def Header.function (h : Header) (d : Slot h.table) (locals : List NumType)
    (body : Code (d.sig.scope h.context locals) [] (stack d.sig.results)) :
    Function h.context d.sig.closed :=
  ⟨d.ref.index, d.ref.resolves, _, _, d.sig.expands, locals.map ValType.num, localTypes locals,
    localsOk _ _, body⟩

def Header.finish (h : Header) (ok : Ready h) (fs : Functions h.context (assigned h.defs)) :
    Module h.interface where
  sections := h.sections
  definedTypes := h.table.map Signature.closed
  definedTags := []
  definedGlobals := []
  definedTables := []
  definedFuncs := assigned h.defs
  elementTypes := []
  baseContext := h.base
  context := h.context
  typesValid := ok.types
  importsValid := ok.imports
  baseContextEq := rfl
  contextEq := rfl
  tagsValid := .nil
  globalsValid := .nil
  memoriesValid := by simp [Header.sections]
  tablesValid := .nil
  funcs := fs
  dataValid := by simp [Header.sections]
  elemsValid := .nil
  startValid := by simp [Header.sections]
  exportsValid := ok.exports
  exportsDisjoint := ok.distinct

end Silmaril.Wasm.Validation.Intrinsic.Numeric
