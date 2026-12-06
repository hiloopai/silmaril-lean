module

public import Silmaril.Wasm.Wax.Full.Elab.GC.Types.Defs

@[expose] public section

/-! # Laws of reference subtyping

The relations of `Elab.GC.Types` are reflexive for every table, and nullability only
widens: these are the facts the gc lane relies on when it accepts a value at its own
type, or a non-null value where a nullable one is expected. The abstract part of the
hierarchy (no declared types involved) is transitive, checked case by case.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.GC.TypeTable

theorem equiv_refl (T : TypeTable) (a : String) : T.equiv a a = true := by
  simp [equiv, equivN]

theorem declSub_refl (T : TypeTable) (a : String) : T.declSub a a = true := by
  simp [declSub, declSub.go, equiv_refl]

theorem heapSub_refl (T : TypeTable) (h : HeapType) : T.heapSub h h = true := by
  cases h <;> simp [heapSub, declSub_refl, equiv_refl]

theorem refSub_refl (T : TypeTable) (r : RefType) : T.refSub r r = true := by
  simp [refSub, heapSub_refl]

theorem valSub_refl (T : TypeTable) (t : ValType) : T.valSub t t = true := by
  cases t <;> simp [valSub, refSub_refl]

/-- A non-null reference is a nullable one. -/
theorem refSub_nullable (T : TypeTable) (h : HeapType) (n : Bool) :
    T.refSub ⟨n, h⟩ ⟨true, h⟩ = true := by
  simp [refSub, heapSub_refl]

/-- A nullable reference is never a non-null one. -/
theorem refSub_null_nonNull (T : TypeTable) (h h' : HeapType) :
    T.refSub ⟨true, h⟩ ⟨false, h'⟩ = false := by
  simp [refSub]

/-- `exact x` is below `x`. -/
theorem heapSub_exact (T : TypeTable) (x : Ident) : T.heapSub (.exact x) (.type_ x) = true := by
  simp [heapSub, declSub_refl]

/-- Whether a heap type names no declared type. -/
def abstractHeap : HeapType → Bool
  | .type_ _ | .exact _ => false
  | _ => true

/-! ### Struct literal type resolution (`structName?`)

The order `construct?` resolves a literal's type in, shared with the `before_hole` position:
the written name, then the unique field set, then the expected type. -/

/-- `structName?` is the expression `construct?` used before it was factored out. -/
theorem structName?_eq (T : TypeTable) (w : Option Ident) (fs : List String) (loc : Loc)
    (e : Option Ident) :
    T.structName? w fs loc e =
      (w <|> (T.structByFields fs).map (⟨·, loc⟩ : String → Ident) <|> e) := rfl

/-- A written name wins over the field set and the expected type. -/
theorem structName?_written (T : TypeTable) (w : Ident) (fs : List String) (loc : Loc)
    (e : Option Ident) : T.structName? (some w) fs loc e = some w := rfl

/-- Unwritten, a unique field set wins over the expected type, at the literal's location. -/
theorem structName?_fields (T : TypeTable) (fs : List String) (loc : Loc) (e : Option Ident)
    (n : String) (h : T.structByFields fs = some n) : T.structName? none fs loc e = some ⟨n, loc⟩ := by
  simp [structName?, h]

/-- Unwritten, with an ambiguous or unknown field set, the expected type decides. -/
theorem structName?_expected (T : TypeTable) (fs : List String) (loc : Loc) (e : Option Ident)
    (h : T.structByFields fs = none) : T.structName? none fs loc e = e := by
  simp [structName?, h]

/-- On abstract heap types the relation is transitive, for every table. -/
theorem heapSub_trans_abstract (T : TypeTable) (a b c : HeapType)
    (ha : abstractHeap a) (hb : abstractHeap b) (hc : abstractHeap c)
    (h₁ : T.heapSub a b) (h₂ : T.heapSub b c) : T.heapSub a c := by
  cases a <;> cases b <;> cases c <;> simp_all [abstractHeap, heapSub]

/-! ### Continuation types (the facts the handlers lane relies on without the table) -/

theorem heapSub_cont (T : TypeTable) (k : Ident) (h : T.isKind .cont k.desc) :
    T.heapSub (.type_ k) .cont = true := by
  simp [heapSub, h]

theorem heapSub_noCont (T : TypeTable) (k : Ident) (h : T.isKind .cont k.desc) :
    T.heapSub .noCont (.type_ k) = true := by
  simp [heapSub, h]

/-- A continuation type is below no abstract heap type other than `cont`. -/
theorem heapSub_cont_abstract (T : TypeTable) (k : Ident) (h : T.isKind .cont k.desc)
    (a : HeapType) (ha : abstractHeap a) (hne : a ≠ .cont) : T.heapSub (.type_ k) a = false := by
  cases a <;> simp_all [abstractHeap, heapSub, isKind]

end Silmaril.Wasm.Wax.Full.Elab.GC.TypeTable
