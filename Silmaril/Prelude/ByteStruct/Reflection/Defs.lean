module

public import Silmaril.Prelude.ByteStruct.Array.Defs
public import Silmaril.Prelude.PointerMeta.Full
public import Silmaril.Prelude.PointerMeta.Bytes
public import Silmaril.Prelude.LayoutTree.Normal.Evidence
import Silmaril.Prelude.LayoutTree.Thms
import Silmaril.Prelude.PointerMeta.ShapeThms

/-! Typed projections from the stored fields of a C record. -/

@[expose] public section
namespace Silmaril.ByteStruct

/-- One declaration, indexed by its position in the original record. -/
structure ReflectedField (T : Type) where
  name : String
  type : Type
  get : T → type

namespace ReflectedField

open ScalarABI (CScalar)
open LayoutTree (Tree)

variable {T : Type} {n : Nat}

abbrev structLike (ms : Fin n → ReflectedField T) : CReflect.StructLike T :=
  ⟨.ofFin n (fun i => (ms i).name) (fun i => (ms i).type)⟩

abbrev recordNames (ms : Fin n → ReflectedField T) (children : Fin n → LayoutTree.Names) :=
  LayoutTree.Names.fields n (fun i => (ms i).name) children

def group {A : Type} (abi : A) [ABI.Aligned abi CScalar]
    (ms : Fin n → ReflectedField T) (p : Bool) (tags : Fin n → CLayout.Ty CScalar)
    (children : Fin n → LayoutTree.Names) :
    CReflect.Group .struct (structLike ms).fields
      ((LayoutTree.resolve abi (.record .struct p n tags)).label (recordNames ms children)) where
  packed := p
  members i := .named (ms i).name ((LayoutTree.resolve abi (tags i)).label (children i))
  eq := by
    simp [LayoutTree.resolve, recordNames, Tree.label, CReflect.root]
    exact ⟨rfl, rfl⟩
  names _ := rfl

/-- Keep the runtime table flat while type-checking every slot against its own provider. -/
abbrev info (f : ReflectedField T) (x : HasPointerInfo f.type) : PointerMeta.Info := x.info

abbrev children (ms : Fin n → ReflectedField T) (xs : Fin n → PointerMeta.Info) :
    @PointerMeta.Children T ⟨.record T (structLike ms).fields⟩ :=
  @PointerMeta.Children.mk T ⟨.record T (structLike ms).fields⟩ (fun _ i => ⟨xs i⟩) .payloads

/-- Positive field evidence for the exact selected child. The first instance
allows a concrete carrier to acquire metadata after a record is declared. -/
class FreeSlot (U : Type) [c : PointerMeta.Child U] : Prop where
  eq : c.evidence.info = .free

instance {U : Type} : @FreeSlot U ⟨⟨.free⟩⟩ := @FreeSlot.mk U ⟨⟨.free⟩⟩ rfl

instance (priority := low) {U : Type} [c : PointerMeta.Child U] [@PointerFree U c.evidence] :
    FreeSlot U := ⟨@PointerFree.free U c.evidence inferInstance⟩

abbrev AllFree (xs : List PointerMeta.Info) : Prop :=
  ∀ i, xs.get i = .free

theorem nil_free : AllFree [] := fun i => Fin.elim0 i

theorem cons_free (f : ReflectedField T) (x : HasPointerInfo f.type) (xs : List PointerMeta.Info)
    (h : x.info = .free) (hs : AllFree xs) : AllFree (info f x :: xs) :=
  Fin.cases h hs

theorem freeOfChildren (T : Type) [CReflect.StructLike T] [c : PointerMeta.Children T]
    (h : c.policy = .payloads) (hc : ∀ v i, (c.child v i).info = .free) : PointerFree T :=
  PointerFree.ofFree T ((PointerMeta.grouped_payloads_free T h).2 hc)

/-- Product evidence for the source declaration, independent of any ABI or names. -/
class Product (U : Type) [CLayout.HasType U] : Prop where
  only : (CLayout.HasType.ty U).structOnly = true

instance {U : Type} {k : CScalar} : @Product U ⟨.leaf k⟩ := @Product.mk U ⟨.leaf k⟩ rfl

instance {U : Type} {k : CScalar} {size : Nat} : @Product U ⟨.array (.leaf k) size⟩ :=
  @Product.mk U ⟨.array (.leaf k) size⟩ rfl

instance [CLayout.HasType T] [Product T] : Product (Vector T n) :=
  ⟨Product.only (U := T)⟩

theorem products_cons (tag : CLayout.Ty CScalar) (ts : List (CLayout.Ty CScalar))
    (h : tag.structOnly = true) (hs : ts.all CLayout.Ty.structOnly = true) :
    (tag :: ts).all CLayout.Ty.structOnly = true := by simp [h, hs]

theorem products_record (p : Bool) (ts : List (CLayout.Ty CScalar))
    (h : ts.all CLayout.Ty.structOnly = true) :
    (CLayout.Ty.record .struct p ts.length ts.get).structOnly = true :=
  decide_eq_true fun i => (List.all_eq_true.mp h) _ (List.get_mem ts i)

open CReflect

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

/-- Test the original declarations once, without normalizing a named tree at every index. -/
theorem recordOnly (packed : Bool) (ts : List (CLayout.Ty CScalar)) (names : LayoutTree.Names)
    (h : ts.all CLayout.Ty.structOnly = true) :
    ((LayoutTree.resolve abi (.record .struct packed ts.length ts.get)).label names).ty.structOnly =
      true := by
  rw [Tree.label_ty, LayoutTree.resolve_ty]
  exact products_record packed ts h

/-- A selected child provider must agree with its declaration, including leaf IDs. -/
class Matches (U : Type) [CLayout.HasType U] [HasLayoutIn abi U]
    [HasLayoutTreeIn abi U CScalar] : Prop where
  eq : unlabel (LayoutTree.resolve abi (CLayout.HasType.ty U)) = unlabel (treeIn abi U)

instance (priority := low) (U : Type) [CLayout.HasType U] : Matches abi U := ⟨rfl⟩

instance (priority := low) (U : Type) [CLayout.HasType U] [LayoutTree.HasNames U] :
    @Matches _ abi _ U _ _ (LayoutTree.namedTreeIn abi U) :=
  @Matches.mk _ abi _ U _ _ (LayoutTree.namedTreeIn abi U) (unlabel_label _ _).symm

abbrev Checked (U : Type) (tag : CLayout.Ty CScalar) :=
  {r : Provider U CScalar (.explicit abi) // r.matches (LayoutTree.resolve abi tag)}

def checked (U : Type) [CLayout.HasType U] [HasLayoutIn abi U]
    [HasLayoutTreeIn abi U CScalar] [Matches abi U] :
    Checked abi U (CLayout.HasType.ty U) := ⟨.explicit abi, Matches.eq⟩

abbrev Table (ms : Fin n → ReflectedField T) (tags : Fin n → CLayout.Ty CScalar) :=
  (i : Fin n) → Checked abi (ms i).type (tags i)

/-- The list representation avoids a chain of dependent functions at runtime. -/
structure Entry (T : Type) where
  slot : ReflectedField T
  tag : CLayout.Ty CScalar
  value : Checked abi slot.type tag

def entryTable (xs : List (Entry abi T)) : Table abi
    (fun i : Fin xs.length => (xs.map Entry.slot)[i.val]'(by simp))
    (fun i : Fin xs.length => (xs.map Entry.tag)[i.val]'(by simp)) :=
  fun i => by simpa only [List.getElem_map] using xs[i.val].value

variable (ms : Fin n → ReflectedField T) (packed : Bool)
    (tags : Fin n → CLayout.Ty CScalar) (kids : Fin n → LayoutTree.Names) (table : Table abi ms tags)

def providers : FieldProviders (.explicit abi) CScalar (structLike ms).fields :=
  fun i => (table i).val

theorem agrees :
    (Binding.record (T := T) (group abi ms packed tags kids)).agrees T (providers abi ms tags table) :=
  ⟨rfl, fun i => (unlabel_label _ _).trans (table i).property⟩

end ReflectedField
end Silmaril.ByteStruct
