module

public import Silmaril.Formats.Sqlite.ABI.Layout.Defs
public import Silmaril.Formats.Sqlite.ABI.Reflection.Pointer.Defs
public import Silmaril.Prelude.CReflect.Typed
public import Silmaril.Prelude.PointerMeta.Full

/-! Typed providers for SQLite declarations. The original tree checks every
child, including its name, leaf identity, nesting and selected geometry. -/

@[expose] public section
namespace Silmaril.SqliteABI.Reflection

open LayoutTree (Tree)
open CReflect (Slots Shape)

instance : PointerMeta.Leaves Atom := ⟨Atom.info⟩

/-- A field retains the declaration needed to interpret its type in any profile. -/
structure Field where
  Code : Type
  code : Code
  declaration : Declaration Code
  pointers : HasPointerInfo (Object code)
  pointee? : Option Pointee
  coherent : ∀ f, pointers.info = PointerMeta.ofTree Atom.info (declaration.tree code f)

abbrev Field.type (f : Field) := Object f.code

abbrev Field.of {K : Type} (x : K) [d : Declaration K] [p : HasPointerInfo (Object x)]
    (ok : ∀ f, p.info = PointerMeta.ofTree Atom.info (d.tree x f))
    (target : Option Pointee := none) : Field := ⟨K, x, d, p, target, ok⟩

/-- Access a symbolic declaration at a dynamic index without a value or a cast. -/
def Field.pointer? (f : Field) : Option (PointerDecl f.type) :=
  if f.pointers.info == .direct then some ⟨f.pointee?.map Pointee.type, none⟩ else none

def Field.tree (f : Field) (storage : Atom → Layout) : Tree Atom :=
  f.declaration.tree f.code storage

abbrev Field.atom (a : Atom) : Field := .of a (fun _ => rfl) a.pointee?

variable {K A : Type}

/-- The declaration order is also the positional index in the C model. -/
structure Members where
  count : Nat
  name : Fin count → String
  field : Fin count → Field

/-- Missing names, including arms from a different release, have no index. -/
def Members.index? (ms : Members) (name : String) : Option (Fin ms.count) :=
  (List.finRange ms.count).find? fun i => ms.name i == name

def Members.field? (ms : Members) (name : String) : Option Field :=
  (ms.index? name).map ms.field

abbrev Members.slots (ms : Members) : Slots :=
  .ofFin ms.count ms.name fun i => (ms.field i).type

abbrev Members.shape (ms : Members) (T : Type) : CLayout.Kind → Shape
  | .struct => .record T ms.slots
  | .union => .union ms.slots fun i => .single (ms.name i) (ms.field i).type

def Members.child (ms : Members) (f : Atom → Layout) (i : Fin ms.count) : Tree Atom :=
  .named (ms.name i) ((ms.field i).tree f)

def Members.tree (ms : Members) (kind : CLayout.Kind) (label : String)
    (f : Atom → Layout) : Tree Atom :=
  .named label (.record kind false ms.count (ms.child f))

/-- A provider must reconstruct the whole existing tree at every leaf interpretation. -/
class Reflected [Declaration K] (x : K) where
  kind : CLayout.Kind
  label : String
  members : Members
  eq : ∀ f, Declaration.tree x f = members.tree kind label f

variable [Declaration K] (x : K) [r : Reflected x]

abbrev membersOf := r.members

instance : CReflect.HasShape (Object x) := ⟨r.members.shape (Object x) r.kind⟩

def group (f : Atom → Layout) :
    CReflect.Group r.kind r.members.slots (Declaration.tree x f) where
  packed := false
  members := r.members.child f
  eq := by rw [r.eq]; rfl
  names _ := rfl

def Members.bind (ms : Members) (T : Type) {t : Tree Atom} :
    (k : CLayout.Kind) → CReflect.Group k ms.slots t → CReflect.Binding (ms.shape T k) t
  | .struct, g => .record g
  | .union, g => .union ⟨g, fun _ => .direct rfl⟩

instance (abi : A) [ABI.Aligned abi Atom] : CReflect.HasBindingIn abi (Object x) Atom :=
  ⟨r.members.bind _ _ (group x (ABI.field abi))⟩

instance : CReflect.HasBinding (Object x) Atom :=
  ⟨r.members.bind _ _ (group x (ABI.field sysv))⟩

/-- Capture the actual dictionaries of the indexed type under the requested ABI. -/
def Field.provider (abi : A) [ABI.Aligned abi Atom] (field : Field) :
    CReflect.Provider field.type Atom (.explicit abi) :=
  letI := field.declaration
  .explicit abi

def Members.providers (ms : Members) (abi : A) [ABI.Aligned abi Atom] (T : Type)
    {t : Tree Atom} : (k : CLayout.Kind) → (g : CReflect.Group k ms.slots t) →
      (ms.bind T k g).Providers (.explicit abi)
  | .struct, _ => fun i => (ms.field i).provider abi
  | .union, _ => ⟨fun v _ => (ms.field v).provider abi, fun v => some ((ms.field v).provider abi)⟩

theorem Members.agrees (ms : Members) (abi : A) [ABI.Aligned abi Atom] (T : Type)
    {t : Tree Atom} (k : CLayout.Kind) (g : CReflect.Group k ms.slots t)
    (eq : g.members = ms.child (ABI.field abi)) :
    (ms.bind T k g).agrees T (ms.providers abi T k g) := by
  cases g; cases eq; cases k
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨fun _ _ => rfl, fun _ => rfl⟩

instance (abi : A) [ABI.Aligned abi Atom] : CReflect.CTypeLikeIn abi (Object x) Atom where
  providers := r.members.providers abi _ _ (group x (ABI.field abi))
  agrees := r.members.agrees abi _ _ (group x (ABI.field abi)) rfl

instance : CReflect.CTypeLike (Object x) Atom where
  profile := .explicit sysv
  providers := r.members.providers sysv _ _ (group x (ABI.field sysv))
  agrees := r.members.agrees sysv _ _ (group x (ABI.field sysv)) rfl

abbrev Members.childInfo (ms : Members) (T : Type) :
    (k : CLayout.Kind) → (v : (ms.shape T k).variants.Index) →
    (i : ((ms.shape T k).fields v).Index) → HasPointerInfo (((ms.shape T k).fields v).type i)
  | .struct, _, i => (ms.field i).pointers
  | .union, v, _ => (ms.field v).pointers

/-- Only a union arm has an independent provider. The singleton record
variant denotes the enclosing object, whose fields determine its summary. -/
abbrev Members.armInfo (ms : Members) (T : Type) :
    (k : CLayout.Kind) → (v : (ms.shape T k).variants.Index) →
    Option (HasPointerInfo ((ms.shape T k).variants.type v))
  | .struct, _ => none
  | .union, v => some (ms.field v).pointers

instance : PointerMeta.ArmInfo (Object x) := ⟨r.members.armInfo _ _⟩

instance : PointerMeta.Children (Object x) := ⟨r.members.childInfo _ _, .payloads⟩

end Silmaril.SqliteABI.Reflection
