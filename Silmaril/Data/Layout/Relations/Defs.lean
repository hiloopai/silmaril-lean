module

public import Mathlib.Data.List.Forall2
public import Silmaril.Data.Layout.Thms

/-! Ordered declaration correspondence and object layout for finite C-like value types. -/

@[expose] public section

namespace Silmaril.Data.Layout.Relations

inductive IntegerRank where
  | char | short | int | long | longLong
  deriving DecidableEq, Repr

def IntegerRank.kind : IntegerRank → IntKind
  | .char => .char
  | .short => .short
  | .int => .int
  | .long => .long
  | .longLong => .longLong

structure Enumerator where
  name : String
  value : Int
  deriving DecidableEq, Repr

/-- An unfolded declaration tree. Record and enum tags label occurrences. There are
no tag references. Field names are scoped to the enclosing record. An integer
with `unsigned = false` is explicitly signed, including the `char` rank. -/
inductive Ty where
  | integer (rank : IntegerRank) (unsigned : Bool)
  | array (count : Nat) (element : Ty)
  | record (kind : Kind) (tag : String) (fields : List (String × Ty))
  | enum (tag : String) (entries : List Enumerator)
  deriving Repr

/-- A left-to-right name policy. Members and enumerators are still paired in order.
The functions may distinguish the same spelling in different left-hand tags. -/
structure Names where
  tag : String → String
  field : String → String → String
  enumerator : String → String → String

def Names.exact : Names := ⟨id, fun _ => id, fun _ => id⟩

/-- Ordered enumerator-name and value correspondence. Aliased values are allowed. -/
def Enumerator.Corresponds (rename : String → String) (a b : Enumerator) : Prop :=
  rename a.name = b.name ∧ a.value = b.value

instance (rename : String → String) (a b : Enumerator) : Decidable (a.Corresponds rename b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Declaration correspondence independent of any data model. Object admission is
a separate judgment. -/
inductive Structural (names : Names) : Ty → Ty → Prop where
  | integer (rank : IntegerRank) (unsigned : Bool) :
      Structural names (.integer rank unsigned) (.integer rank unsigned)
  | array (count : Nat) {a b : Ty} (element : Structural names a b) :
      Structural names (.array count a) (.array count b)
  | record {kind : Kind} {a b : String} {fs gs : List (String × Ty)}
      (tag : names.tag a = b)
      (memberNames : fs.map (fun f => names.field a f.1) = gs.map Prod.fst)
      (fields : List.Forall₂ (fun f g => Structural names f.2 g.2) fs gs) :
      Structural names (.record kind a fs) (.record kind b gs)
  | enum {a b : String} {es fs : List Enumerator}
      (tag : names.tag a = b)
      (entries : List.Forall₂ (Enumerator.Corresponds (names.enumerator a)) es fs) :
      Structural names (.enum a es) (.enum b fs)

def checkEntries (rename : String → String) : List Enumerator → List Enumerator → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    decide (Enumerator.Corresponds rename a b) && checkEntries rename as bs
  | _, _ => false

mutual

def structuralCheck (names : Names) : Ty → Ty → Bool
  | .integer k u, .integer l v => decide (k = l ∧ u = v)
  | .array n a, .array m b => decide (n = m) && structuralCheck names a b
  | .record k a fs, .record l b gs =>
    decide (k = l ∧ names.tag a = b) && checkFields names a fs gs
  | .enum a es, .enum b fs => decide (names.tag a = b) && checkEntries (names.enumerator a) es fs
  | _, _ => false
termination_by structural a => a

def checkFields (names : Names) (tag : String) :
    List (String × Ty) → List (String × Ty) → Bool
  | [], [] => true
  | (a, t) :: fs, (b, u) :: gs =>
    decide (names.field tag a = b) && structuralCheck names t u && checkFields names tag fs gs
  | _, _ => false
termination_by structural fs => fs

end

/-- Storage policy for the admitted enum subset. A missing policy rejects enum objects. -/
inductive EnumPolicy where
  | unsupported
  | int32
  deriving DecidableEq, Repr

/-- A data model with well-formed scalar shapes, using natural aggregate placement.
The union policy overlays every member at offset zero. -/
structure AbiProfile where
  model : DataModel
  wf : model.WF
  enums : EnumPolicy

def sysvLP64 : AbiProfile := ⟨sysvX86_64, sysvX86_64_wf, .int32⟩

/-- A nonempty list of distinct, nonempty member or enumerator names. -/
def ValidNames (names : List String) : Prop :=
  names ≠ [] ∧ names.Nodup ∧ "" ∉ names

instance (names : List String) : Decidable (ValidNames names) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The explicit 4-byte, 4-aligned enum policy admits signed-32-bit enumerator values. -/
def EnumAdmitted (p : AbiProfile) (es : List Enumerator) : Prop :=
  p.enums = .int32 ∧ p.model.intShape .int = some ⟨4, 4⟩ ∧ ValidNames (es.map (·.name)) ∧
    ∀ e ∈ es, -2147483648 ≤ e.value ∧ e.value < 2147483648

instance (p : AbiProfile) (es : List Enumerator) : Decidable (EnumAdmitted p es) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A node's object shape and, for records, its ordered immediate member slots. -/
structure Observation where
  shape : Shape
  aggregate : Option (Kind × List Slot) := none
  deriving DecidableEq, Repr

/-- The layout of the root followed by the observations of the descendants in
declaration preorder. Arrays visit the element once, with stride equal to its size. -/
structure ObjectLayout where
  root : Observation
  nested : List Observation := []
  deriving DecidableEq, Repr

def ObjectLayout.preorder (l : ObjectLayout) : List Observation := l.root :: l.nested

def ObjectLayout.scalar (s : Shape) : ObjectLayout := ⟨⟨s, none⟩, []⟩

def ObjectLayout.array (count : Nat) (element : ObjectLayout) : ObjectLayout :=
  ⟨⟨⟨count * element.root.shape.size, element.root.shape.align⟩, none⟩, element.preorder⟩

def ObjectLayout.record (k : Kind) (members : List ObjectLayout) : ObjectLayout :=
  let (s, slots) := kindPlace k (members.map (·.root.shape))
  ⟨⟨s, some (k, slots)⟩, members.flatMap ObjectLayout.preorder⟩

/-- Declarative admissibility and layout. The record rule uses the shared natural
placement and also requires the independent bounds, alignment and overlap contract. -/
inductive LaysOut (p : AbiProfile) : Ty → ObjectLayout → Prop where
  | integer {rank : IntegerRank} {unsigned : Bool} {s : Shape}
      (known : p.model.intShape rank.kind = some s) (positive : 0 < s.size) :
      LaysOut p (.integer rank unsigned) (.scalar s)
  | array {count : Nat} {t : Ty} {l : ObjectLayout} (positive : 0 < count)
      (element : LaysOut p t l) : LaysOut p (.array count t) (l.array count)
  | record {kind : Kind} {tag : String} {fs : List (String × Ty)} {ls : List ObjectLayout}
      (named : tag ≠ "" ∧ ValidNames (fs.map Prod.fst))
      (members : List.Forall₂ (fun f l => LaysOut p f.2 l) fs ls)
      (placement : PlaceWF kind (kindPlace kind (ls.map (·.root.shape)))) :
      LaysOut p (.record kind tag fs) (.record kind ls)
  | enum {tag : String} {es : List Enumerator} (named : tag ≠ "")
      (admitted : EnumAdmitted p es) : LaysOut p (.enum tag es) (.scalar ⟨4, 4⟩)

mutual

/-- Compute all nested observations, rejecting declarations outside the admitted fragment. -/
def layout (p : AbiProfile) : Ty → Option ObjectLayout
  | .integer rank _ => do
    let s ← p.model.intShape rank.kind
    if 0 < s.size then some (.scalar s) else none
  | .array count t => do
    if 0 < count then return (← layout p t).array count else none
  | .record kind tag fs => do
    if tag ≠ "" ∧ ValidNames (fs.map Prod.fst) then
      return .record kind (← layoutFields p fs)
    else none
  | .enum tag es =>
    if tag ≠ "" ∧ EnumAdmitted p es then some (.scalar ⟨4, 4⟩) else none
termination_by structural t => t

def layoutFields (p : AbiProfile) : List (String × Ty) → Option (List ObjectLayout)
  | [] => some []
  | (_, t) :: fs => do
    let l ← layout p t
    let ls ← layoutFields p fs
    return l :: ls
termination_by structural fs => fs

end

/-- ObjectLayout agreement across two profile selections. The structural layer separately
identifies corresponding positions. -/
def LayoutRelated (p q : AbiProfile) (a b : Ty) : Prop :=
  ∃ l, LaysOut p a l ∧ LaysOut q b l

def layoutCheck (p q : AbiProfile) (a b : Ty) : Bool :=
  match layout p a, layout q b with
  | some l, some r => decide (l = r)
  | _, _ => false

/-- Require structural correspondence and layout agreement in every listed profile pair.
The list must be nonempty. A pair can compare two sides under the same ABI. -/
def checkProfiles (names : Names) (pairs : List (AbiProfile × AbiProfile)) (a b : Ty) : Bool :=
  !pairs.isEmpty && structuralCheck names a b && pairs.all (fun (p, q) => layoutCheck p q a b)

/-- Direct padding belongs to the record but lies outside the full extent of every
immediate member. For unions this considers all alternatives. -/
def Observation.IsDirectPadding (o : Observation) (byte : Nat) : Prop :=
  match o.aggregate with
  | none => False
  | some (_, slots) =>
    byte < o.shape.size ∧ ∀ s ∈ slots, byte < s.off ∨ s.endOff ≤ byte

instance (o : Observation) (byte : Nat) : Decidable (o.IsDirectPadding byte) := by
  unfold Observation.IsDirectPadding
  split <;> infer_instance

def Observation.directPadding (o : Observation) : List Nat :=
  (List.range o.shape.size).filter fun byte => decide (o.IsDirectPadding byte)

end Silmaril.Data.Layout.Relations
