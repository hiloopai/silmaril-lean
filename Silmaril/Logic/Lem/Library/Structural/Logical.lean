module

public import Silmaril.Logic.Lem.Library.Structural.Description
public import Silmaril.Logic.Lem.Library.Adapter.Source

/-! # Full-space interpretation of Function_extra.THE in a logical source link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Description
open Core Elaboration

def key : Key := ["Function_extra", "THE"]
def publication : Publication := {values := ["THE"]}

inductive Specifies (s : Scope) : Surface.DeclNode → Prop where
  | mk {x ty sig} : s.key x.val = key → s.available x.val → SpecifiesIn s.visible ty sig →
      sig.scheme = descriptionScheme → Specifies s (.spec x none ty)

def RealizedAt (v : Frame) (old : List TypeCtor) : Prop :=
  ∃ (h : (Maybe.group old).Realizes v.types) (c : v.frag.Const descriptionScheme),
    v.lookup key = some ⟨_, c⟩ ∧ v.runtime _ c = meaning h

def Realized (v : Frame) : Prop := ∃ old, RealizedAt v old

/-- Retain the particular group used by the installer. Other old-head
lists can give different indexed tree types. -/
def AtPlan (p : Datatype.Adapter.Prepared) (v : Frame) : Prop :=
  ∃ old, (findGroup p Maybe.schema).map Subtype.val = some old ∧ RealizedAt v old

def post (plan : Option Datatype.Adapter.Prepared) (v : Frame) : Prop :=
  match plan with
  | none => Realized v
  | some p => AtPlan p v

def rulesFor (t : Surface.Target) (plan : Option Datatype.Adapter.Prepared) : Rules where
  target := t
  declaration w s d pub v := (t == .hol || t == .isabelle) ∧ Specifies s d.val ∧
    w.lookup key = none ∧ pub = publication ∧ post plan v

def rules (t : Surface.Target) := rulesFor t none

variable {old : List TypeCtor} {D : TypeModel}

def modelWith (op : Operator) (h : (Maybe.group old).Realizes D) : @Model D (single descriptionScheme)
  | _, .fresh => fun (δ : TyEnv 1) p => Maybe.pack h (fun _ => δ 0) (op.val _ p)

noncomputable def model (h : (Maybe.group old).Realizes D) := modelWith full h

abbrev Generic := (old : List TypeCtor) → [T : TypeModel] → @Model T (single descriptionScheme)

noncomputable def generic : Generic := fun old [T : TypeModel] =>
  @dite _ ((Maybe.group old).Realizes T) (Classical.propDecidable _)
    model (fun _ s _ δ => (s.body.denote δ).point)

/-- Parsed constructors use the constant empty size vector. Publishing
this equal presentation avoids stuck type transports inside checked terms. -/
def sourceScheme : Scheme :=
  ⟨1, .arr (.arr (.param 0) .bool) (.named Maybe.head Datatype.Adapter.anchor (fun _ => .param 0))⟩

theorem sourceScheme_eq : sourceScheme = descriptionScheme := by
  unfold sourceScheme
  erw [show Datatype.Adapter.anchor (k := 0) = Fin.elim0 from Subsingleton.elim _ _]
  rfl

def primitiveAt (op : Operator) (other : Generic) (w : World) (h : (Maybe.group old).Realizes w.types)
    (free : w.lookup key = none) (s : Scheme) (eq : descriptionScheme = s) : Primitives w where
  frag := single s
  symbolEq := Single.symbolEq s
  names k := if k = key then some ⟨_, .fresh⟩ else none
  fresh k _ hc := by by_cases e : k = key <;> simp_all
  unique k l _ hk hl := by by_cases e : k = key <;> by_cases f : l = key <;> simp_all
  reference := eq ▸ modelWith op h
  implementation := eq ▸ modelWith op h
  correct := rfl
  abstractModel := fun [T : TypeModel] => eq ▸ @other old T

/-- The generic table may lack Maybe. Only the designated interpretation
is used for source evaluation and it always has a checked layout. -/
def primitiveWith (op : Operator) (other : Generic) (w : World) (h : (Maybe.group old).Realizes w.types)
    (free : w.lookup key = none) := primitiveAt op other w h free descriptionScheme rfl

theorem primitiveAt_eq (op : Operator) (other : Generic) (w : World) (h : (Maybe.group old).Realizes w.types)
    (free : w.lookup key = none) (s) (eq : descriptionScheme = s) :
    primitiveAt op other w h free s eq = primitiveWith op other w h free := by cases eq; rfl

noncomputable def primitive (w : World) (h : (Maybe.group old).Realizes w.types)
    (free : w.lookup key = none) := primitiveWith full generic w h free

/-- The generic fallback cannot change any installed entry or its runtime. -/
theorem frame_eq (op : Operator) (other : Generic) (w : World)
    (h : (Maybe.group old).Realizes w.types) (free : w.lookup key = none) :
    (w.install (primitiveWith op other w h free)).frame = (w.install (primitive w h free)).frame := by
  rw [op.eq_full]
  rfl

theorem realizedAtWith (op : Operator) (other : Generic) (w : World)
    (h : (Maybe.group old).Realizes w.types) (free : w.lookup key = none) :
    RealizedAt (w.install (primitiveWith op other w h free)).frame old := by
  rw [op.eq_full]
  exact ⟨h, Sum.inr Single.fresh, by simp [World.frame, World.install, World.batch, primitiveWith, primitiveAt, Entry.map, Hom.right], rfl⟩

theorem realizedWith (op : Operator) (other : Generic) (w : World)
    (h : (Maybe.group old).Realizes w.types) (free : w.lookup key = none) :
    Realized (w.install (primitiveWith op other w h free)).frame :=
  ⟨old, realizedAtWith op other w h free⟩

theorem realized (w : World) (h : (Maybe.group old).Realizes w.types) (free : w.lookup key = none) :
    Realized (w.install (primitive w h free)).frame :=
  realizedWith full generic w h free

def check (s : Scope) (d : Surface.Decl) : Check (PLift (Specifies s d.val)) :=
  match d with
  | ⟨_, .spec x none ty⟩ => do
    let ⟨sig, ok⟩ ← signatureIn s.visible (4 * ty.body.span.stop.offset + 1) ty
    letI := Adapter.sameScheme
    if valid : s.key x.val = key ∧ s.available x.val ∧ sig.scheme = descriptionScheme then
      return ⟨.mk valid.1 valid.2.1 ok valid.2.2⟩
    else reject x.span "wrong unique description specification"
  | _ => reject d.span "expected a unique description specification"

def selected (s : Scope) : Surface.DeclNode → Bool
  | .spec x .. => s.key x.val == key
  | _ => false

/-- A separate logical hook. Executable links cannot interpret unbounded
unique description by searching samples of the argument type. -/
def installWith (t : Surface.Target) (p : Datatype.Adapter.Prepared) (op : Operator)
    (other : Generic) (ty : Scheme) (eq : descriptionScheme = ty)
    (plan : Option Datatype.Adapter.Prepared) (retain : ∀ v, AtPlan p v → post plan v) :
    Adapter (rulesFor t plan) p.types :=
  fun _ inc => {
    plan _ s d := if selected s d.val then some ((check s d).map fun _ => publication) else none
    install w hr hd s d pub _ :=
      if !selected s d.val then none else some do
        let .ok ⟨spec⟩ := check s d | reject d.span "invalid THE signature"
        let layout := findGroup p Maybe.schema
        let some g := layout.attach | reject d.span "THE requires the declared Maybe.maybe"
        if ok : (t == .hol || t == .isabelle) ∧ pub = publication then
          match free : w.lookup key with
          | some _ => reject d.span "duplicate THE"
          | none =>
            let h : (Maybe.group g.val.val).Realizes w.types := hd.symm ▸ g.val.property
            let batch := primitiveAt op other w h free ty eq
            let e := Extension.install w batch (by simp [hr])
            have chosen : layout.map Subtype.val = some g.val.val := congrArg (Option.map Subtype.val) g.property
            have res : post plan (w.install batch).frame := by
              rw [show batch = _ from primitiveAt_eq op other w h free _ _]
              exact retain _ ⟨_, chosen, realizedAtWith op other w h free⟩
            return ⟨_, e, _, hr, inc.rules.2.2.1 _ _ _ _ _ ⟨ok.1, spec, free, ok.2, res⟩⟩
        else reject d.span "wrong THE publication" }

def adapterWith (t : Surface.Target) (p : Datatype.Adapter.Prepared) (op : Operator)
    (other : Generic := fun _ [_] s _ δ => (s.body.denote δ).point) : Adapter (rules t) p.types :=
  installWith t p op other descriptionScheme rfl none fun _ ⟨old, _, law⟩ => ⟨old, law⟩

def adapterAtPlan (t : Surface.Target) (p : Datatype.Adapter.Prepared) (op : Operator) :
    Adapter (rulesFor t (some p)) p.types :=
  installWith t p op (fun _ [_] s _ δ => (s.body.denote δ).point) sourceScheme sourceScheme_eq.symm
    (some p) (fun _ h => h)

noncomputable def adapter (t : Surface.Target) (p : Datatype.Adapter.Prepared) : Adapter (rules t) p.types :=
  adapterWith t p full generic

end Silmaril.Logic.Lem.Library.Structural.Description
