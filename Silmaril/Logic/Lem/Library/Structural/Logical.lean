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

def Realized (v : Frame) : Prop :=
  ∃ (old : List TypeCtor) (h : (Maybe.group old).Realizes v.types) (c : v.frag.Const descriptionScheme),
    v.lookup key = some ⟨_, c⟩ ∧ v.runtime _ c = meaning h

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d pub v := (t == .hol || t == .isabelle) ∧ Specifies s d.val ∧
    w.lookup key = none ∧ pub = publication ∧ Realized v

variable {old : List TypeCtor} {D : TypeModel}

noncomputable def model (h : (Maybe.group old).Realizes D) : @Model D (single descriptionScheme)
  | _, .fresh => meaning h

/-- The generic table may lack Maybe. Only the designated interpretation
is used for source evaluation and it always has a checked layout. -/
noncomputable def primitive (w : World) (h : (Maybe.group old).Realizes w.types)
    (free : w.lookup key = none) : Primitives w where
  frag := single descriptionScheme
  names k := if k = key then some ⟨_, .fresh⟩ else none
  fresh k _ hc := by by_cases e : k = key <;> simp_all
  unique k l _ hk hl := by by_cases e : k = key <;> by_cases f : l = key <;> simp_all
  reference := model h
  implementation := model h
  correct := rfl
  abstractModel := fun [T : TypeModel] => @dite _ ((Maybe.group old).Realizes T) (Classical.propDecidable _)
    model (fun _ s _ δ => (s.body.denote δ).point)

theorem realized (w : World) (h : (Maybe.group old).Realizes w.types) (free : w.lookup key = none) :
    Realized (w.install (primitive w h free)).frame :=
  ⟨old, h, Sum.inr Single.fresh, by simp [World.frame, World.install, World.batch, primitive, Entry.map, Hom.right], rfl⟩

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
noncomputable def adapter (t : Surface.Target) (p : Datatype.Adapter.Prepared) : Adapter (rules t) p.types :=
  fun _ inc => {
    plan _ s d := if selected s d.val then some ((check s d).map fun _ => publication) else none
    install w hr hd s d pub _ :=
      if !selected s d.val then none else some do
        let .ok ⟨spec⟩ := check s d | reject d.span "invalid THE signature"
        let some g := findGroup p Maybe.schema | reject d.span "THE requires the declared Maybe.maybe"
        if ok : (t == .hol || t == .isabelle) ∧ pub = publication then
          match free : w.lookup key with
          | some _ => reject d.span "duplicate THE"
          | none =>
            let h : (Maybe.group g.val).Realizes w.types := hd.symm ▸ g.property
            let e := Extension.install w (primitive w h free) (by simp [hr])
            return ⟨_, e, _, hr, inc.rules.2.2.1 _ _ _ _ _ ⟨ok.1, spec, free, ok.2, realized w h free⟩⟩
        else reject d.span "wrong THE publication" }

end Silmaril.Logic.Lem.Library.Structural.Description
