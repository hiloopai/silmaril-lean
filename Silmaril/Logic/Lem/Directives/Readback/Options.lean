module

public import Silmaril.Logic.Lem.Directives.Readback.Imports
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Thms

/-! # The original option type, constructor and permuted eliminator in maybe_3 -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback.Maybe
open Core Standard.VerifiedTargets.Emitted
open scoped Core

/-- The qualified identities come from the native reader. A declaration
of the right name with different arguments still has to pass Replaces. -/
def names : Names where
  term
    | .hol, "SOME", _ => some (Options.name false .present)
    | .hol, "option_CASE", _ => some (Options.name false .first)
    | .isabelle, "Some", _ => some (Options.name true .present)
    | .isabelle, "case_option", _ => some (Options.name true .cases)
    | _, _, _ => none
  ty
    | .hol, "option" | .isabelle, "option" => some "option"
    | _, _ => none

variable {t : Surface.Target} {ss} (d : Standard.Linked t ss) (L : Options.Inputs d.development.world)

abbrev Entry (key : String) (o : Options.Op) :=
  {c : Import (q := names) d (Options.reader d L) (Options.ref o) //
    c.printer.key = ["Maybe", key] ∧ ∀ i, c.printer.ref.args i = .bool}

def entryAt? (q : Names) (s : Site d.development) (key : String) (o : Options.Op) :
    Option {c : Import (q := q) d (Options.reader d L) (Options.ref o) //
      c.printer.site = s ∧ c.printer.key = ["Maybe", key] ∧ ∀ i, c.printer.ref.args i = .bool} := do
  let rk := ["Maybe", key]
  let w := d.development.world
  let T := Options.reader d L
  let x := Options.ref o
  match h : w.lookup rk with
  | none => none
  | some ⟨sig, sym⟩ =>
    let y : Ref w.frag 0 := ⟨sig, sym, fun _ => .bool⟩
    let u ← s.term? q T.names T.compare rk y h x.type (T.right x)
    let a ← certify? d T x u.val
    have eqKey := (congrArg TermUse.key a.property).trans u.property.2.1
    have eqRef : a.val.printer.ref = y := (congrArg TermUse.ref a.property).trans u.property.2.2
    return ⟨a.val, (congrArg TermUse.site a.property).trans u.property.1, eqKey, by rw [eqRef]; exact fun _ => rfl⟩

def entry? (key : String) (o : Options.Op) : Option (Entry d L key o) :=
  (Readback.selected d.development).findSome? fun s =>
    (entryAt? d L names s key o).map fun c => ⟨c.val, c.property.2⟩

def witness : Elaboration.ClosedBool Options.fragment :=
  lem_app% (Options.call .equiv) [
    lem_app% (Options.call .cases) [.bool true, .lam (.app (Options.call .neg) (.var 0)),
      .app (Options.call .present) (.bool true)], .bool false]

structure Certificate (xs : Fields) where
  carrier : TypeUse names d.development Options.opt Options.opt ["option", "bool"]
  present : Entry d L "Just" .present
  cases : Entry d L "maybe" .cases
  claim : Shallow.NamedClaim d.development ["Maybe", "maybe_3"]
  read : Expanded (.claim claim) (Options.reader d L).retain (Options.reader d L).names xs
    (Options.reader d L).left (Options.reader d L).right witness

def check? (xs : Fields) : Option (Certificate d L xs) := do
  let T := Options.reader d L
  let some a := (Readback.selected d.development).findSome? fun s =>
    (s.type? names Options.opt Options.opt ["option", "bool"]).map Subtype.val | none
  let some j := entry? d L "Just" .present | none
  let some e := entry? d L "maybe" .cases | none
  if h : (d.development.claim? ["Maybe", "maybe_3"]).isSome then
    let c := Shallow.namedClaim d.development ["Maybe", "maybe_3"] h
    let some expansion := checkExpansion (.claim c) T.retain T.names xs T.compare T.left T.right witness | none
    return ⟨a, j, e, c, expansion⟩
  else none

variable {d L xs} (c : Certificate d L xs)

/-- Feed both deep model theorems with the unmodified fields. -/
def Certificate.observation : (Options.reader d L).Observation c.claim xs := ⟨witness, c.read⟩

/-- In the allocated option carrier the checked constructor always
preserves its payload. A same-typed interpretation returning None fails. -/
theorem Certificate.present_eq (b : Bool) :
    letI := d.development.world.types
    L.view (c.present.val.printer.source.value d.development.world.runtime Fin.elim0 b) = some b := by
  rw [c.present.val.agrees]
  exact L.view.apply_symm_apply _

/-- The HOL4 scrutinee moves to the first position. Both first-class
functions implement elimination for every supplied branch. -/
theorem Certificate.elim_eq (fallback : Bool) (f : Bool → Bool) (x : Options.X d.development.world.types) :
    letI := d.development.world.types
    c.cases.val.printer.source.value d.development.world.runtime Fin.elim0 fallback f x =
      (L.view x).elim fallback f := by
  rw [c.cases.val.agrees]
  change @Term.value _ d.development.world.types _ _ (Options.model L.view)
    (Options.native (t == .isabelle) (Options.ref .cases)) Fin.elim0 fallback f x = _
  cases (t == .isabelle) <;> rfl

variable (K : @Model d.development.world.types Options.fragment)

/-- Only the option constructor and eliminator come from these sites. -/
def Certificate.rows := [c.present.val.row K, c.cases.val.row K]

def residual := [Options.ref .equiv, Options.ref .neg]

theorem Certificate.remaining :
    (Equation.slice Ground.symbolEq (c.rows K) (ToHOL.refs witness)).1 = residual := by
  rfl

theorem Certificate.schedule :
    Equation.check Ground.symbolEq residual (c.rows K) (ToHOL.refs witness) := by
  rfl

theorem Certificate.value
    (imports : ∀ x ∈ residual, realizes (Options.source L) d.development.world.runtime
      (Options.native (t == .isabelle)) K x)
    (ctor : c.present.val.printer.Agrees d.development.world.runtime K)
    (elim : c.cases.val.printer.Agrees d.development.world.runtime K) :
    letI := d.development.world.types
    c.read.term.value K Fin.elim0 = c.claim.claim.run :=
  c.read.ordered (Development.adaptedModel d.development).property (c.schedule K) imports
    (by simp [Certificate.rows]; exact ⟨ctor, elim⟩)

/-- The field and qualified name checks cannot detect a changed operation
in a different model. The semantic test does detect it. -/
theorem Certificate.reject_drop
    (drop : letI := d.development.world.types
      L.view (((Options.reader d L).right (Options.ref .present)).value K Fin.elim0 true) = none) :
    ¬ c.present.val.printer.Agrees d.development.world.runtime K := by
  intro ok
  have h := c.present_eq true
  rw [ok, drop] at h; cases h

/-- An explicit countermodel in the reader's coordinates. It has the
same type and symbol table and violates the constructor equation. -/
def dropped (L : Options.Inputs d.development.world) : @Model d.development.world.types Options.fragment
  | _, .op .present, _ => fun _ => L.view.symm none
  | s, x, δ => Options.model L.view s x δ

theorem Certificate.refutes :
    ¬ c.present.val.printer.Agrees d.development.world.runtime (dropped L) :=
  c.reject_drop _ (L.view.apply_symm_apply none)

end Silmaril.Logic.Lem.Directives.Readback.Maybe
