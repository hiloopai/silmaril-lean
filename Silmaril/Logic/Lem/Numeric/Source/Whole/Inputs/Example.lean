module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Standard
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Clients
public import Silmaril.Logic.Lem.Numeric.Shallow.Equations
public import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A two-file family and two choices of primitive imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.InputExample
open scoped Shallow
open Elaboration (World Hooks buildWith)
open Core (Interpretation)
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

def lib := lem_files% ["size.lem" => "
val head : forall ''n. ''n >= 1 => vector bool ''n -> bool
let head xs = xs.[0]"]

def useFile := lem_files% ["use.lem" => "import Size
module N = Size
let copy xs = N.head xs
let sample = (copy : vector bool 1 -> bool)"]

def seed := lib.standard t (by rcases ht with rfl | rfl <;> lem_rfl)
def build :=
  let a := seed ht
  buildWith a.prepared.rules.target a.development.exports a.development.world
    (Hooks.forward (w := World.start a.prepared.rules a.prepared.types) a.prepared.hooks a.development.files.extension)
    useFile.val.length useFile.val

def client := (Shallow.success (build ht) (by rcases ht with rfl | rfl <;> lem_rfl)).val
def batch := (seed ht).development.append (client ht)

abbrev arg : Ty 0 1 :=
  .named vectorHead ([.var 0] : List (Core.NumExpr 1)).get (Datatype.Template.arguments ([.bool] : List (Ty 0 1)))
abbrev sig : FamilyProfile := ⟨0, 1, ⟨[.le (.lit 1) (.var 0)], .arr arg .bool⟩⟩

def src := (Shallow.family? (seed ht).development ["Size", "head"] sig).get
  (by rcases ht with rfl | rfl <;> lem_rfl)
def dst := (Shallow.family? (client ht) ["Use", "copy"] sig).get
  (by rcases ht with rfl | rfl <;> lem_rfl)
abbrev e := (client ht).files.extension
abbrev left := (src ht).hom.comp (e ht).hom
abbrev right := (dst ht).hom

abbrev aligned := Clients.alignment (seed ht).prepared (alignment (seed ht).prepared).install

/-- The intrinsic trees account for the promise, both family definitions
and the ordinary specialization, at their respective lexical worlds. -/
theorem coverage :
    ∃ x : Reconstruction.Whole.BatchTree _ (seed ht).prepared.rules.target ((seed ht).source.inputs ++ useFile.val)
      (Reconstruction.eraseBuild (batch ht)),
      x.Matches (aligned ht) :=
  let a := (seed ht).prepared
  (Clients.reader a ((reader a).atTypes a.types).install 16).covers (batch ht) rfl rfl
    (by rcases ht with rfl | rfl <;> lem_rfl)

open Development (pinned freshReference runtime fixed follow)
open Development.Target (EquationCompiler)

abbrev one : Assignment 1 := fun _ => 1
theorem pos : Satisfies sig.scheme.ranges one := by decide +kernel
abbrev slot := (src ht).family.symbol one pos
abbrev kind : Core.Scheme := ⟨0, .arr (arg.erase one) .bool⟩

/-- Complement the Boolean result of a single selected symbol at
the original carriers. All other symbols retain their values. -/
noncomputable def flip {F} (M : Interpretation F) (i : F.Const kind) : Interpretation F :=
  letI := M.types
  let value : (δ : Core.TyEnv 0) → Core.Val δ kind.body := fun δ x => !(M.terms kind i δ x)
  letI := Classical.propDecidable
  ⟨M.types, fun s c => if h : s = kind ∧ HEq c i then h.1.symm ▸ value else M.terms s c⟩

abbrev original := runtime (seed ht).development.world
noncomputable def bad := flip (original ht) (slot ht)
noncomputable def prior : Development.Contract (seed ht).development.world.frag :=
  ⟨{bad ht}, ∅⟩

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c)

/-- The actual client issues an ordinary defining equation. Forwarding
between family entries requires separate justification. -/
theorem issued : (E.equations (e ht)).map Prod.fst = [["Use", "sample"]] := by
  rcases ht with rfl | rfl <;> lem_rfl

/-- One model satisfies every original installation and the additional
forwarding schema at every positive width. -/
def Result :=
    let f := (batch ht).files.extension
    ∃ X : B.Mod (c.sig (client ht).world.frag),
      let M : Interpretation (client ht).world.frag := c.mod _ X
      M ∈ (follow pinned f (fixed _)).admitted ∧ E.Solves f X ∧
      (∀ ν ok, (B.I.obj _).Sat X (sig.scheme.comparison E (left ht) (right ht) ν ok)) ∧
      ∀ a ∈ CrossTarget.Scheduled.sites (batch ht).files,
        ∃ x : Reconstruction.Whole.Installation (contract t (seed ht).prepared.types)
          a.install.extension a.scope a.decl a.pub,
          Matches t (seed ht).prepared.types x ∧ meaning t (seed ht).prepared.types x (M.reduct a.suffix.hom)

/-- Use the preceding file as an import with a changed entry at width
one. A fresh-reference model of the client can violate the schema. -/
def Failure :=
    ∃ X : B.Mod (c.sig (client ht).world.frag), c.mod _ X ∈ (follow freshReference (e ht) (prior ht)).admitted ∧
      E.Solves (e ht) X ∧ ¬ (B.I.obj _).Sat X (sig.scheme.comparison E (left ht) (right ht) one pos)

end Silmaril.Logic.Lem.Numeric.Source.Whole.InputExample
