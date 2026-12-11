module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Read
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples
public import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A client of the pinned fold with two mutually recursive functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples
open Core Elaboration Development Development.Target Lem.Standard.VerifiedTargets
open Reconstruction.Whole (Profile Alignment Reader)
open Lem.Standard.Denotation.Whole (inputLaw Justified)
open scoped Shallow
set_option maxRecDepth 30000

def client := lem_files% ["client.lem" => "import List
val even : list bool -> bool
val odd : list bool -> bool
let rec even [] = true
    and odd [] = false
    and even (x :: xs) = odd xs
    and odd (x :: xs) = even xs
assert both : List.foldl (fun a b -> if a then b else false) true [even [true;false]; odd [true]]"]

def files := Curried.Examples.files.append client
def project (isa : Bool) : Lem.Standard.Linked (if isa then .isabelle else .hol) (Curried.Examples.texts files) :=
  match isa with
  | false => lem_standard% files .hol
  | true => lem_standard% files .isabelle

def profile (t : Surface.Target) : Profile := { Profile.ordinary with install := Curried.all t }

def alignment (t : Surface.Target) : Alignment (profile t) :=
  ⟨Alignment.ordinary.code, Alignment.ordinary.ok, inputLaw pinned (meaning t)⟩

def read {t} (p : Lem.Standard.Prepared t) : Reconstruction.Whole.Reader (alignment t) (some p.rules) :=
  ⟨(Reconstruction.Whole.Reader.ordinary (some p.rules)).expression, Inputs.standardReader p⟩

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c) {t ss} (d : Lem.Standard.Linked t ss)

abbrev start := World.start d.prepared.rules d.prepared.types

/-- One permitted table and one common target model for every
installation. Uniqueness is only asserted for the input table. -/
def Joint (C : Development.Contract (start d).frag) (M : Interpretation (start d).frag) : Prop :=
  let e := d.development.files.extension
  ∃! I : Interpretation (Imports e), permitted pinned e C I ∧ (restore e I).reduct e.hom = M ∧
    ∃ X : B.Mod (c.sig d.development.world.frag),
      let N : Interpretation d.development.world.frag := c.mod _ X
      E.Solves e X ∧ N.reduct (includeImports e) = I ∧
        ∀ a ∈ CrossTarget.Scheduled.sites d.development.files,
          ∃ x : Reconstruction.Whole.Installation (Curried.all t) a.install.extension a.scope a.decl a.pub,
            inputLaw pinned (meaning t) x ∧ meaning t x (N.reduct a.suffix.hom)

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples
