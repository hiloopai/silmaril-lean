module

public import Silmaril.Logic.Lem.Reconstruction.Language.Example
public import Silmaril.Logic.Lem.Reconstruction.Language.Targets
public import Silmaril.Logic.Lem.Reconstruction.Language.Compilation
public import Silmaril.Logic.Lem.Reconstruction.Language.Empty
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Example
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A true imported assertion in the source and in the induced target rooms -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Example
open Core Elaboration

/-- The equation of the inline declaration determines both the export
and the assertion in every model of these source trees. -/
theorem result {D : TypeModel} {I : Language.Basis D} {A B ls}
    (h : linked.Models I A B ls) :
    B.plain _ flag.sym = (fun _ => true) ∧ ls = [(["Client", "seen"], True)] :=
  Proofs.result h

abbrev origin := World.start (Directives.Linker.rules .hol) .unit

/-- This implementation retains the qualified read in the client.
The executable reader may choose to inline the constant. -/
def files : Files .hol [] origin linked.order exports (origin.extend Examples.key Examples.sig.scheme (.bool true)) :=
  Proofs.files

@[expose] def build : DevelopmentWith (Directives.Linker.rules .hol) .unit sources.val := linked.lower files

theorem runs : build.order = linked.order ∧ build.exports = exports ∧ build.claims.map Claim.run = [true] :=
  Proofs.runs

/-- Neither file needs any backend or pattern operations. -/
def basis : Language.Basis .unit :=
  { external := {tokens := (Inputs.unused .unit).tokens}, ops := (Inputs.unused .unit).ops }

theorem realizes (I : Language.Basis .unit := basis) : ∃ f b, History I rfl f b linked.files files :=
  Proofs.realizes I

theorem sound :
    (∃ x : Whole.BatchTree (profile .hol) .hol sources.val (eraseBuild build), x.Matches (alignment .hol basis)) ∧
    ∃ A B, linked.Models basis A B (stated build.obligations) := by
  obtain ⟨_, _, h⟩ := realizes basis
  obtain ⟨trees, laws⟩ := linked.sound files h
  exact ⟨trees, _, _, laws⟩

theorem issued : stated build.obligations = [(["Client", "seen"], True)] := by
  obtain ⟨_, _, laws⟩ := sound.2
  exact (result laws).2

/-- The one actual obligation holds in internal HOL, in HOL4 for
every name supply and in Isabelle/HOL. -/
theorem targets (v : Destination) : targetStatements build v = [(["Client", "seen"], True)] :=
  (targetStatements_eq build v).trans issued

/-- The compiled equations and goals hold simultaneously. -/
theorem compiled : Shallow.TargetsHold build := by
  obtain ⟨_, _, h⟩ := realizes basis
  exact linked.compiled files h (fun _ _ model => by rw [(result model).2]; simp)

open scoped Shallow

def exported := lem_export% build ["Dep", "flag"] Examples.sig.scheme

/-- Project the native value and prove it using the independent equation. -/
theorem shallow : (lem_at% exported []) = true := by
  obtain ⟨_, b, h⟩ := realizes basis
  rw [Symbols.exported (d := build) b exported (by lem_rfl)]
  exact congrFun (result h.models).1 _

/-- A bare Core model can agree on every symbol in the starting world
and still falsify the assertion by assigning false to the new export. -/
theorem needs_equation :
    ∃ M : Interpretation build.world.frag,
      M.reduct build.files.extension.hom = Lem.Development.runtime origin ∧
      ∃ q ∈ build.obligations, ¬q.sentence.holds M :=
  Proofs.needs_equation

end Silmaril.Logic.Lem.Reconstruction.Language.Example
