module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Defs
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Read
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Nominal
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Out10.Written.Reduction

/-! # Source substitution and reduction at the inputs of a refuted Out10 link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Written
open Core Elaboration Reconstruction Indreln.Source
variable {t : Surface.Target} {p : Standard.Prepared t}
  {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication}
  (a : Reading p w v s d pub) (f : Extension w v)

namespace Reading

theorem original_eq (M : Interpretation a.before.frag)
    (data : Standard.Denotation.HasData a.before M)
    (lists : @Model.reduct M.types _ _ a.before.lists M.terms = @Lists.model M.types) :
    letI := M.types
    a.original M.terms = a.checked.original.group.linked.block.denotes M.terms :=
  Proofs.original_eq a M data lists

/-- The same ordered rules generate the same facts. This remains
true at varying earlier symbols, including the substitution function. -/
theorem facts_eq (M : Interpretation a.before.frag)
    (data : Standard.Denotation.HasData a.before M)
    (lists : @Model.reduct M.types _ _ a.before.lists M.terms = @Lists.model M.types) :
    letI := M.types
    a.facts M.terms = Coverage.Inputs.facts a.batch M.terms :=
  Proofs.facts_eq a M data lists

theorem specification_iff (M : Interpretation a.before.frag)
    (Y : @Model M.types (Indreln.Source.Adapter.fragment a.checked.witnesses.group.linked)) :
    a.specification M Y ↔ Coverage.Inputs.specification a.batch M Y :=
  Proofs.specification_iff a M Y

theorem realizes_iff (N : Interpretation v.frag) :
    a.realizes f N ↔ Coverage.Inputs.realizes a.batch f N :=
  Proofs.realizes_iff a f N

theorem operand (i) (ν : (a.plan i).Index) :
    HEq ((a.installation f).trees i ν) (Coverage.clauseTrees a.source (Coverage.locate a.checked.original.group.original i)).2 :=
  Proofs.operand a f i ν

include f in
/-- At the actual input of a completed refutation, no total selector
can satisfy the least relation of the original premise and head trees. -/
theorem no_selector {fs} {b : DevelopmentWith (rules p) p.types fs} (site : Site p b)
    (later : Extension v b.world) :
    letI := a.before.types
    let R : Tables a.before.types (Comparison.profile (block a.checked.symbols)) :=
      a.checked.sourceRules.profile ▸ a.original a.before.runtime
    ¬ ∃ fn : Value a.before.types → Value a.before.types,
      ∀ x, (fun j => if j = 0 then x else fn x) ∈ R Fin.elim0 0 :=
  Proofs.no_selector a f site later

open Standard.Denotation.Whole (inputLaw pinned_input_iff)

theorem designated :
    a.realizes f (Development.runtime v) :=
  (realizes_iff a f _).mpr (Coverage.Inputs.designated a.batch f)

theorem pinned :
    inputLaw Development.pinned (meaning p) (a.installation f) :=
  (pinned_input_iff _ (Coverage.Inputs.batch a.batch f)).mpr
    ⟨⟨a, rfl⟩, fun b _ => designated b f⟩

end Reading

open Standard.Denotation.Whole (inputLaw)

theorem ready (p : Standard.Prepared t) {ts ms rs} (on : w.rules = some (rules p))
    (i : CheckedInstallation w s d pub) (src : d.val = .relations ts ms rs)
    (metadata : pub.metadata = ["eval"]) (absent : i.world.vacant (key "eval")) :
    ∃ x : Whole.Installation (contract p) i.extension s d pub, inputLaw Development.pinned (meaning p) x := by
  obtain ⟨u, e, Y, same, names, valid, after⟩ := justified p on src metadata i.justified
  let a : Reading p w i.world s d pub := ⟨on, u, same, e, names, absent, Y, valid, after, Syntax.read _, Syntax.read _⟩
  exact ⟨a.installation _, a.pinned _⟩

def reader (p : Standard.Prepared t) : Whole.InstallReaderAt (inputLaw Development.pinned (meaning p)) (some (rules p)) p.types :=
  fun {_ _ d pub} on _ i =>
    match d, i with
    | ⟨_, .relations ..⟩, i =>
      if h : pub.metadata = ["eval"] ∧ i.world.vacant (key "eval") then some ⟨ready p on i rfl h.1 h.2⟩
      else none
    | _, _ => none

/-- Both installations keep their own original operands and pinned
primitive laws. No ordinary success is reported for the refused mode. -/
def bundle (p : Standard.Prepared t) : Whole.Bundle (some (rules p)) p.types :=
  let nominal := Whole.Bundle.ofInstall (Whole.InstallReader.atTypes (Nominal.Mutual.Whole.Inputs.pinned? (owns p)) p.types)
  nominal.union (.ofInstall (reader p))

open Unfold.Written.Local (Selector)

/-- The reduction component cannot license a recursive definition.
A nominal fold always publishes scheme keys. All other recursive
groups may be proposed to the ordinary reader at their original scopes. -/
def selector (p : Standard.Prepared t) : Selector (rules p) :=
  let exceptional : Selector (policy t) := fun _ _ _ _ _ _ _ =>
    some ⟨fun ⟨_, e, _⟩ => Bool.noConfusion e.site, fun _ h => h.elim⟩
  exceptional.union (Selector.written.union (.global (.standard p)) rfl) rfl

def withOrdinary (p : Standard.Prepared t) : Whole.Bundle (some (rules p)) p.types :=
  (bundle p).union (Unfold.Written.Local.bundle (selector p) p.types)

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Written
