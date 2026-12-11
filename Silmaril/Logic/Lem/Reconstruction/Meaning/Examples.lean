module

public import Silmaril.Logic.Lem.Reconstruction.Meaning.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Reconstruct a reversed import, then interpret a client's assertion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Meaning.Examples
open Elaboration
open scoped Shallow
set_option maxRecDepth 4096

def library := lem_files% [
  "relay.lem" => "import Choice module R = Choice",
  "choice.lem" => "val pick : forall 'a. 'a -> 'a -> 'a
                   let pick x y = y
                   assert first : pick false true"]

def client := lem_files% ["client.lem" =>
  "import Relay let flag = Relay.R.pick true false assert second : flag"]

def base := lem_standard% library .hol
def next := lem_resume% base client

theorem linked : Standard.linkSources .hol _ = .ok base :=
  library.standard_ok (by decide +kernel)

theorem resumed : Standard.linkAfter base _ = .ok next :=
  client.resume_ok base (by decide +kernel)

theorem schedule : Scheduling.Schedule [] base.source.inputs (eraseBuild base.development).order :=
  (linkSources_meaning linked).2.1

theorem continues : Development.Continues base.development next.development :=
  (linkAfter_meaning resumed).1

def candidate := eraseBuild next.development
abbrev texts {ss} (_ : Standard.Linked .hol ss) := ss

theorem grammar : List.Forall₂ FileGrammar (texts next) next.source.inputs := parseSources_iff.mp next.source.parsed
theorem typed : candidate.Typed next.prepared.rules.target next.source.inputs := build_typed next.development

def recovered := candidate.standard next.prepared grammar typed

theorem exact_result : recovered = next :=
  (candidate.standard_eq grammar typed next.source).mpr rfl

theorem order : candidate.order.map (·.filename) = ["choice.lem", "relay.lem", "client.lem"] :=
  by decide +kernel

def pick := lem_export% recovered.development ["Relay", "R", "pick"]
  ⟨1, .arr (.param 0) (.arr (.param 0) (.param 0))⟩

theorem equation (A : HOL.Pointed) (x y : A.carrier) : (lem_at% pick [A]) x y = y := by lem_rfl

def second := lem_goal% recovered.development ["Client", "second"]

theorem projected : goal second.claim ∈ (candidate.link typed).goals := by
  rw [candidate.link_recover typed]
  exact List.mem_map_of_mem (List.mem_of_find?_eq_some second.found)

theorem refuted : ¬second.Holds := by
  lem_show ¬ ∀ (δ : Core.TyEnv 0) (_ : @Core.Env 0 0 recovered.development.world.types δ Fin.elim0), false = true
  exact fun h => Bool.noConfusion (h Fin.elim0 (fun i => i.elim0))

theorem invalid : ¬(Development.isabelle.I.obj recovered.signature).Entails ∅
    (ToIsabelle.translate second.claim.sentence) := by
  have e := (obligation_targets recovered.development second.claim).2
  exact fun h => refuted ((Development.obligation_origin second.claim).mpr (e.mp h))

end Silmaril.Logic.Lem.Reconstruction.Meaning.Examples
