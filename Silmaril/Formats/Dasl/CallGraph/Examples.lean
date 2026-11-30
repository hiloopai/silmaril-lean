module

import Silmaril.Formats.Dasl.CallGraph.Thms

namespace Silmaril.Formats.Dasl.CallGraph.Fixture

private inductive Transfer where
  | direct | indirect | outside
  deriving DecidableEq

private def artifact : ByteArray := ByteArray.empty

private def digest : String := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

private theorem artifact_digest : artifactDigest artifact = digest := by
  unfold artifactDigest
  rw [show artifact.data.toList = [] from rfl, Crypto.SHA256.digest_empty]
  apply String.toList_injective
  simp [digest, UInt8.toNat_ofNat]

private def model : CallModel Transfer where
  modelId := "fixture-model"
  scopeId := "entry-region"
  admits bytes calls := bytes = artifact ∧ calls <+: [.direct, .indirect, .outside]
  inScope _ call := call ≠ .outside
  project
    | .direct => ⟨"entry", "0", .call, some "helper"⟩
    | .indirect => ⟨"entry", "1", .unknown, none⟩
    | .outside => ⟨"outside", "0", .tail, none⟩

private def finiteSite : Site := ⟨"entry", "0", .call, .finite, ["helper"]⟩
private def openSite : Site := ⟨"entry", "1", .unknown, .open, ["helper"]⟩

private def graph : Graph where
  provenance := ⟨digest, model.modelId, model.scopeId⟩
  nodes := [⟨"entry", "entry"⟩, ⟨"helper", "helper"⟩]
  sites := [finiteSite, openSite]

private theorem wellFormed : graph.WF := by
  refine ⟨by decide, .cons_cons ?_ (.singleton _), .cons_cons (Or.inr ⟨rfl, ?_⟩) (.singleton _), by decide⟩
  · show "entry" < "helper"
    rw [String.lt_iff_toList_lt]
    exact List.Lex.rel (by decide)
  · show "0" < "1"
    rw [String.lt_iff_toList_lt]
    exact List.Lex.rel (by decide)

example : fromDasl? (toDasl ⟨graph, wellFormed⟩ : Value) = some ⟨graph, wellFormed⟩ :=
  dasl_roundtrip _

example : graph.Covers (model.project .direct) := by decide
example : graph.Covers (model.project .indirect) := by decide
example : graph.Covers ⟨"entry", "1", .unknown, some "external:unlisted"⟩ := by decide
example : ¬ graph.Covers ⟨"entry", "0", .call, some "external:unlisted"⟩ := by decide
example : ¬ graph.Covers ⟨"entry", "0", .call, none⟩ := by decide
example : ¬ graph.Covers ⟨"entry", "1", .tail, none⟩ := by decide
example : ¬ graph.Covers ⟨"entry", "2", .unknown, none⟩ := by decide
example : ¬ graph.Covers (model.project .outside) := by decide
example : {graph with sites := [finiteSite, {openSite with targets := ["missing"]}]}.check = false := by
  let badSite := {openSite with targets := ["missing"]}
  have bad : ¬ badSite.WF graph.nodeIds := by decide
  rw [Graph.check, decide_eq_false_iff_not]
  intro valid
  exact bad (valid.2.2.2 badSite (by decide))

private theorem refines : Refines graph model artifact := by
  refine ⟨wellFormed, by rw [graph, CallModel.provenance, artifact_digest], ?_⟩
  intro calls call admitted member inScope
  have belongs : call ∈ [.direct, .indirect, .outside] := admitted.2.subset member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl
  · decide
  · decide
  · contradiction

example : model.projectTrace artifact [.direct, .indirect, .outside] =
    [model.project .direct, model.project .indirect] := rfl

example : model.outsideTrace artifact [.direct, .indirect, .outside] = [model.project .outside] := rfl

example : ∀ event ∈ model.projectTrace artifact [.direct, .indirect, .outside], graph.Covers event :=
  refines.prefix_covered ⟨rfl, List.prefix_rfl⟩

private def widened : Graph := {graph with sites := [{finiteSite with mode := .open}, openSite]}

private theorem widening : Widens widened graph := by
  refine ⟨⟨wellFormed.1, wellFormed.2.1, wellFormed.2.2.1, by decide⟩, rfl, ?_⟩
  intro site member
  simp only [graph, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨{finiteSite with mode := .open}, by decide, rfl, rfl, fun _ _ => trivial⟩
  · exact ⟨openSite, by decide, rfl, rfl, fun _ h => h⟩

example : Refines widened model artifact := refines.widen widening

end Silmaril.Formats.Dasl.CallGraph.Fixture
