module

import Silmaril.ProofFormats.Alethe.Convention.Thms
meta import Silmaril.ProofFormats.Alethe.Convention.Thms

namespace Silmaril.ProofFormats.Alethe.Convention.Examples

open Silmaril.Consequence (Line)
open Silmaril.Consequence.Resolution
open Silmaril.Logic
open Silmaril.Logic.Institution
open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Uflia

private abbrev A : Signature Unit := ⟨fun _ _ _ => Unit⟩
private def x : Term A .int := .app (.uf (inputs := Fin.elim0) ()) (fun i => Fin.elim0 i)
private def lower : Formula A := .app .le (Fin.cases (Term.integer 0) (fun _ => x))
private def upper : Formula A := .app .le (Fin.cases x (fun _ => Term.integer 10))
private def bounds : Formula A := .app .and (Fin.cases lower (fun _ => upper))
private abbrev background : Set (Formula A) := {bounds}

private def source (theoremQuery : Bool) : Smt.Uflia.Convention.Problem A background :=
  ⟨[], if theoremQuery then .theoremhood upper else .satisfiability⟩

private def lowerTree : SE := .list [.atom "<=", .atom "0", .atom "x"]
private def upperTree : SE := .list [.atom "<=", .atom "x", .atom "10"]
private def boundsTree : SE := mkAnd [lowerTree, upperTree]

private def emit (theoremQuery : Bool) : List SE :=
  if theoremQuery then [boundsTree, neg upperTree] else [boundsTree]

private def valuation (M : Model A) (t : SE) : Prop :=
  if t = lowerTree then M.Holds lower else M.Holds upper

private theorem lowerTree_holds (M : Model A) : Holds (valuation M) lowerTree ↔ M.Holds lower := by
  change valuation M lowerTree ↔ _
  simp [valuation]

private theorem upperTree_holds (M : Model A) : Holds (valuation M) upperTree ↔ M.Holds upper := by
  change valuation M upperTree ↔ _
  have distinct : upperTree ≠ lowerTree := by decide
  simp [valuation, distinct]

private theorem preserves (b : Bool) : PreservesModels (source b) (emit b) := by
  intro M hM
  have h : M.Holds bounds := hM bounds (by
    have hb : bounds ∈ background ∪ (source b).localSentences :=
      Or.inl (Set.mem_singleton _)
    cases b
    · exact hb
    · exact Set.mem_insert_of_mem _ hb)
  change (M.eval lower && M.eval upper) = true at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hb : Holds (valuation M) boundsTree :=
    ⟨(lowerTree_holds M).2 hl, (upperTree_holds M).2 hu, trivial⟩
  cases b
  · exact ⟨valuation M, fun φ hφ => (List.mem_singleton.mp hφ).symm ▸ hb⟩
  · have hneg : M.Holds (Smt.Uflia.Convention.neg upper) :=
      hM _ (Set.mem_insert _ _)
    have hn : Holds (valuation M) (neg upperTree) :=
      (Smt.Uflia.Convention.holds_neg M upper).1 hneg ∘ (upperTree_holds M).1
    refine ⟨valuation M, fun φ hφ => ?_⟩
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact hb
    · exact (List.mem_singleton.mp hφ).symm ▸ hn

private def proof : List UInt8 := "(assume a0 (and (<= 0 x) (<= x 10)))
(assume a1 (not (<= x 10)))
(step t0 (cl (<= x 10)) :rule and :premises (a0) :args (1))
(step t1 (cl) :rule resolution :premises (t0 a1) :args ((<= x 10) true))".toUTF8.toList

-- Replay the indexed lines in the kernel, independently of text decoding.
private def lines : List (Line Rule Clause) :=
  [.assume [boundsTree], .assume [neg upperTree],
   .infer (.andElim 1) [upperTree] [0], .infer (.resolution [(upperTree, true)]) [] [2, 1]]

theorem bounds_entail_upper : (source true).Valid := by
  apply (source true).valid_of_refutation (Smt.Uflia.Convention.negationComplete (source true))
  apply (reduction source emit preserves).sound true
  intro assertions h
  change assertions ∈ ({emit true} : Set (List SE)) at h
  obtain rfl := Set.mem_singleton_iff.mp h
  exact finish_unsat (checked := emit true) (lines := lines) (by rfl)

private noncomputable def result (b : Bool) :
    (room A).CertifiedResult ((source b).refutation Smt.Uflia.Convention.neg) :=
  Room.checkUnsat (fun b => (source b).refutation Smt.Uflia.Convention.neg)
    (checker source emit preserves) b proof

example {b : Bool} (h : (checker source emit preserves).check b proof = true) :
    result b = some (.unsat ((checker source emit preserves).sound h)) := by
  simp [result, Room.checkUnsat, SoundChecker.certify, h]
  rfl

-- The byte checker accepts the theorem refutation and rejects it for the SAT query.
#guard (checker source emit preserves).check true proof
#guard !(checker source emit preserves).check false proof

end Silmaril.ProofFormats.Alethe.Convention.Examples
