module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Runtime.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.RuntimeEffectiveness.Defs
public import Mathlib.Computability.Halting
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Runtime.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.RuntimeEffectiveness.Thms
import Mathlib.Computability.Primrec.List

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

theorem not_computable_busyBeaver_bound {input : Nat} {compile : Nat.Partrec.Code → List Bool}
    (compileComputable : Computable compile)
    (compileExact : ∀ code, ∃ term, decode (compile code) = some term ∧ Closed term ∧
      ((code.eval input).Dom ↔ Halts term))
    (boundedComputable : Computable (fun query : List Bool × Nat =>
      (haltBitsWithin query.2 query.1).isSome))
    {bound : Nat → Nat} (upper : ∀ n, busyBeaver n ≤ bound n) : ¬ Computable bound := by
  intro boundComputable
  let query (code : Nat.Partrec.Code) := (compile code, bound (compile code).length)
  have queryComputable : Computable query :=
    compileComputable.pair (boundComputable.comp (Primrec.list_length.to_comp.comp compileComputable))
  have testComputable : Computable (fun code => (haltBitsWithin (query code).2 (query code).1).isSome) :=
    boundedComputable.comp queryComputable
  have pred : ComputablePred (fun code => (haltBitsWithin (query code).2 (query code).1).isSome = true) :=
    Computable.computablePred (testComputable.of_eq fun code => by
      cases (haltBitsWithin (query code).2 (query code).1).isSome <;> rfl)
  refine ComputablePred.halting_problem input (pred.of_eq fun code => ?_)
  obtain ⟨term, decoded, _, exactHalting⟩ := compileExact code
  change (haltBitsWithin (bound (compile code).length) (compile code)).isSome = true ↔ _
  rw [haltBitsWithin_of_busyBeaver_le_iff le_rfl (upper (compile code).length)]
  constructor
  · rintro ⟨candidate, candidateDecoded, halts⟩
    have same : term = candidate := Option.some.inj (decoded.symm.trans candidateDecoded)
    exact exactHalting.mpr (same ▸ halts)
  · intro halts
    exact ⟨term, decoded, exactHalting.mp halts⟩

theorem haltBitsWithin_isSome_iff {bits : List Bool} {fuel : Nat} :
    (haltBitsWithin fuel bits).isSome = true ↔ HaltsWithin bits fuel := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨steps, result⟩, run⟩
    obtain ⟨term, decoded, budget, halted⟩ := haltBitsWithin_eq_some_iff.mp run
    exact ⟨term, steps, result, decoded, budget, halted⟩
  · rintro ⟨term, steps, result, decoded, budget, halted⟩
    exact ⟨(steps, result), haltBitsWithin_eq_some_iff.mpr ⟨term, decoded, budget, halted⟩⟩

theorem computable_haltBitsWithin_isSome :
    Computable (fun query : List Bool × Nat => (haltBitsWithin query.2 query.1).isSome) := by
  obtain ⟨test, computable, spec⟩ := ComputablePred.computable_iff.mp computable_haltsWithin
  refine computable.of_eq (fun query => Bool.eq_iff_iff.mpr ?_)
  exact (Iff.of_eq (congrFun spec query).symm).trans haltBitsWithin_isSome_iff.symm

private theorem compiler_toLambda_eq (term : Term) :
    Compiler.toLambda term = toCSLib term := by
  induction term <;> simp_all [Compiler.toLambda, toCSLib]

private theorem compiler_halts_iff_wordHalts (bits : List Bool) :
    Compiler.Halts bits ↔ WordHalts bits := by
  simp only [Compiler.Halts, Compiler.Normalizes, WordHalts, compiler_toLambda_eq]
  constructor
  · rintro ⟨term, decoded, closed, normal, steps, hn⟩
    exact ⟨term, normal, decoded, closed, steps, hn⟩
  · rintro ⟨term, normal, decoded, closed, steps, hn⟩
    exact ⟨term, decoded, closed, normal, steps, hn⟩

private theorem compile_exact_decoded (code : Nat.Partrec.Code) :
    ∃ term, decode (Compiler.compile code 0) = some term ∧ Closed term ∧
      ((code.eval 0).Dom ↔ Halts term) := by
  obtain ⟨term, decoded, closed⟩ := Compiler.compile_decodes code 0
  refine ⟨term, decoded, closed, (Compiler.compile_exact code 0).trans ?_⟩
  rw [compiler_halts_iff_wordHalts, wordHalts_iff_decoded_halts, decoded]
  simp

theorem no_computable_busyBeaver_upper_bound :
    ¬ ∃ bound : Nat → Nat, Computable bound ∧ ∀ n, busyBeaver n ≤ bound n := by
  rintro ⟨bound, computable, upper⟩
  have compileComputable : Computable (fun code : Nat.Partrec.Code => Compiler.compile code 0) :=
    Compiler.compile_computable.comp Computable.id (Computable.const 0)
  exact not_computable_busyBeaver_bound compileComputable compile_exact_decoded
    computable_haltBitsWithin_isSome upper computable

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
