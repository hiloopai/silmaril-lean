module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Thms
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Search.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Search.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Logical.Words
import Mathlib.Computability.Halting

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Proofs

open Nat.Partrec (Code)

abbrev WordPair := List Bool × List Bool

/-- Represent a partial recursive search on a quoted word pair by a natural-number code. -/
private theorem exists_pairCode {β : Type} [Primcodable β] {search : WordPair → Part β}
    (hSearch : Partrec search) :
    ∃ c : Code, ∀ words : WordPair, c.eval (Encodable.encode words) = (search words).map Encodable.encode := by
  let decodePair (n : Nat) := (Encodable.decode (α := WordPair) n).getD ([], [])
  have hDecode : Computable decodePair := Computable.decode.option_getD (Computable.const ([], []))
  have h := (hSearch.comp hDecode).map (Computable.encode.comp Computable.snd).to₂
  obtain ⟨c, hCode⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨c, fun words => ?_⟩
  rw [hCode]
  simp only [decodePair, Encodable.encodek, Option.getD_some]

theorem exists_orCode :
    ∃ c : Code, ∀ words : WordPair,
      c.eval (Encodable.encode words) = (Search.dovetailHalting words).map Encodable.encode :=
  exists_pairCode Search.partrec_dovetailHalting

theorem exists_andCode :
    ∃ c : Code, ∀ words : WordPair,
      (c.eval (Encodable.encode words)).Dom ↔ (WordHalts words.1 ∧ WordHalts words.2) := by
  let search : WordPair → Part Nat :=
    fun words => (haltingSearch words.1).bind fun _ => haltingSearch words.2
  have hSearch : Partrec search :=
    (partrec_haltingSearch.comp Computable.fst).bind
      (partrec_haltingSearch.comp (Computable.snd.comp Computable.fst)).to₂
  obtain ⟨c, hc⟩ := exists_pairCode hSearch
  refine ⟨c, fun words => ?_⟩
  rw [hc]
  change (search words).Dom ↔ _
  simp [search, Part.bind_dom, haltingSearch_dom]

theorem compilePair_computable (code : Code) :
    Computable (fun words : WordPair => Compiler.compile code (Encodable.encode words)) :=
  Compiler.compile_computable.comp (Computable.const code) Computable.encode

private theorem compileZero_computable : Computable (fun c : Code => Compiler.compile c 0) :=
  Compiler.compile_computable.comp Computable.id (Computable.const 0)

theorem not_re_wordHalts_complement : ¬ REPred (fun word => ¬ WordHalts word) := by
  intro h
  have hPullback : REPred (fun c => ¬ WordHalts (Compiler.compile c 0)) :=
    Partrec.comp h compileZero_computable
  exact ComputablePred.halting_problem_not_re 0
    (hPullback.of_eq (fun c => (compile_wordHalts c 0).not.symm))

theorem no_computable_not (transform : List Bool → List Bool) (hComp : Computable transform)
    (hExact : ∀ word, ValidWord word → (WordHalts (transform word) ↔ ¬ WordHalts word)) :
    False := by
  have hPullback : REPred (fun c => WordHalts (transform (Compiler.compile c 0))) :=
    Partrec.comp re_halts (hComp.comp compileZero_computable)
  apply ComputablePred.halting_problem_not_re 0 (hPullback.of_eq (fun c => ?_))
  exact (hExact _ (Compiler.compile_decodes c 0)).trans (compile_wordHalts c 0).not.symm

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Proofs
