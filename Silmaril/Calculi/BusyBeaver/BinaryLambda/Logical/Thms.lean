module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Unary.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Search.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Logical.Transformers
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Logical.Rice
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Logical.Words

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical

open Nat.Partrec (Code)

/-- The fixed-input compiler's halting predicate agrees with canonical closed-word halting. -/
theorem compiler_halts_iff_wordHalts (word : List Bool) : Compiler.Halts word ↔ WordHalts word :=
  Proofs.compiler_halts_iff_wordHalts word

theorem churchDomain_encode (term : Term) (input : Nat) :
    ChurchDomain (encode term) input ↔ Halts (.app term (Compiler.churchNumeral input)) :=
  Proofs.churchDomain_encode term input

private noncomputable def orCode : Code := Classical.choose Proofs.exists_orCode

private theorem orCode_dom (words : List Bool × List Bool) :
    (orCode.eval (Encodable.encode words)).Dom ↔ WordHalts words.1 ∨ WordHalts words.2 := by
  rw [orCode, Classical.choose_spec Proofs.exists_orCode words]
  exact Search.dovetailHalting_dom words

/-- Transform a pair of words into a closed disjunction program. At each stage
the underlying certificate search uses the same index for the two words. -/
noncomputable def compileOr (words : List Bool × List Bool) : List Bool :=
  Compiler.compile orCode (Encodable.encode words)

theorem compileOr_computable : Computable compileOr := Proofs.compilePair_computable _

theorem compileOr_valid (words : List Bool × List Bool) : ValidWord (compileOr words) :=
  Compiler.compile_decodes _ _

theorem compileOr_exact (words : List Bool × List Bool) :
    WordHalts (compileOr words) ↔ WordHalts words.1 ∨ WordHalts words.2 :=
  (Proofs.compile_wordHalts _ _).symm.trans (orCode_dom words)

/-- A single BLC program that runs fair certificate search on the two bit-list
quotations supplied as the Church numeral of their encoded pair. -/
noncomputable def orProgram : Term := Compiler.compileUnary orCode

theorem orProgram_closed : Closed orProgram := Compiler.compileUnary_closed _

theorem orProgram_exact (words : List Bool × List Bool) :
    Halts (.app orProgram (Compiler.churchNumeral (Encodable.encode words))) ↔
      WordHalts words.1 ∨ WordHalts words.2 :=
  (Compiler.compileUnary_exact orCode _).symm.trans (orCode_dom words)

private noncomputable def andCode : Code := Classical.choose Proofs.exists_andCode

private theorem andCode_dom (words : List Bool × List Bool) :
    (andCode.eval (Encodable.encode words)).Dom ↔ WordHalts words.1 ∧ WordHalts words.2 :=
  Classical.choose_spec Proofs.exists_andCode words

/-- Transform a pair of words into a closed conjunction program by searching
for a halting certificate on each input in sequence. -/
noncomputable def compileAnd (words : List Bool × List Bool) : List Bool :=
  Compiler.compile andCode (Encodable.encode words)

theorem compileAnd_computable : Computable compileAnd := Proofs.compilePair_computable _

theorem compileAnd_valid (words : List Bool × List Bool) : ValidWord (compileAnd words) :=
  Compiler.compile_decodes _ _

theorem compileAnd_exact (words : List Bool × List Bool) :
    WordHalts (compileAnd words) ↔ WordHalts words.1 ∧ WordHalts words.2 :=
  (Proofs.compile_wordHalts _ _).symm.trans (andCode_dom words)

/-- A single BLC program that searches for both certificates on a quoted word pair. -/
noncomputable def andProgram : Term := Compiler.compileUnary andCode

theorem andProgram_closed : Closed andProgram := Compiler.compileUnary_closed _

theorem andProgram_exact (words : List Bool × List Bool) :
    Halts (.app andProgram (Compiler.churchNumeral (Encodable.encode words))) ↔
      WordHalts words.1 ∧ WordHalts words.2 :=
  (Compiler.compileUnary_exact andCode _).symm.trans (andCode_dom words)

/-- The complement of closed-word halting has no semidecider. -/
theorem not_re_wordHalts_complement : ¬ REPred (fun word => ¬ WordHalts word) :=
  Proofs.not_re_wordHalts_complement

/-- Uniform computable negation is impossible even with a specification required only
on valid closed input words and with arbitrary binary output words. -/
theorem no_computable_not (transform : List Bool → List Bool) (hComp : Computable transform)
    (hExact : ∀ word, ValidWord word → (WordHalts (transform word) ↔ ¬ WordHalts word)) :
    False := Proofs.no_computable_not transform hComp hExact

/-- Every Church-input halting domain is represented by a partial-recursive code. -/
theorem exists_churchDomain_code (word : List Bool) :
    ∃ c : Code, ∀ n, (c.eval n).Dom ↔ ChurchDomain word n :=
  Proofs.exists_churchDomain_code word

/-- Rice's theorem for Church-input halting domains. A computable classifier for
a domain-extensional property is constant on all valid closed BLC words. -/
theorem rice_domain {p : List Bool → Prop} (hExt : DomainExtensional p)
    {test : List Bool → Bool} (hComp : Computable test)
    (hSpec : ∀ word, ValidWord word → (test word = true ↔ p word))
    {left right : List Bool} (hLeft : ValidWord left) (hRight : ValidWord right) :
    p left ↔ p right := Proofs.rice_domain hExt hComp hSpec hLeft hRight

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical
