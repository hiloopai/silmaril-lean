module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Parser
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Environment

/-! # Behavior of Tromp's 210-bit Dagstuhl interpreter -/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl

open PaperExamples

/-- The interpreter returns the environment-taking identity and the Nil terminator. -/
theorem identity_nil :
    HaltsIn (interpret pair identityBits nil) 34 (tupleBody (.lam identity) nil) :=
  Proofs.identity_nil

/-- The same identity prefix consumes exactly its own code, preserving two further bits. -/
theorem identity_residual :
    HaltsIn (interpret pair identityBits (streamPrefix [true, false] nil)) 34
      (tupleBody (.lam identity) (streamPrefix [true, false] nil)) :=
  Proofs.identity_residual

/-- A finite trace exposes the pair even when the residual is Ω. -/
theorem identity_opaque :
    runFor 34 (interpret pair identityBits omega) = some (tupleBody (.lam identity) omega) :=
  Proofs.identity_opaque

/-- Index `1` selects the head of the tail of its environment. -/
theorem successor_index :
    HaltsIn (interpret pair (encode (.var 1)) nil) 32
      (tupleBody (.lam (.app (.app (.var 0) falseTerm) trueTerm)) nil) :=
  Proofs.successor_index

/-- An application prefix decodes and the resulting application of identities normalizes. -/
theorem application_example :
    HaltsIn (interpret pair (encode (.app identity identity)) nil) 83
      (tupleBody (.lam identity) nil) :=
  Proofs.application_example

/-- The parser result takes an environment even when the source has free indices. -/
theorem parserClosure_closed (term : Term) : Closed (parserClosure term) :=
  Proofs.parserClosure_closed term

/-- Every encoded source reaches its continuation with the corresponding
parser closure and the original residual, even for open source syntax. -/
theorem encode_reduces (term : Term) {continuation tail : Term}
    (hc : Closed continuation) (ht : Closed tail) :
    BetaSteps (interpret continuation (encode term) tail)
      (.app (.app continuation (parserClosure term)) tail) :=
  Proofs.encode_reduces term hc ht

/-- Any bit prefix placed in front of a closed residual is closed. -/
theorem streamPrefix_closed (bits : List Bool) {tail : Term} (ht : Closed tail) :
    Closed (streamPrefix bits tail) := Proofs.streamPrefix_closed bits ht

/-- The explicit projection retrieves the expected entry from a binding list. -/
theorem selectBinding_foldr {entries : List Term} {n : Nat} {entry tail : Term}
    (h : entries[n]? = some entry) (he : ∀ value ∈ entries, Closed value) (ht : Closed tail) :
    BetaSteps (selectBinding n (entries.foldr tupleBody tail)) entry :=
  Proofs.selectBinding_foldr h he ht

/-- Prefixing concatenated bits splits at the concatenation boundary. -/
theorem streamPrefix_append (bits suffix : List Bool) (tail : Term) :
    streamPrefix (bits ++ suffix) tail = streamPrefix bits (streamPrefix suffix tail) :=
  Proofs.streamPrefix_append bits suffix tail

/-- Encoding a source term and executing the exact interpreter reaches the
continuation applied to the source's environment abstraction and the original
residual. The source term may have free indices. -/
theorem encode_reduces_environment (term : Term) {continuation tail : Term}
    (hc : Closed continuation) (ht : Closed tail) :
    BetaSteps (interpret continuation (encode term) tail)
      (.app (.app continuation (abstractEnvironment term)) tail) :=
  Proofs.encode_reduces_environment term hc ht

/-- Source variables already in scope keep their indices. -/
theorem withEnvironment_eq_of_scoped (term : Term) (depth : Nat) (h : WellScoped depth term) :
    withEnvironment depth term = term := Proofs.withEnvironment_eq_of_scoped term depth h

/-- Dagstuhl Theorem 1 for closed continuations and residuals. -/
theorem closed_encode_reduces {term continuation tail : Term} (hm : Closed term)
    (hc : Closed continuation) (ht : Closed tail) :
    BetaSteps (interpret continuation (encode term) tail) (.app (.app continuation (.lam term)) tail) := by
  have eq : abstractEnvironment term = .lam term := congrArg Term.lam (withEnvironment_eq_of_scoped term 0 hm)
  simpa only [eq] using encode_reduces_environment term hc ht

/-- A successful codec prefix parse identifies the prefix consumed by `E`.
The suffix bits and final residual are passed to the continuation as one stream. -/
theorem parsePrefix_reduces {bits suffix : List Bool} {term continuation tail : Term}
    (h : parsePrefix bits = some (term, suffix)) (hc : Closed continuation) (ht : Closed tail) :
    BetaSteps (interpret continuation bits tail)
      (.app (.app continuation (abstractEnvironment term)) (streamPrefix suffix tail)) :=
  Proofs.parsePrefix_reduces h hc ht

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl
