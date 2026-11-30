module

public import Silmaril.Computability.BusyBeaver.ZFC549.Checker.Defs
public import Silmaril.Logic.SetTheory.Inductive.Classical
import Silmaril.Proofs.Computability.BusyBeaver.WadeChecker

public section

namespace Silmaril.Computability.BusyBeaver.ZFC549.Checker

open Logic.SetTheory.Inductive

/-- The source's Cantor numbering recovers the unpacked natural. -/
theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n :=
  Proofs.pair_unpair n

/-- Unpacking recovers both coordinates in source order. -/
theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) :=
  Proofs.unpair_pair a b

/-- All four command fields and the raw continuation survive packing. -/
theorem decode_pack (cmd : Command) (rest : Nat) : decode (pack cmd rest) = (cmd, rest) :=
  Proofs.decode_pack cmd rest

/-- Every natural encodes exactly the command fields and continuation obtained by decoding it. -/
theorem pack_decode (code : Nat) : pack (decode code).1 (decode code).2 = code :=
  Proofs.pack_decode code

/-- The payload supplies enough fuel for every continuation within a candidate. -/
theorem checkCandidate_ne_outOfFuel (code : Nat) (stack : Stack) :
    checkCandidate code stack ≠ .outOfFuel :=
  Proofs.checkCandidate_ne_outOfFuel code stack

/-- The executable candidate checker accepts exactly the finite hit traces of the covered slice. -/
theorem checkCandidate_hit_iff (code : Nat) (stack last : Stack) :
    checkCandidate code stack = .hit last ↔ CandidateHits code stack last :=
  Proofs.checkCandidate_hit_iff code stack last

/-- The formula numbering is injective for the primitive syntax. -/
theorem encode_injective {p q : Formula} (h : p.encode = q.encode) : p = q :=
  Proofs.encode_injective h

/-- The two calls to `cons` in `wim` produce the encoded implication in stack order. -/
theorem wim_push_push (stack : Stack) (minor conclusion : Nat) :
    ((stack.push minor).push conclusion).wim =
      stack.push (pair 2 (pair conclusion minor)) :=
  Proofs.wim_push_push stack minor conclusion

/-- With counter 1, the final clause uses the two operands below the provisional top. -/
theorem finalClause_detachment (conclusion minor major : Nat) (stack : Stack) :
    finalClause 1 conclusion minor major stack =
      let (p, tail) := unpair stack.tail
      let (q, rest) := unpair tail
      ⟨if detachmentMatches p q conclusion then conclusion else 0, rest⟩ :=
  Proofs.finalClause_detachment conclusion minor major stack

/-- With a larger counter, the final clause uses candidate parameters and preserves the tail. -/
theorem finalClause_overflow {counter : Nat} (h : 1 < counter)
    (conclusion minor major : Nat) (stack : Stack) :
    finalClause counter conclusion minor major stack =
      ⟨if detachmentMatches minor major conclusion then conclusion else 0, stack.tail⟩ :=
  Proofs.finalClause_overflow h conclusion minor major stack

/-- Opcode 16 consumes the incoming minor and major premises and tests the adjusted conclusion. -/
theorem step_detachment (p1 p2 p3 : Nat) (stack : Stack) :
    step ⟨16, p1, p2, p3⟩ stack =
      let (major, rest) := unpair stack.tail
      let conclusion := safety p1 p3
      some ⟨if detachmentMatches stack.top major conclusion then conclusion else 0, rest⟩ :=
  Proofs.step_detachment p1 p2 p3 stack

/-- An over-range opcode does not consume the incoming operands. -/
theorem step_overflow (cmd : Command) (stack : Stack) (h : 16 < cmd.opcode) :
    step cmd stack =
      let conclusion := safety cmd.param1 cmd.param3
      let minor := safety cmd.param2 cmd.param3
      some ⟨if detachmentMatches minor cmd.param3 conclusion then conclusion else 0,
            pair stack.top stack.tail⟩ :=
  Proofs.step_overflow cmd stack h

/-- A concrete over-range payload reaches the code-1 test under source assignment semantics. -/
theorem overflow_candidate_hit :
    checkCandidate (pack ⟨17, 1, 0, 12⟩ 0) ⟨0, 0⟩ = .hit ⟨1, 0⟩ :=
  Proofs.overflow_candidate_hit

/-- The numeric matcher succeeds exactly on a major implication with the specified operands. -/
theorem detachmentMatches_iff {minor major conclusion : Formula} :
    detachmentMatches minor.encode major.encode conclusion.encode = true ↔
      major = .imp minor conclusion :=
  Proofs.detachmentMatches_iff

/-- A successful match between encoded formulas with genuine premise derivations reconstructs
an implication elimination in Silmaril's scoped calculus. -/
theorem native_detachment {n : Nat} {Ax : Classical.AxiomFamily}
    {Γ : List (Logic.SetTheory.Inductive.Formula n)}
    (ρ : Nat → Fin n) {minor major conclusion : Formula}
    (h : detachmentMatches minor.encode major.encode conclusion.encode = true)
    (dminor : Classical.Derivation Ax Γ (minor.lower ρ))
    (dmajor : Classical.Derivation Ax Γ (major.lower ρ)) :
    Nonempty (Classical.Derivation Ax Γ (conclusion.lower ρ)) :=
  Proofs.native_detachment ρ h dminor dmajor

end Silmaril.Computability.BusyBeaver.ZFC549.Checker
