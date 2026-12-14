module

public import Silmaril.Calculi.Forth.ToSSA.Thms
public import Silmaril.Calculi.Forth.ToSSA.Assignment
public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Framing
import Silmaril.Proofs.Calculi.Forth.ToSSA.Assignment

/-! # λSSA interpretation of the premonoidal Forth arrow in Kleisli categories -/

public section
namespace Silmaril.Calculi.Forth.ToSSA

open Typed Isotope Isotope.LambdaSSA.Semantics Premonoidal

variable {A N P T : Type} {S : Spec A P T} {m : Type → Type} [Monad m]
  {d : Dictionary A N P} {ws : Code A N P} {i o s : Shape T}

theorem unpack_encode [∀ t a, Decidable (S.cell t a)] (x : Stack S i) :
    unpack S i (encode x) = some x :=
  Proofs.unpack_encode x

theorem encode_unpack [∀ t a, Decidable (S.cell t a)] {v : Value A} {x : Stack S i}
    (hu : unpack S i v = some x) : encode x = v :=
  Proofs.encode_unpack hu

theorem assignment_compatible [∀ t a, Decidable (S.cell t a)] (test : A → Bool)
    (h : Concrete.Prefix S m) (bad : m (Value A)) :
    Compatible test (Concrete.handler h) (assignment test h bad) :=
  Proofs.compatible test h bad

variable [LawfulMonad m] {test : A → Bool} {h : Concrete.Prefix S m}
  {instr : Erasure.Primitive m (Op S) A} (bad : m (Value A))

/-- Compare with the actual premonoidal fold specialized to Kleisli. -/
theorem kleisli_agreement (f : Finite S d ws i o)
    (compat : Compatible test (Concrete.handler h) instr) (x : Stack S i) :
    execute bad instr (compile f) (encode x) =
      encode <$> (show m (Stack S o) from ((Concrete.model test h).denote f).of x) := by
  rw [Concrete.agreement]
  exact execute_eq bad f compat x

/-- The original term can be run on an extended input. Effects are
unchanged and the suffix is restored on every result. -/
theorem execute_frame (f : Finite S d ws i o) (compat : Compatible test (Concrete.handler h) instr)
    (x : Stack S i) (y : Stack S s) :
    execute bad instr (compile f) (encode (Data.append x y)) =
      (fun z => encode (Data.append z y)) <$> f.denote test (Concrete.handler h) x := by
  rw [← compile_frame f s, execute_eq bad (f.frame s) compat, Concrete.denote_frame]
  simp

end Silmaril.Calculi.Forth.ToSSA
