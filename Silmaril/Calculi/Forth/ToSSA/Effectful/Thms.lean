module

public import Silmaril.Calculi.Forth.ToSSA.Effectful.Defs
public import Silmaril.Calculi.Forth.ToSSA.Thms
public import Silmaril.Calculi.Forth.Typed.Interpretation.Elgot
public import Silmaril.Calculi.Forth.Denotation.Tree.Thms
import Silmaril.Calculi.Forth.Premonoidal.Stack.Thms
import Silmaril.Proofs.Calculi.Forth.ToSSA.Effectful

/-! # The compiled term, the open Forth machine and its complete Elgot interpretation -/

public section
namespace Silmaril.Calculi.Forth.ToSSA.Effectful

open Typed Effects Isotope Isotope.LambdaSSA.Semantics Elgot

universe v
variable {A N P T W E : Type} {S : Spec A P T} {m : Type → Type v} [Monad m] [LawfulMonad m]
  {rules : Rules A N P} {ws : Code A N P} {i o : Shape T} {h : HandlerM m A P W}

/-- With the full faulting store this encoding loses no information. -/
theorem observe_full_injective :
    Function.Injective (observe (A := A) (W := W) Prod.mk) :=
  Proofs.observe_full_injective

section Faults
variable {report : Fault → Store A W → E}
  {k : Typed.Handler S (StateT W (ExceptT E m))}
  {instr : Erasure.Primitive (StateT W (ExceptT E m)) (Op S) A}
  (bad : StateT W (ExceptT E m) (Value A)) (f : Finite S rules.dict ws i o)
  (agree : Encodes report h k) (compat : Compatible rules.test k instr) (x : Stack S i) (w : W)
include agree compat

/-- Both sides are computations in the base monad. The source fold
passes raw replies to its continuation only on success. -/
theorem execute_agreement :
    ((execute bad instr (compile f) (encode x)).run w).run =
      observe report <$> f.execute rules.test h ⟨x.val, w⟩ :=
  Proofs.execute_agreement bad f agree compat x w

/-- For fixed raw code and primitive meaning, the target computation
is independent of the sorts, expansion certificate and opcode assignment. -/
theorem coherent {U : Type} {S' : Spec A P U} {i' o' : Shape U}
    {k' : Typed.Handler S' (StateT W (ExceptT E m))} {instr'}
    (bad' : StateT W (ExceptT E m) (Value A)) (g : Finite S' rules.dict ws i' o')
    (agree' : Encodes report h k') (compat' : Compatible rules.test k' instr')
    (y : Stack S' i') (same : x.val = y.val) :
    ((execute bad instr (compile f) (encode x)).run w).run =
      ((execute bad' instr' (compile g) (encode y)).run w).run := by
  rw [execute_agreement bad f agree compat, execute_agreement bad' g agree' compat',
    f.execute_unique g rules.test h, same]

/-- The typed cost bound suffices for the actual bounded Forth machine.
Any treatment of a suspended configuration gives the same result. -/
theorem runM_agreement {n : Nat} (hn : f.cost + 1 ≤ n)
    (resume : Config A N P W → m (Reply A W)) :
    ((execute bad instr (compile f) (encode x)).run w).run =
      observe report <$> (runM rules h n (.start ws x.val w) >>= Sum.elim pure resume) := by
  rw [f.resume_eq_execute h ⟨x.val, w⟩ hn resume]
  exact execute_agreement bad f agree compat x w

/-- Possible λSSA observations are exactly the images of the finite
runs of the independent open machine. No enabling assumption is needed. -/
theorem exec_iff (O : Support m) (z : Except E (Value A × W)) :
    O.returns ((execute bad instr (compile f) (encode x)).run w).run z ↔
      ∃ r, Exec rules (O.spec h) (.start ws x.val w) r ∧ observe report r = z := by
  rw [execute_agreement bad f agree compat, Proofs.returns_map]
  simp only [f.execute_iff O h]

/-- The open tree uses the primitive relation induced by the support.
This compares finite paths, without requiring iteration in the base monad. -/
theorem tree_returns_iff (O : Support m) (z : Except E (Value A × W)) :
    O.returns ((execute bad instr (compile f) (encode x)).run w).run z ↔
      ∃ r, Denotation.Returns (O.spec h) (Denotation.tree rules (.start ws x.val w)) r ∧
        observe report r = z := by
  simp only [Denotation.returns_iff]
  exact exec_iff bad f agree compat x w O z

/-- Empty support entails a reachable unanswered request in the source tree.
A nondeterministic tree can have both blocked and returning paths. -/
theorem no_result_blocks (O : Support m)
    (no : ∀ z, ¬ O.returns ((execute bad instr (compile f) (encode x)).run w).run z) :
    Denotation.MayBlock (O.spec h) (Denotation.tree rules (.start ws x.val w)) := by
  apply Proofs.no_exec_blocks f ⟨x.val, w⟩
  intro r hr
  exact no _ ((exec_iff bad f agree compat x w O _).mpr ⟨r, hr, rfl⟩)

variable [Iterate m] [LawfulElgotMonad m]

/-- Compilation agrees with the chosen unbounded solution on the original code. -/
theorem code_agreement :
    ((execute bad instr (compile f) (encode x)).run w).run =
      observe report <$> Denotation.code rules h ws ⟨x.val, w⟩ := by
  rw [f.code_eq_execute]
  exact execute_agreement bad f agree compat x w

/-- Run the original term against an input with an additional typed
suffix. The source machine sees the whole stack. -/
theorem code_frame {s : Shape T} (y : Stack S s) :
    ((execute bad instr (compile f) (encode (Premonoidal.Data.append x y))).run w).run =
      observe report <$> Denotation.code rules h ws ⟨x.val ++ y.val, w⟩ := by
  rw [← compile_frame f s, ← Premonoidal.Data.append_val x y]
  exact code_agreement bad (f.frame s) agree compat (Premonoidal.Data.append x y) w

theorem fold_tree_agreement :
    ((execute bad instr (compile f) (encode x)).run w).run =
      observe report <$> ITree.Interpret.fold (Denotation.eventHandler h)
        (Denotation.tree rules (.start ws x.val w)) := by
  rw [Denotation.fold_tree]
  exact code_agreement bad f agree compat x w

end Faults

/-- A handler reporting the fault and its entire final store preserves
and reflects each individual machine reply. -/
theorem full_exec_iff {k : Typed.Handler S (StateT W (ExceptT (Fault × Store A W) m))} {instr}
    (bad : StateT W (ExceptT (Fault × Store A W) m) (Value A)) (f : Finite S rules.dict ws i o)
    (agree : Encodes Prod.mk h k) (compat : Compatible rules.test k instr)
    (x : Stack S i) (w : W) (O : Support m) (r : Reply A W) :
    Exec rules (O.spec h) (.start ws x.val w) r ↔
      O.returns ((execute bad instr (compile f) (encode x)).run w).run (observe Prod.mk r) := by
  rw [exec_iff bad f agree compat]
  simp only [observe_full_injective.eq_iff, exists_eq_right]

/-- In the partial deterministic model, blocking is equivalent to
absence of a result. A reported fault counts as a result. -/
theorem optional_blocks_iff {g : HandlerM Option A P W} {report : Fault → Store A W → E}
    {k : Typed.Handler S (StateT W (ExceptT E Option))} {instr}
    (bad : StateT W (ExceptT E Option) (Value A)) (f : Finite S rules.dict ws i o)
    (agree : Encodes report g k) (compat : Compatible rules.test k instr) (x : Stack S i) (w : W) :
    ((execute bad instr (compile f) (encode x)).run w).run = none ↔
      Denotation.MayBlock (Support.optional.spec g) (Denotation.tree rules (.start ws x.val w)) := by
  rw [execute_agreement bad f agree compat]
  exact Option.map_eq_none_iff.trans (Proofs.optional_blocks f g ⟨x.val, w⟩)

section Safe
variable {k : Typed.Handler S (StateT W m)} {instr : Erasure.Primitive (StateT W m) (Op S) A}
  (bad : StateT W m (Value A)) (f : Finite S rules.dict ws i o)
  (agree : Typed.Open.Encodes h k) (compat : Compatible rules.test k instr) (x : Stack S i) (w : W)
include agree compat

/-- Use the shared fault-free primitive contract and ordinary state
transformer directly. The base monad can still block or branch. -/
theorem safe_agreement :
    Except.ok <$> (execute bad instr (compile f) (encode x)).run w =
      observe Prod.mk <$> f.execute rules.test h ⟨x.val, w⟩ :=
  Proofs.safe_agreement bad f agree compat x w

theorem safe_exec_iff (O : Support m) (r : Reply A W) :
    Exec rules (O.spec h) (.start ws x.val w) r ↔
      O.returns (Except.ok <$> (execute bad instr (compile f) (encode x)).run w) (observe Prod.mk r) := by
  rw [safe_agreement bad f agree compat, Proofs.returns_map]
  simp only [observe_full_injective.eq_iff, exists_eq_right, f.execute_iff O h]

theorem safe_code_agreement [Iterate m] [LawfulElgotMonad m] :
    Except.ok <$> (execute bad instr (compile f) (encode x)).run w =
      observe Prod.mk <$> Denotation.code rules h ws ⟨x.val, w⟩ := by
  rw [f.code_eq_execute]
  exact safe_agreement bad f agree compat x w

end Safe
end Silmaril.Calculi.Forth.ToSSA.Effectful
