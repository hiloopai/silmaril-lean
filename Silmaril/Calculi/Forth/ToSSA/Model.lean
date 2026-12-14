module

public import Silmaril.Calculi.Forth.ToSSA.Defs
public import Silmaril.Calculi.Forth.Premonoidal.Stack.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs

/-! # Local agreement of Forth and λSSA instructions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ToSSA

open Typed Isotope Isotope.LambdaSSA.Semantics

universe v
variable {A N P T : Type} {S : Spec A P T} {m : Type → Type v} [Monad m]

def decision (b : Bool) : Value A := if b then .inl .unit else .inr .unit

def encode {i : Shape T} (x : Stack S i) : Value A := pack x.val

/-- The reply on the declared prefix determines the Forth handler on
every tail. Only the λSSA opcode for that prefix may perform effects.
No agreement is required on malformed inputs. -/
structure Compatible (test : A → Bool) (h : Handler S m)
    (instr : Erasure.Primitive m (Op S) A) : Prop where
  lit (a) : instr (.lit a) .unit = pure (.atom a)
  flag (t) (ok : S.flag t) (a : A) : S.cell t a →
    instr (.test t ok) (.atom a) = pure (decision (test a))
  prim (p) (e : Effect T) (ok : S.prim p e) (x : Stack S e.input) :
    ∃ reply : m (Stack S e.output),
      instr (.prim p e ok) (encode x) = encode <$> reply ∧
      ∀ (s : Shape T) (y : Stack S s),
        h p ⟨e, ok, s, rfl, rfl⟩ (Premonoidal.Data.append x y) =
          (fun z => Premonoidal.Data.append z y) <$> reply

/-- Run the existing λSSA term interpreter with a single input. The
fallback is an explicit parameter and is immaterial on matching inputs. -/
def execute (bad : m (Value A)) (instr : Erasure.Primitive m (Op S) A)
    (term : LambdaSSA.Tm (Op S)) (arg : Value A) : m (Value A) :=
  Erasure.term bad instr (extend (fun _ => .unit) arg) term

/-- A typed handler may fail with a machine fault. On success the
machine must produce precisely the handler's underlying list. -/
def ModelsExcept (M : Machine A N P) (h : Handler S (Except Fault)) : Prop :=
  ∀ p i o (hp : PrimType S p i o) (x : Stack S i),
    M.applyPrim p x.val = Subtype.val <$> h p hp x

end Silmaril.Calculi.Forth.ToSSA
