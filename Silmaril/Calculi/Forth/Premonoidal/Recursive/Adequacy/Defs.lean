module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Kleisli.Thms
public import Silmaril.Calculi.Forth.Denotation.Thms

/-! # Erasure of typed control and realization by an open Forth primitive handler -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open Typed Concrete

variable {A N P T W : Type} {S : Spec A P T} {sig : Signatures N T}
  {i o s : Shape T} {ws : Code A N P}

/-- Keep the world and the entire result stack. -/
def reply (y : Stack S o × W) : Effects.Reply A W := .ok ⟨y.1.val, y.2⟩

def observe (tail : Stack S s) (y : Stack S o × W) : Effects.Reply A W :=
  .ok ⟨y.1.val ++ tail.val, y.2⟩

def erase (tail : Stack S s) (z : Live S sig o × W) : Effects.Config A N P W :=
  ⟨⟨z.1.1.block, z.1.2.val ++ tail.val, z.1.1.kont.erase⟩, z.2⟩

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- A primitive-only contract on accepted shapes. The untyped handler
can report a fault on other inputs. The base monad may itself be partial. -/
def Realizes (raw : Effects.HandlerM m A P W) (h : Prefix S (StateT W m)) : Prop :=
  ∀ p i o (hp : PrimType S p i o) (x : Stack S i) w,
    raw p ⟨x.val, w⟩ = reply <$> (handler h p hp x).run w

variable [Elgot.Iterate m] (rules : Effects.Rules A N P)
  (b : Bodies S sig rules.dict) (h : Prefix S (StateT W m))

/-- The closed arrow specialized to world-passing primitive effects. -/
noncomputable abbrev meaning (f : HasType S sig ws i o) :
    ((stackLayout S).lift (J (StateT W m))).Arrow i o :=
  closed (model rules.test h) b (spaceColimit S sig o (StateT W m)) f

noncomputable def run (f : HasType S sig ws i o) : Stack S i → StateT W m (Stack S o) :=
  (meaning rules b h f).of

/-- Use the solved body at the declared prefix as the meaning of a name. -/
noncomputable def names : Model.Names ((stackLayout S).lift (J (StateT W m))) sig :=
  fun n e ok => meaning rules b h (b.typing n e ok)

end Silmaril.Calculi.Forth.Premonoidal.Recursive
