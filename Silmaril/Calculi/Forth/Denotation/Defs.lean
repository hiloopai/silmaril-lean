module

public import Silmaril.Calculi.Forth.Effects.Defs
public import Silmaril.Semantics.ITree.Thms

/-! # Unbounded interpretation of effectful Forth -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects Elgot

universe v
variable {A N P W : Type} {m : Type → Type v}

/-- The left summand returns a complete observation. Only the right
summand continues, using the target monad's chosen iteration. -/
def denote [Monad m] [Iterate m] (rules : Rules A N P) (h : HandlerM m A P W) :
    Config A N P W → m (Reply A W) :=
  iter (stepM rules h)

/-- Interpret a block of code in isolation, with the given stack and world. -/
def code [Monad m] [Iterate m] (rules : Rules A N P) (h : HandlerM m A P W)
    (ws : Code A N P) (st : Store A W) : m (Reply A W) :=
  denote rules h (.start ws st.stack st.world)

/-- Sequence on success. A fault skips the suffix and retains its own store. -/
def after [Monad m] (k : Store A W → m (Reply A W)) : Reply A W → m (Reply A W)
  | .ok st => k st
  | .error e st => pure (.error e st)

/-- The request exposes the store, but no dictionary or return frames. -/
inductive Event (A P W : Type) : Type → Type where
  | prim (op : P) (store : Store A W) : Event A P W (Reply A W)

/-- Suspend for a primitive's reply. -/
def request : HandlerM (ITree.Tree (Event A P W)) A P W :=
  fun p st => ITree.vis (.prim p st) ITree.ret

/-- Weak interaction tree of a configuration, before choosing a handler. -/
noncomputable def tree (rules : Rules A N P) (c : Config A N P W) :
    ITree.Tree (Event A P W) (Reply A W) :=
  denote rules request c

end Silmaril.Calculi.Forth.Denotation
