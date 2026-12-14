module

public import Silmaril.Calculi.Forth.Typed.Model
public import Silmaril.Calculi.Forth.Denotation.Instructions.Defs

/-! # Ordinary interpretation of a finite expansion with open effects -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed

open Effects Denotation

universe v
variable {A N P T W : Type} {S : Spec A P T} {d : Dictionary A N P}
variable {i o : Shape T} {ws : Code A N P} {m : Type → Type v} [Monad m]

/-- An algebra on untyped stores. Even a handler that violates its
profile has a meaning. Faults skip the suffix and keep their store. -/
def Open.algebra (test : A → Bool) (h : HandlerM m A P W) :
    Algebra S (fun _ _ => Store A W → m (Reply A W)) where
  skip _ st := pure (.ok st)
  seq f g st := f st >>= after g
  lit a _ st := pure (.ok { st with stack := a :: st.stack })
  prim p _ _ _ := h p
  branch _ f g st := match st.stack with
    | [] => pure (.error .underflow st)
    | a :: xs => (if test a then f else g) ⟨xs, st.world⟩

/-- Resolve calls structurally from the certificate. No iteration,
machine configuration, or fuel is needed. -/
def Finite.execute (f : Finite S d ws i o) (test : A → Bool) (h : HandlerM m A P W) :
    Store A W → m (Reply A W) :=
  f.fold (Open.algebra test h)

/-- Erase the shape witness of a stateful typed result. Any effects in
the base monad remain intact. -/
def Open.lower (u : StateT W m (Stack S o)) (w : W) : m (Reply A W) :=
  u.run w >>= fun (y, v) => pure (.ok ⟨y.val, v⟩)

/-- The raw handler agrees with the typed handler at every valid
profile and input. Language faults are excluded on these inputs. -/
def Open.Encodes (h : HandlerM m A P W) (k : Typed.Handler S (StateT W m)) : Prop :=
  ∀ p i o (hp : PrimType S p i o) (x : Stack S i) w, h p ⟨x.val, w⟩ = Open.lower (k p hp x) w

end Silmaril.Calculi.Forth.Typed
