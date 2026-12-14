module

public import Silmaril.Calculi.Forth.Effects.Models
public import Silmaril.Calculi.Forth.Maps.Thms

/-! # Changes of Forth alphabets, primitive handlers and worlds -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants

open CategoryTheory

namespace Transport

variable {A B W V : Type} {X Y : Alphabet}

def store (a : A → B) (g : W → V) (s : Effects.Store A W) : Effects.Store B V :=
  ⟨s.stack.map a, g s.world⟩

def reply (a : A → B) (g : W → V) : Effects.Reply A W → Effects.Reply B V
  | .ok s => .ok (store a g s)
  | .error e s => .error e (store a g s)

def config (f : X ⟶ Y) (g : W → V) (c : Effects.Config X.Atom X.Name X.Op W) :
    Effects.Config Y.Atom Y.Name Y.Op V :=
  ⟨Alphabet.mapState f c.state, g c.world⟩

def result (f : X ⟶ Y) (g : W → V) :
    Effects.Result X.Atom X.Name X.Op W → Effects.Result Y.Atom Y.Name Y.Op V :=
  Sum.map (reply f.atom g) (config f g)

end Transport

universe v

/-- An effectful presentation over a fixed monad. No finiteness, totality of
the primitive specification, or iteration operator is required. -/
structure Dialect (m : Type → Type v) where
  sig : Alphabet
  World : Type
  rules : Effects.Rules sig.Atom sig.Name sig.Op
  handler : Effects.HandlerM m sig.Atom sig.Op World

namespace Dialect

variable {m : Type → Type v}

abbrev Config (D : Dialect m) := Effects.Config D.sig.Atom D.sig.Name D.sig.Op D.World
abbrev Reply (D : Dialect m) := Effects.Reply D.sig.Atom D.World

/-- A single handler square includes both kinds of replies and the final
store on failure. The dictionary square includes missing names. -/
structure Hom [Functor m] (D E : Dialect m) where
  map : D.sig ⟶ E.sig
  world : D.World → E.World
  dict : ∀ n, E.rules.dict (map.name n) = (D.rules.dict n).map (Alphabet.mapCode map)
  test : ∀ a, E.rules.test (map.atom a) = D.rules.test a
  prim : ∀ p st, E.handler (map.opcode p) (Transport.store map.atom world st) =
    Transport.reply map.atom world <$> D.handler p st

/-- An original presentation with an arbitrary inert world. -/
def pure (X : Presentation) (W : Type) : Dialect Id :=
  ⟨X.sig, W, .ofMachine X.machine, Effects.pureHandler X.machine⟩

end Dialect
end Silmaril.Calculi.Forth.Variants
