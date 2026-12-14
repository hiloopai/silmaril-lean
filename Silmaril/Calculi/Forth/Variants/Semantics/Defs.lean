module

public import Silmaril.Calculi.Forth.Variants.Indexed.Thms
public import Silmaril.Calculi.Forth.Variants.Maps.Thms
public import Silmaril.Calculi.Forth.Institution.Observed.Thms

/-! # An institution of indexed Forth interpreters -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants.Dialect

open Institution CategoryTheory

universe v
variable {m : Type → Type v} (D : Dialect m)

abbrev Store := Effects.Store D.sig.Atom D.World

/-- A canonical array interpretation for arbitrary dictionaries. Finite
programs can precompute this function with the sparse dictionary compiler. -/
def table : Indexed.Table D.sig.Atom D.sig.Name D.sig.Op :=
  fun n => (D.rules.dict n).map List.toArray

def ofProgram {A P W : Type} (p : Program A P) (test : A → Bool)
    (h : Effects.HandlerM m A P W) : Dialect m :=
  ⟨⟨A, Nat, P⟩, W, ⟨p.dict, test⟩, h⟩

variable [Monad m] (O : Effects.Support m)

def system : System := ⟨D.sig, D.World, D.rules, O.spec D.handler⟩

/-- The union of all finite indexed observations. The input and the
terminal reply are both visible, including the world on failure. -/
def indexed : Observation (sig (m := m)) where
  Result d := d.Store × d.Reply
  behavior d ws := {io | ∃ n, O.returns (Indexed.runM d.table d.rules.test d.handler n
    ⟨⟨ws.toArray, 0⟩, io.1, []⟩) (.inl io.2)}

def indexedInstitution := (indexed O).institution

/-- Retain the name interpretation while replacing the handler by its
relation of possible primitive replies. -/
def model {X : Alphabet} (M : Model X (sig (m := m))) : Model X System.sig :=
  ⟨M.target.system O, M.names⟩

variable [LawfulMonad m] {D E : Dialect m}

/-- Map the input and the terminal reply along the same dialect arrow. -/
def observation (f : D ⟶ E) : D.Store × D.Reply → E.Store × E.Reply :=
  Prod.map (Transport.store f.map.atom f.world) (Transport.reply f.map.atom f.world)

end Silmaril.Calculi.Forth.Variants.Dialect
