module

public import Silmaril.Logic.Institution.Examples.Propositional
public import Silmaril.Logic.Institution.Examples.Unsorted

@[expose] public section

namespace Silmaril.Logic.Halting.Hets.Unsorted

open CategoryTheory Institution Institution.Examples

/-- Each problem has a nullary predicate in the unsorted first-order room. -/
def signature (P : Type) : UFOL.Signature where
  Op _ := Empty
  Rel n := PLift (n = 0) × P

variable {P : Type}

/-- The propositional fragment at this signature, expressed in the existing UFOL syntax. -/
def sentence : PL.Formula P → UFOL.Sentence (signature P)
  | .var p => .rel (n := 0) (⟨rfl⟩, p) Fin.elim0
  | .bot => .not .tt
  | .imp p q => .not (.and (sentence p) (.not (sentence q)))
  | .and p q => .and (sentence p) (sentence q)
  | .or p q => .not (.and (.not (sentence p)) (.not (sentence q)))

/-- Read a propositional valuation from interpretations of the nullary predicates. -/
def valuation (M : UFOL.Structure (signature P)) (p : P) : Prop :=
  M.rel (n := 0) (⟨rfl⟩, p) Fin.elim0

/-- The chosen expansion uses a nonempty carrier, as required by the unsorted room. -/
def expansion (V : P → Prop) : UFOL.Structure (signature P) where
  carrier := Unit
  nonempty := ⟨()⟩
  op o := o.elim
  rel r _ := V r.2

/-- Model homomorphisms preserve truth of the nullary predicates. -/
def models (P : Type) : UFOL.Structure (signature P) ⥤ PL.Model P where
  obj M := ULift.up (valuation M)
  map h := ⟨fun p hp => by
    have preserved := h.map_rel (n := 0) (⟨rfl⟩, p) Fin.elim0 hp
    rwa [show h.map ∘ Fin.elim0 = Fin.elim0 from funext fun j => j.elim0] at preserved⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Silmaril.Logic.Halting.Hets.Unsorted
