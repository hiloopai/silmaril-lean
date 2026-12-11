module

public import Silmaril.Logic.Isabelle.Logics.CTT.Rules
public import Silmaril.Logic.Isabelle.Logics.Ground.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Syntax

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.CTT

universe u

variable {w red : Bool}

theorem quote_injective : Function.Injective (Judgment.quote (w := w)) :=
  Proofs.Logic.Isabelle.Logics.CTT.quote_inj

def code (w : Bool) : Judgment w ↪ ℕ :=
  (⟨Judgment.quote, quote_injective⟩ : Judgment w ↪ Quote).trans Quote.code

abbrev sentence := Ground.sentence (code w)

def presentation (w red : Bool) : Axioms := Ground.axioms (system w red) (code w)

abbrev institution (w red : Bool) := Isabelle.family.{u}.obj (presentation w red)

/-- The release has unannotated lambdas and enables trans_red. -/
def axioms : Isabelle.Axioms := presentation false true

abbrev inst := Isabelle.family.{u}.obj axioms

abbrev proves (w red : Bool) (H : List (Judgment w)) (j : Judgment w) :=
  (Isabelle.logic.{0} (presentation w red)).Derives Ground.signature
    (sentence '' {a | a ∈ H}) (sentence j)

/-- Forget lambda domains everywhere, including inside motives and contexts. -/
def erasure (red : Bool) : (system true red).Hom (system false red) where
  f := Judgment.erase
  rule := id
  map_instance _ _ _ h := by exact Proofs.Logic.Isabelle.Logics.CTT.erase_step h

def enableReduce (w : Bool) : (system w false).Hom (system w true) where
  f := id
  rule := id
  map_instance _ _ _ h := by
    rw [List.map_id]
    exact Proofs.Logic.Isabelle.Logics.CTT.step_red h

theorem presentation_le (w : Bool) : presentation w false ≤ presentation w true :=
  Ground.axioms_le (enableReduce w) (fun _ => rfl)

/-- Type-constructor shape, forgetting the endpoints of identity types. -/
def shape {w : Bool} : Ty w → Quote
  | .empty => .atom 0
  | .unit => .atom 1
  | .nat => .atom 2
  | .id A _ _ => .fork (.atom 3) (shape A)
  | .pi A B => .fork (.atom 4) (.fork (shape A) (shape B))
  | .sigma A B => .fork (.atom 5) (.fork (shape A) (shape B))
  | .plus A B => .fork (.atom 6) (.fork (shape A) (shape B))

/-- The source rules still distinguish outer and nested type constructors. -/
def shapeSat (_ : Unit) : Judgment w → Prop
  | .eqtype _ A B => shape A = shape B
  | _ => True

end Silmaril.Logic.Isabelle.Logics.CTT
