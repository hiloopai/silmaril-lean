module

public import Silmaril.Calculi.CompiledInstitution.Comparison
public import Silmaril.Calculi.SSABridge.LabelModel.Thms

/-!
# Neel Krishnaswami's lexical and ordinary SSA with numbered exits

See `NOTICES/KrishnaswamiSSA`. The target stores native λSSA regions.
Admissibility remembers the compiler and is a proposition. Interpretation
of the target uses the numbered evaluator directly.
-/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits

open _root_.SSA (Sig Ctx Rgn)
open CalculusInstitution
open Calculi.SSABridge (recordRegion)
open Calculi.SSABridge.Relational (Atom environment step)
open Isotope.Morphism.SSAIter (envOfBound)

abbrev Interface (S : Sig) := Ctx S × Ctx S

/-- A spelling and its translation to a lexical region. Input and exit
contexts are identical on both sides. -/
structure Presentation where
  Raw : (S : Sig) → Interface S → Type
  nest : ∀ {S j}, Raw S j → Rgn S j.1 j.2

def tree : Presentation := ⟨fun _ j => regions.Term j, id⟩
def graph : Presentation := ⟨fun _ j => ordinary.Term j, programToRegion.term⟩
def strictTree : Presentation := ⟨fun _ j => strict.Term j, strictToRegion.term⟩

universe u

/-- All numbered finite returns on all well-typed inputs. -/
def returns {S : Sig} (M : Model.{u} S) (Γ : Ctx S) (code : Region S) :
    M.interp.ctx Γ → Nat → Isotope.Value (Atom M.interp) → Prop :=
  fun d l v => Isotope.LambdaSSA.Semantics.Region.Eval (step M.interp)
    (envOfBound (environment M.interp Γ d)) code () l v ()

namespace Presentation

variable (P : Presentation) {S : Sig} {j : Interface S}

abbrev language : Language Sig := ⟨Interface, fun {S} => P.Raw S⟩

def lowering : Lowering P.language regions := ⟨id, P.nest⟩

/-- The existing Freyd evaluator for lexical trees. For graphs it uses
the program's own dominance derivation. -/
def source : Semantics P.language :=
  (P.lowering.inherited Freyd.lexical).withIsos background.{u}

def emit (a : P.Raw S j) : Region S := recordRegion (P.nest a).tr

/-- Literal compiler outputs at the given input and ordered exit contexts. -/
def image (S : Sig) (j : Interface S) : Set (Region S) := Set.range (P.emit (j := j))

abbrev native : Language Sig := ⟨Interface, fun {S} j => P.image S j⟩

def side (a : P.Raw S j) : P.image S j := ⟨P.emit a, a, rfl⟩

def compile : Lowering P.language P.native := ⟨id, P.side⟩

def target : Semantics P.native where
  models := models.{u}
  Den M j := M.interp.ctx j.1 → Nat → Isotope.Value (Atom M.interp) → Prop
  eval {_} M {j} r := returns M j.1 r.val

/-- The operand quotient retains precisely the compiled syntax. -/
abbrev Classes (S : Sig) (j : Interface S) := Quotient (Setoid.ker (P.side (S := S) (j := j)))

def classOf (a : P.Raw S j) : P.Classes S j := Quotient.mk _ a

abbrev classes : Language Sig := ⟨Interface, fun {S} => P.Classes S⟩

end Presentation
end Silmaril.SSA.CompiledInstitution.Exits
