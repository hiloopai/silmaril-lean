module

public import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Book
public import Silmaril.Logic.ACL2.Recursive.Transport.Thms
public import Silmaril.Logic.ACL2.Recursive.Admitted.Thms
import Silmaril.Logic.ACL2.Books.Thms

@[expose] public section

/-!
SIL-EVENS and SIL-ODDS admitted after a preceding toy book.

- **Preceding book:** `(defun sil-pair (x) (cons x x))`, an unrelated fresh definition, in
  `prefixWorld`.
- **Weakening:** #8162's lowered block is moved along the inclusion of the initial signature into
  `prefixWorld`'s (`Block.mapOld`). The members must be fresh in the larger signature
  (`membersFresh`), and their theorem names in `prefixWorld` (`admittedAfter.fresh`). The moved
  bodies are #8162's bodies with their old terms mapped; they do not call SIL-PAIR.
- **Development:** the preceding book, then the admitted moved block, is checked
  (`after_checked`). Both block equations in the final world are #8162's equations mapped
  (`after_equations`), and SIL-PAIR's definition is still among its equations (`pair_equation_mem`).
- **Models:** for any model of `prefixWorld` with a CDR size, the admitted model of the final world
  restricts to it, so SIL-PAIR keeps its interpretation. Restricted to #8162's block signature, the
  model is #8162's block model over the restricted model (`after_models`). One such development
  model exists over the initial object model (`after_model`).

Calling an earlier definition is a separate ability: a body calling SIL-PAIR has to be lowered over
`prefixWorld`'s signature with a profile that has `calls`. `Upstream/Calls.lean` does that.
-/

namespace Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream

open CategoryTheory Standard

/-! The preceding book. -/

def pairName : Name := ⟨"ACL2", "SIL-PAIR"⟩

def pairBody : Term World.initial.signature 1 := .cons (.var 0) (.var 0)

theorem pairFresh : World.initial.Fresh pairName := ⟨rfl, rfl⟩

def prefixWorld : World := World.initial.define pairFresh pairBody

def prefixBook : Book World.initial prefixWorld := .cons (.defun pairFresh pairBody) (.nil _)

def toPrefix : World.initial.signature ⟶ prefixWorld.signature := Signature.addInclusion pairFresh.1 1

def pairSymbol : prefixWorld.signature.Symbol 1 := World.initial.signature.addSymbol pairName 1

def pairEquation : Sentence prefixWorld.signature := definitionEquation pairSymbol (pairBody.map toPrefix)

theorem pair_mem : pairEquation ∈ prefixWorld.presentation.equations :=
  ⟨1, pairSymbol, _, World.initial.presentation.define_body_new pairFresh.1 pairBody, rfl⟩

/-! #8162's block, moved after the preceding book. -/

/-- SIL-EVENS and SIL-ODDS are not SIL-PAIR. -/
theorem membersFresh : block.MembersFreshIn prefixWorld.signature := by
  intro name k h
  rcases (member_cases ⟨name, h⟩).2 with same | same <;>
  · change name = _ at same
    subst same
    rfl

def blockAfter : Recursive.Block prefixWorld.signature := block.mapOld toPrefix membersFresh

/-- The moved block with #8162's measure argument and CDR certificate. Acceptance is re-checked on
the moved bodies by evaluation (`rfl`); no theorem transports certificates along `mapOld`. -/
def admittedAfter : Recursive.AdmittedBlock prefixWorld where
  block := blockAfter
  fresh _ := rfl
  argument := measureArgument
  certificate := blockCertificate
  accepted := by
    intro k f
    obtain ⟨same, which⟩ := member_self f
    subst same
    rcases which with rfl | rfl <;> rfl

def finalWorld : World := admittedAfter.world

/-- The development from the initial world: the preceding book, then the admitted block. -/
def afterDevelopment : World.initial.Extension finalWorld := prefixBook.extension.comp admittedAfter.extension

theorem after_checked : finalWorld.Checked :=
  admittedAfter.checked (prefixBook.checked (World.checked_bare _))

/-- The moved bodies are #8162's bodies, weakened: same calls, old terms mapped. -/
theorem after_body {k : Nat} (f : block.members.Symbol k) :
    blockAfter.body f = (block.body f).mapOld toPrefix := rfl

/-- The final world's block equations are #8162's equations, mapped along the induced inclusion. -/
theorem after_equations {k : Nat} (f : block.members.Symbol k) :
    (block.equation f).map (block.mapOldHom toPrefix membersFresh) ∈ finalWorld.presentation.equations :=
  block.equation_mapOld toPrefix membersFresh f ▸ admittedAfter.equation_mem f

/-- SIL-PAIR's definition is still a defining equation of the final world. -/
theorem pair_equation_mem :
    pairEquation.map admittedAfter.extension.presentation.signature ∈ finalWorld.presentation.equations :=
  Presentation.equations_map admittedAfter.extension.presentation pair_mem

/-- For a model `N` of the preceding world with a CDR size, the admitted model of the final world
is a model; restricted to `prefixWorld` it is `N`, so SIL-PAIR keeps its interpretation and equation;
and restricted to #8162's block signature it is #8162's block model over `N`'s restriction. -/
theorem after_models (N : Model prefixWorld.signature) (hN : prefixWorld.Models N)
    (size : Recursive.CdrSize N.primitives) :
    finalWorld.Models (admittedAfter.terminates size).model ∧
      (admittedAfter.terminates size).model.reduct blockAfter.inclusion = N ∧
      (pairEquation.map blockAfter.inclusion).Holds (admittedAfter.terminates size).model ∧
      (admittedAfter.terminates size).model.reduct (block.mapOldHom toPrefix membersFresh) =
        block.modelBy (N.reduct toPrefix) (admittedAfter.terminates size).wellFounded
          ((block.terminatesBy_mapOld toPrefix membersFresh N _).mp
            (admittedAfter.terminates size).decreases) :=
  ⟨admittedAfter.models size hN, (admittedAfter.terminates size).model_reduct,
    admittedAfter.models size hN _ (Or.inl pair_equation_mem),
    block.modelBy_mapOld_reduct toPrefix membersFresh N _ _⟩

/-- A model of the whole development exists, restricting to the initial object model. -/
theorem after_model :
    ∃ N : Model finalWorld.signature, finalWorld.Models N ∧
      (N.reduct blockAfter.inclusion).reduct toPrefix = oldModel := by
  obtain ⟨prefixModel, prefixModels, restricts⟩ := prefixBook.expand oldModel initial_models
  have carrier : prefixModel.primitives = objectPrimitives := congrArg Model.primitives restricts
  let size : Recursive.CdrSize prefixModel.primitives := carrier ▸ objectCdrSize
  obtain ⟨models, back, -, -⟩ := after_models prefixModel prefixModels size
  refine ⟨_, models, ?_⟩
  rw [back]
  exact restricts

end Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream
