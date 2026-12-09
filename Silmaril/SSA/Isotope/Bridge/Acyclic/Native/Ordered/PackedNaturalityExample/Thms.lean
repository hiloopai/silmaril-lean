module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.PackedNaturality.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.InstitutionExample.Thms

/-! # Regression: the bundled comorphism along a nonidentity label reindexing

At the two equal-payload exits of `InstitutionExample` and the reindexing
`raise` (every label to `hi`):

- `raise_twoExit_code` / `raise_swapExit_code`: relabelling the written code
  (terms and derivations) gives the `hi` code, exactly;
- **`raise_live_translate`** / **`raise_swap_translate`**: the LetCase
  translation of the packed sentence along `raise` is the packed sentence of
  the `hi` code. This is `packedPair_map`, read at concrete sentences;
- **`raise_comorphism`**: the naturality law of the bundled
  `exitRealizedComorphism` at `raise`; `raise_realized_sentence`: its sentence
  component on the live sentence;
- `raise_comp` / `raise_comorphism_comp`: `raise ≫ raise = raise`, and the
  composite law at `raise ≫ raise` is the pasting of the two squares.
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example

open CategoryTheory CategoryTheory.Limits
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff)
open LambdaSSA.Acyclic.Native.MultiExitExample (twoExit swapExit)

set_option backward.isDefEq.respectTransparency false

theorem raise_twoExit_code (l : Lv) : relabelExit raise (twoExit l) = twoExit .hi := rfl

theorem raise_swapExit_code (l : Lv) : relabelExit raise (swapExit l) = swapExit .hi := rfl

theorem raise_comp : raise ≫ raise = raise := (labelHom_comp _ _).symm

/-- **The LetCase translation of the live packed sentence along `raise`.** -/
theorem raise_live_translate (l l' : Lv) :
    Refinement.Pair.map (casePres.map raise) (packedPair (liveSentence l l')) =
      packedPair (liveSentence .hi .hi) :=
  (packedPair_map raise (liveSentence l l')).symm

/-- **The LetCase translation of the swapped packed sentence along `raise`.** -/
theorem raise_swap_translate (l l' : Lv) :
    Refinement.Pair.map (casePres.map raise) (packedPair (swapSentence l l')) =
      packedPair (swapSentence .hi .hi) :=
  (packedPair_map raise (swapSentence l l')).symm

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

/-- **The bundled comorphism's naturality law at `raise`.** -/
theorem raise_comorphism :
    exitCorridor (J := J) raise ≫ exitRealizedCorridor sig = exitRealizedCorridor sig ≫ realizedCorridor raise :=
  (exitRealizedComorphism (J := J) (Ty Unit) TEff).ρ.naturality raise

/-- Its sentence component at the live sentence. -/
theorem raise_realized_sentence (l l' : Lv) :
    (exitCorridor (J := J) raise ≫ exitRealizedCorridor sig).sen (liveSentence l l') =
      [packedPair (liveSentence .hi .hi)] := rfl

/-- The composite law at `raise ≫ raise` pastes the two squares. -/
theorem raise_comorphism_comp :
    exitCorridor (J := J) (raise ≫ raise) ≫ exitRealizedCorridor sig =
      exitRealizedCorridor sig ≫ realizedCorridor raise ≫ realizedCorridor raise :=
  exitRealized_natural_comp raise raise

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example
