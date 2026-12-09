module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreorder.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreorder

/-! # Preorder Elgot conservativity over name-resolved free-name contexts

Scope:
- a preordered primitive signature `PSig K P src trg`, all primitives
  effectful, purity test `false`;
- any name universe, any bound context, and a free context `Γ` that is
  `NameResolved` for completeness. Soundness needs no hypothesis on `Γ`;
- the direct open axioms `openPreTheory`: `op ⟨k, p⟩ t ⊑ op ⟨k, q⟩ t` for
  `p ≤ q`, with `t` any open term, plus abort sequencing in `Γ`.

The model class is exactly that of `OrderedLocallySmallValidity`, the locally
small ordered strong Elgot class with closed typing coherence. Validity
(`OpenElgotValid`) quantifies over its members that satisfy the direct open
axioms. Nothing is inferred from the larger distributive Freyd class.

Method:
- in a strong Elgot model, the embedded LetIter denotation is the direct
  LetCase one, and the LetIter order laws give the LetCase ones;
- **coherence at both name universes**: closed coherence gives coherence at
  every free context, because the packing comparison of #8130 is a split
  epimorphism (`OpenPreorderProofs.coherent_open`);
- a model of the closed axioms satisfies the direct open axioms, by cancelling
  the variable read (`open_axioms_of_closed`);
- an open inequality packs to the closed one (`pack_le`);
- then #8164's closed conservativity at the packed environment, and #8114's
  unpacking over a name-resolved context.

Results:
- `pullback_iff_direct`: the typed pure interpretation of the closed preorder
  axioms in `Γ` (`openTheory`) and the direct open axioms generate the same
  refinement. A direct axiom with an effectful argument first sequences the
  argument.
- `open_elgot_valid_of_refinement`: soundness, at every free context.
- **`open_refinement_iff_elgot`**: over a name-resolved free context, open
  native refinement over the direct preorder axioms is exactly open ordered
  strong Elgot validity.

Not covered:
- anonymous or ill-resolved slots, which are needed for completeness only;
- mixed purity;
- axioms between arbitrary terms.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Refinement Tm AbortSequence)
open Ordered.Preorder (PSig preTheory)
open scoped LetSeq.StraightLine.Structural

variable {K : Type} {P : K → Type} {α : Type} {src trg : K → Ty α} [∀ k, Preorder (P k)]
  {ν : Type} [DecidableEq ν]

local notation "Σ'" => PSig K P src trg
local notation "Qo" => openPreTheory (K := K) (P := P) (src := src) (trg := trg) (ν := ν)
local notation "Q₀" => preTheory (K := K) (P := P) (src := src) (trg := trg)

/-- The pullback of the closed preorder axioms and the direct open axioms
generate the same open refinement. -/
theorem pullback_iff_direct {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α} :
    Refinement false Γ (openTheory false Q₀ Γ) β a b A ↔
      Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A :=
  ⟨fun h => h.monotone OpenPreorderProofs.direct_of_pullback,
    OpenPreorderProofs.pullback_of_direct⟩

/-- **Soundness**, at every free context. -/
theorem open_elgot_valid_of_refinement {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α}
    (h : Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A) :
    OpenElgotValid false Γ Qo da db :=
  OpenPreorderProofs.openValid_of_refinement h da db

/-- **Open preorder refinement is exactly open ordered strong Elgot validity**, over
a name-resolved free context. -/
theorem open_refinement_iff_elgot {Γ : Ctx ν (Ty α)} (hΓ : NameResolved Γ) {n : Nat}
    {β : BoundCtx (Ty α) n} {a b : Tm ν Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A) :
    Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A ↔
      OpenElgotValid false Γ Qo da db :=
  ⟨fun h => OpenPreorderProofs.openValid_of_refinement h da db,
    OpenPreorderProofs.refinement_of_openValid hΓ da db⟩

end Silmaril.Isotope.LetCase.Syntactic
