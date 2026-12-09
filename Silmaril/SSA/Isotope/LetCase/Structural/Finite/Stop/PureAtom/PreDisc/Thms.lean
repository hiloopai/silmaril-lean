module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Valid

/-! # Ordered Elgot conservativity with one pure discriminator

Scope:
- closed syntax over `DSig G gsrc gtrg K P src trg`: `PreProd`'s product-tree
  pure generators and preordered effectful primitives, plus **one pure
  discriminator** `d : unit → unit + unit`;
- the purity test `DEff.pure`: the generators and `d` are pure;
- the theory `discTheory`: `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`
  on the original primitives, with abort sequencing. No axiom mentions `d` or a
  generator;
- every bound context.

`d()` is one value. Every model of the ordered strong Elgot class interprets
`d` as a value map, so two tests of `d` agree.

Method:
- **elimination** (`elim_equiv`): `t ≡ let x = d() in dAbs 0 t`, derivably.
  `dAbs 0 t` reads every `d` call from the new slot `x` and calls no `d`
  (`dAbs_dfree`). A call `d(a)` becomes `let _ = a in x`, so an effectful
  argument runs once (`dSeq_equiv`: `d(a) ≡ let _ = a in d()`);
- **fixed tags**: `tagModel true` and `tagModel false` interpret `d` as the
  constant `inl ()` or `inr ()`. Both are in the class at `DEff.pure`, so
  validity includes their runs (`trun_le_of_refinement`);
- on the `d`-free body, a tag run is `PreProd`'s run with the slot at that tag.
  The two tags cover every value of the slot, so `PreProd`'s readback at the
  context with the slot applies. It uses shape extensionality on the slot. The
  body refinement transports from `PrSig`'s test to `DEff.pure`, and
  `let x = d() in _` reassembles it.

Results:
- `refine_of_trun`: inclusion of both tag runs implies refinement;
- **`refinement_iff_valid`**: refinement at `DEff.pure` is exactly validity in
  the locally small ordered strong Elgot class at `DEff.pure`.

Not covered:
- other sum-valued pure generators, or tags depending on an argument value;
- empty pure results;
- pure equations or orders;
- free names.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α}

local notation "Σ'" => DSig G gsrc gtrg K P src trg

/-- **Reconstruction**: a term is the leading binding of `d()` over its
`d`-free body. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv DEff.pure Γ₀ Δ t (.let₁ dCall (dAbs 0 t)) A :=
  PreDiscProofs.elim_equiv h

/-- The body calls no discriminator. -/
theorem dAbs_dfree {m : Nat} (k : Fin (m + 1)) (t : Tm Empty Σ' m) : DFree (dAbs k t) :=
  PreDiscProofs.dAbs_dfree k t

/-- The body is typed at the context with the slot. -/
theorem dAbs_typed {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    HasType Σ' Γ₀ (Δ.snoc (.coprod .unit .unit)) (dAbs 0 t) A :=
  PreDiscProofs.dAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)

/-- **Argument sequencing**: `d(a) ≡ let _ = a in d()`, everywhere in a term. -/
theorem dSeq_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv DEff.pure Γ₀ Δ t (dSeq t) A :=
  PreDiscProofs.dSeq_equiv h

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (discTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg))

/-- **Readback from the two tag models.** -/
theorem refine_of_trun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (b : Bool) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (trun b d ρ) ⊆ Tagged.outcomes (trun b e ρ)) :
    Refinement DEff.pure Γ₀ Q Δ t u A :=
  PreDiscProofs.refine_of_trun d e le

/-- Refinement includes the runs of both tag models. -/
theorem trun_le_of_refinement (b : Bool) {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Refinement DEff.pure Γ₀ Q Δ t u A) (ρ : BoundEnv (CVal α Σ') Δ) :
    Tagged.outcomes (trun b d ρ) ⊆ Tagged.outcomes (trun b e ρ) :=
  PreDiscProofs.trun_le_of_valid b d e (Ordered.valid_of_refinement DEff.pure h d e) ρ

/-- **Ordered strong Elgot conservativity with one pure discriminator**, at every
bound context. -/
theorem refinement_iff_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement DEff.pure Γ₀ Q Δ t u A ↔
      OrderedLocallySmallValidity DEff.pure
        (Ordered.embedTheory (discTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement DEff.pure h d e, PreDiscProofs.refinement_of_valid d e⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc
