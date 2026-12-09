module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Valid

/-! # Ordered Elgot conservativity with a finite family of pure enumeration generators

Scope:
- closed syntax over `FSig G gsrc gtrg K P src trg J din dout`: `PreProd`'s
  product-tree pure generators and preordered effectful primitives, plus a
  **finite family of pure generators** `fam j : din j → dout j`, indexed by the
  canonical values of an enumeration tree `J`. Each `din j` and `dout j` is a
  nonempty finite sum tree of `unit`. Different generators may share types;
- the purity test `FEff.pure`: the product generators and every `fam j` are pure;
- the theory `famTheory`: the original primitive preorder axioms, with abort
  sequencing. No axiom mentions a pure generator;
- every bound context.

Every model of the ordered strong Elgot class interprets each `fam j` as a value
map: a fixed truth table. The tables of different generators are independent,
so two generators with the same types may answer differently at the same input.

Method:
- **one family table**: `famTable = tableTm J (fun j => table_j)`, a dependent
  product over `J` of #8216's per-generator typed tables;
- **dispatch** (`dispatch_equiv`): `fam j (y) ≡ look (din j) (proj j famTable)`,
  by #8216's `look_equiv` on the generator's own table, and pure pair beta for
  the family projection. The argument runs once (`fSeq_equiv`);
- **elimination** (`elim_equiv`): `t ≡ let x = famTable in fAbs 0 t`, with a
  body that calls no family generator (`fAbs_ffree`). Lookups introduce no
  effect: the table and its projections are pure;
- **independent valuations**: `famModel tt` interprets each `fam j` by its own
  truth table `tt j`. Every such model is in the class at `FEff.pure`, and
  every value of the family slot is `famVal tt id` for some independent `tt`;
- `PreProd`'s readback at the context with the slot gives the body refinement,
  which transports to `FEff.pure` and reassembles under `let x = famTable in _`.

Results: `dispatch_equiv`, `fSeq_equiv`, `elim_equiv`, `refine_of_frun`,
`frun_le_of_refinement` and **`refinement_iff_valid`**.

`PreEnum` (one generator) is unchanged. It is the case of a one-leaf `J`, up to
renaming the primitive keys.

Not covered:
- products or the empty type inside generator types, and non-enumerated types;
- pure equations or orders;
- open contexts.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)
open PreEnum (ETy look proj)
open PreEnum.ETy

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {J : ETy} {din dout : J.Idx → ETy}

local notation "Σ'" => FSig G gsrc gtrg K P src trg J din dout

/-- **Reconstruction**: a term is the leading binding of the pure family table
over its body, which calls no family generator. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv FEff.pure Γ₀ Δ t (.let₁ famTable (fAbs 0 t)) A :=
  PreFamProofs.elim_equiv h

/-- The body calls no family generator. -/
theorem fAbs_ffree {m : Nat} (k : Fin (m + 1)) (t : Tm Empty Σ' m) : FFree (fAbs k t) :=
  PreFamProofs.fAbs_ffree k t

/-- The body is typed at the context with the slot. -/
theorem fAbs_typed {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    HasType Σ' Γ₀ (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout))) (fAbs 0 t) A :=
  PreFamProofs.fAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)

/-- **Lookup**: `fam j (a) ≡ let y = a in look (din j) (proj j famTable)`, everywhere
in a term. The argument runs once. -/
theorem fSeq_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv FEff.pure Γ₀ Δ t (fSeq t) A :=
  PreFamProofs.fSeq_equiv h

/-- **Dispatch**: at an input `y`, `fam j (y)` is the entry selected by `y` in the
generator's own table, the `j`-th entry of the family table. -/
theorem dispatch_equiv {n : Nat} {β : BoundCtx (Ty α) n} (j : J.Idx) :
    Equiv FEff.pure Γ₀ (β.snoc (din j).ty) (.op (FSig.fam j : Σ') (.bv 0))
      (look (din j) (proj j famTable)) ((dout j).ty (α := α)) :=
  PreFamProofs.dispatch_equiv j

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (famTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout))

/-- **Readback from the truth-table models.** -/
theorem refine_of_frun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (tt : FamTables J din dout) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (frun tt d ρ) ⊆ Tagged.outcomes (frun tt e ρ)) :
    Refinement FEff.pure Γ₀ Q Δ t u A :=
  PreFamProofs.refine_of_frun d e le

/-- Refinement includes the runs of every truth-table model. -/
theorem frun_le_of_refinement (tt : FamTables J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Refinement FEff.pure Γ₀ Q Δ t u A) (ρ : BoundEnv (CVal α Σ') Δ) :
    Tagged.outcomes (frun tt d ρ) ⊆ Tagged.outcomes (frun tt e ρ) :=
  PreFamProofs.frun_le_of_valid tt d e (Ordered.valid_of_refinement FEff.pure h d e) ρ

/-- **Ordered strong Elgot conservativity with a finite family of pure enumeration
generators**, at every bound context. -/
theorem refinement_iff_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement FEff.pure Γ₀ Q Δ t u A ↔
      OrderedLocallySmallValidity FEff.pure
        (Ordered.embedTheory (famTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (J := J) (din := din) (dout := dout)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement FEff.pure h d e, PreFamProofs.refinement_of_valid d e⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam
