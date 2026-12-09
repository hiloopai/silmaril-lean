module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Valid

/-! # Ordered Elgot conservativity for pure generators with arbitrary result types

Scope:
- closed syntax over `RSig G gsrc gtrg K P src trg J din dout`: `PreProd`'s
  product-tree pure generators and preordered effectful primitives, plus a
  **finite family of pure generators** `fam j : din j → dout j`, indexed by the
  canonical values of an enumeration tree `J`;
  - each input `din j` is a nonempty finite sum tree of `unit`;
  - each result `dout j : Ty α` is any type: atoms, unit, products and sums,
    with sums carrying non-unit payloads;
- the purity test `REff.pure`: both kinds of pure generators are pure;
- the theory `resTheory`: the original primitive preorder axioms, with abort
  sequencing. No axiom mentions a pure generator;
- every bound context.

Every model of the ordered strong Elgot class interprets each `fam j` as a value
map. The separating models range over **tables of actual values**:
`tt j : (din j).Idx → CVal (dout j)`, with arbitrary codes at the atom leaves.
In `resModel tt` each `fam j` is the central pure lookup map
`x ↦ tt j (canonical x)`.

Method:
- **typed tables and dispatch** are #8223's: one family table of the per-generator
  tables, with dispatch by #8216's `look_equiv`, which is generic in the entry
  type (`ETy.tabTyOf`). No step enumerates the values of a result type;
- **elimination** (`elim_equiv`): `t ≡ let x = famTable in rAbs 0 t`, with a body
  that calls no family generator;
- **every slot valuation is realized**: a value of the family slot is a family of
  value tables (`PreResProofs.slot_cases`). So inclusion of runs at every
  `resModel tt` is inclusion at every environment of the slot, and `PreProd`'s
  readback gives the body refinement, which `let x = famTable in _` reassembles.

Results: `slot_realized`, `resModel_fam`, `dispatch_equiv`, `rSeq_equiv`, `elim_equiv`, `refine_of_rrun`,
`rrun_le_of_refinement` and **`refinement_iff_valid`**.

`PreFam` (#8223, enumeration results with truth tables) is unchanged; it is not
re-derived from this module.

Not covered:
- non-enumerated generator inputs;
- pure equations or orders;
- free names.

Empty result types are not excluded by the hypotheses. Then the slot has no
values, and the statements hold for degenerate reasons. They are not exercised by
an example.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)
open PreEnum (ETy look proj)
open PreEnum.ETy

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {J : ETy} {din : J.Idx → ETy} {dout : J.Idx → Ty α}

local notation "Σ'" => RSig G gsrc gtrg K P src trg J din dout

/-- **Reconstruction**: a term is the leading binding of the pure family table
over its body, which calls no family generator. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv REff.pure Γ₀ Δ t (.let₁ famTable (rAbs 0 t)) A :=
  PreResProofs.elim_equiv h

/-- The body calls no family generator. -/
theorem rAbs_rfree {m : Nat} (k : Fin (m + 1)) (t : Tm Empty Σ' m) : RFree (rAbs k t) :=
  PreResProofs.rAbs_rfree k t

/-- The body is typed at the context with the slot. -/
theorem rAbs_typed {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    HasType Σ' Γ₀ (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout))) (rAbs 0 t) A :=
  PreResProofs.rAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)

/-- **Lookup**: `fam j (a) ≡ let y = a in look (din j) (proj j famTable)`, everywhere
in a term. The argument runs once. -/
theorem rSeq_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv REff.pure Γ₀ Δ t (rSeq t) A :=
  PreResProofs.rSeq_equiv h

/-- **Every slot valuation is realized**: a value of the family table type,
whatever codes it holds, is the family table of some value tables. -/
theorem slot_realized (v : CVal α Σ' (famTy (α := α) (J := J) (din := din) (dout := dout))) :
    ∃ tt : ResTables α Σ' J din dout, famVal tt id = v :=
  PreResProofs.slot_realized v

/-- **Dispatch**: at an input `y`, `fam j (y)` is the entry selected by `y` in the
generator's own table, the `j`-th entry of the family table. -/
theorem dispatch_equiv {n : Nat} {β : BoundCtx (Ty α) n} (j : J.Idx) :
    Equiv REff.pure Γ₀ (β.snoc (din j).ty) (.op (RSig.fam j : Σ') (.bv 0))
      (look (din j) (proj j famTable)) (dout j) :=
  PreResProofs.dispatch_equiv j

variable [∀ k, Preorder (P k)]

/-- **Each valuation gives central pure lookup maps**: in `resModel tt`, `fam j`
answers at once with the table entry of its input's canonical value. -/
theorem resModel_fam (tt : ResTables α Σ' J din dout) (j : J.Idx)
    (x : CVal α Σ' ((din j).ty (α := α))) :
    Isotope.Semantics.InstructionModel.eval (resModel tt) (RSig.fam j : Σ') x =
      pure (tt j ((din j).toIdx x)) :=
  rfl


local notation "Q" => Ordered.caseTheory (resTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout))

/-- **Readback from the value-table models.** -/
theorem refine_of_rrun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (tt : ResTables α Σ' J din dout) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (rrun tt d ρ) ⊆ Tagged.outcomes (rrun tt e ρ)) :
    Refinement REff.pure Γ₀ Q Δ t u A :=
  PreResProofs.refine_of_rrun d e le

/-- Refinement includes the runs of every value-table model. -/
theorem rrun_le_of_refinement (tt : ResTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Refinement REff.pure Γ₀ Q Δ t u A) (ρ : BoundEnv (CVal α Σ') Δ) :
    Tagged.outcomes (rrun tt d ρ) ⊆ Tagged.outcomes (rrun tt e ρ) :=
  PreResProofs.rrun_le_of_valid tt d e (Ordered.valid_of_refinement REff.pure h d e) ρ

/-- **Ordered strong Elgot conservativity with a finite family of pure enumeration
generators**, at every bound context. -/
theorem refinement_iff_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement REff.pure Γ₀ Q Δ t u A ↔
      OrderedLocallySmallValidity REff.pure
        (Ordered.embedTheory (resTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (J := J) (din := din) (dout := dout)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement REff.pure h d e, PreResProofs.refinement_of_valid d e⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes
