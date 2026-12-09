module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Valid

/-! # Ordered Elgot conservativity for pure generators with finite product/sum inputs

Scope:
- closed syntax over `FinSig G gsrc gtrg K P src trg J din dout`: `PreProd`'s
  product-tree pure generators and preordered effectful primitives, plus a
  **finite family of pure generators** `fam j : din j → dout j`, indexed by the
  canonical values of an enumeration tree `J`;
  - each input `din j : FTy` is built from `unit`, binary sums and binary
    products. It has no atoms and no empty type, so it is finite and inhabited;
  - each result `dout j : Ty α` is any type: atoms, unit, products and sums;
- the purity test `FinEff.pure`: both kinds of pure generators are pure;
- the theory `finTheory`: the original primitive preorder axioms, with abort
  sequencing. No axiom mentions a pure generator;
- every bound context.

Every model of the ordered strong Elgot class interprets each `fam j` as a value
map. The separating models range over **tables of actual values**:
`tt j : (din j).Idx → CVal (dout j)`, with arbitrary codes at the atom leaves.
In `finModel tt` each `fam j` is the central pure lookup map
`x ↦ tt j (canonical x)`.

Method:
- **curried tables** (`FTy.tabTyOf`): a sum input gives a pair of tables, and a
  product input `A × B` gives a table over `A` of tables over `B`;
- **lookup** (`FTy.look`): a sum input is split by `case`; a product input is
  split by `let₂` and its components are looked up one after the other with
  `let₁`. Only bound values are inspected, so the lookup is pure. It is
  reconstructed derivably by finite extensionality (unit, case and pair eta)
  and beta at literals (`PreFinProofs.look_equiv`);
- **elimination** (`elim_equiv`): `t ≡ let x = famTable in finAbs 0 t`, with a
  body that calls no family generator. A call `fam j (a)` becomes
  `let y = a in look (din j) (proj j famTable)`, so the argument `a` runs exactly
  once, unit factors included (`finSeq_equiv`);
- **every slot valuation is realized**: a value of the family slot is a family of
  value tables (`PreFinProofs.slot_cases`). So inclusion of runs at every
  `finModel tt` is inclusion at every environment of the slot, and `PreProd`'s
  readback gives the body refinement, which `let x = famTable in _` reassembles.

Results: `FTy.fin_ext`, `FTy.look_equiv`, `slot_realized`, `finModel_fam`, `dispatch_equiv`, `finSeq_equiv`,
`elim_equiv`, `refine_of_finrun`, `finrun_le_of_refinement` and
**`refinement_iff_valid`**.

`PreRes` (#8239, enumeration inputs) is unchanged; it is not re-derived from this
module.

Not covered:
- generator inputs with atoms (infinite inputs);
- empty generator inputs (`FTy` has no empty type);
- pure equations or orders;
- free names.

Empty result types are not excluded by the hypotheses. Then the slot has no
values, and the statements hold for degenerate reasons. They are not exercised by
an example.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin

open LocallyNameless (Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)
open PreEnum (ETy)
open PreRes (depTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {J : ETy} {din : J.Idx → FTy} {dout : J.Idx → Ty α}

local notation "Σ'" => FinSig G gsrc gtrg K P src trg J din dout

section Lookup

variable {Φ : Type} [HasTy Φ (Ty α)] {ε : Type} [HasEff Φ ε] {pe : ε}

/-- **Finite extensionality**: over a finite input type, two terms that agree at
every literal are derivably equivalent (unit, case and pair eta). -/
theorem FTy.fin_ext (A : FTy) {m : Nat} {γ : BoundCtx (Ty α) m} {D : Ty α}
    {F G : Tm Empty Φ (m + 1)} (hF : HasType Φ Γ₀ (γ.snoc A.ty) F D)
    (hG : HasType Φ Γ₀ (γ.snoc A.ty) G D)
    (h : ∀ p : A.Idx, Equiv pe Γ₀ γ (F.instantiate (FTy.lit p)) (G.instantiate (FTy.lit p)) D) :
    Equiv pe Γ₀ (γ.snoc A.ty) F G D :=
  PreFinProofs.fin_ext A hF hG h

/-- **Finite lookup reconstruction**: if every entry of the pure curried table
`X` is `F` at that input, then `F` is the lookup of its input in `X`. -/
theorem FTy.look_equiv (A : FTy) {O : Ty α} {m : Nat} {γ : BoundCtx (Ty α) m}
    {F : Tm Empty Φ (m + 1)} {X : Tm Empty Φ m}
    (hF : HasType Φ Γ₀ (γ.snoc A.ty) F O) (hx : HasType Φ Γ₀ γ X (FTy.tabTyOf O A))
    (hp : Pure pe X)
    (h : ∀ p : A.Idx, Equiv pe Γ₀ γ (FTy.proj p X) (F.instantiate (FTy.lit p)) O) :
    Equiv pe Γ₀ (γ.snoc A.ty) F (FTy.look A X.lift) O :=
  PreFinProofs.look_equiv A hF hx hp h

end Lookup

/-- **Reconstruction**: a term is the leading binding of the pure family table
over its body, which calls no family generator. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv FinEff.pure Γ₀ Δ t (.let₁ famTable (finAbs 0 t)) A :=
  PreFinProofs.elim_equiv h

/-- The body calls no family generator. -/
theorem finAbs_finfree {m : Nat} (k : Fin (m + 1)) (t : Tm Empty Σ' m) : FinFree (finAbs k t) :=
  PreFinProofs.finAbs_finfree k t

/-- The body is typed at the context with the slot. -/
theorem finAbs_typed {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    HasType Σ' Γ₀ (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout))) (finAbs 0 t) A :=
  PreFinProofs.finAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)

/-- **Lookup**: `fam j (a) ≡ let y = a in look (din j) (proj j famTable)`, everywhere
in a term. The argument runs once. -/
theorem finSeq_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv FinEff.pure Γ₀ Δ t (finSeq t) A :=
  PreFinProofs.finSeq_equiv h

/-- **Every slot valuation is realized**: a value of the family table type,
whatever codes it holds, is the family table of some value tables. -/
theorem slot_realized (v : CVal α Σ' (famTy (α := α) (J := J) (din := din) (dout := dout))) :
    ∃ tt : FinTables α Σ' J din dout, famVal tt id = v :=
  PreFinProofs.slot_realized v

/-- **Dispatch**: at an input `y`, `fam j (y)` is the entry selected by `y` in the
generator's own table, the `j`-th entry of the family table. -/
theorem dispatch_equiv {n : Nat} {β : BoundCtx (Ty α) n} (j : J.Idx) :
    Equiv FinEff.pure Γ₀ (β.snoc (din j).ty) (.op (FinSig.fam j : Σ') (.bv 0))
      (FTy.look (din j) (PreEnum.proj j famTable)) (dout j) :=
  PreFinProofs.dispatch_equiv j

variable [∀ k, Preorder (P k)]

/-- **Each valuation gives central pure lookup maps**: in `finModel tt`, `fam j`
answers at once with the table entry of its input's canonical value. -/
theorem finModel_fam (tt : FinTables α Σ' J din dout) (j : J.Idx)
    (x : CVal α Σ' ((din j).ty (α := α))) :
    Isotope.Semantics.InstructionModel.eval (finModel tt) (FinSig.fam j : Σ') x =
      pure (tt j ((din j).toIdx x)) :=
  rfl


local notation "Q" => Ordered.caseTheory (finTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout))

/-- **Readback from the value-table models.** -/
theorem refine_of_finrun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (tt : FinTables α Σ' J din dout) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (finrun tt d ρ) ⊆ Tagged.outcomes (finrun tt e ρ)) :
    Refinement FinEff.pure Γ₀ Q Δ t u A :=
  PreFinProofs.refine_of_finrun d e le

/-- Refinement includes the runs of every value-table model. -/
theorem finrun_le_of_refinement (tt : FinTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Refinement FinEff.pure Γ₀ Q Δ t u A) (ρ : BoundEnv (CVal α Σ') Δ) :
    Tagged.outcomes (finrun tt d ρ) ⊆ Tagged.outcomes (finrun tt e ρ) :=
  PreFinProofs.finrun_le_of_valid tt d e (Ordered.valid_of_refinement FinEff.pure h d e) ρ

/-- **Ordered strong Elgot conservativity with a finite family of pure generators
with finite product/sum inputs**, at every bound context. -/
theorem refinement_iff_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement FinEff.pure Γ₀ Q Δ t u A ↔
      OrderedLocallySmallValidity FinEff.pure
        (Ordered.embedTheory (finTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (J := J) (din := din) (dout := dout)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement FinEff.pure h d e, PreFinProofs.refinement_of_valid d e⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin
