module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Valid

/-! # Ordered Elgot conservativity with a pure Boolean discriminator `d : B → B`

Scope:
- closed syntax over `TSig G gsrc gtrg K P src trg`: `PreProd`'s product-tree
  pure generators and preordered effectful primitives, plus **one pure
  discriminator** `d : B → B` with `B = unit + unit`. Its input type is finite;
- the purity test `TEff.pure`: the generators and `d` are pure;
- the theory `tableTheory`: `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q` on
  the original primitives, with abort sequencing. No axiom mentions `d` or a
  generator;
- every bound context.

Every model of the ordered strong Elgot class interprets `d` as a value map,
which is a fixed truth table on `B`. So equal inputs select equal tags, while
`d(inl ())` and `d(inr ())` are independent.

Method:
- **the table**: `table = (d(inl ()), d(inr ()))`, one entry per canonical input;
- **dispatch** (`tSeq_equiv`): `d(a) ≡ let y = a in case y of inl _ => fst table
  | inr _ => snd table`, derivably, by argument sequencing, case eta on the input,
  unit eta and pure pair beta. The argument runs once;
- **elimination** (`elim_equiv`): `t ≡ let x = table in tAbs 0 t`. `tAbs 0 t`
  reads the slot `x` in place of the table and calls no `d` (`tAbs_dfree`);
- **every truth table**: `tableModel tt` interprets `d` by the table `tt`. All
  four are in the class at `TEff.pure`, so validity includes their runs;
- on the `d`-free body, a table run is `PreProd`'s run with the slot at `tt`.
  The four tables cover every value of the slot `B × B`, so `PreProd`'s readback
  at the context with the slot applies. The body refinement transports from
  `PrSig`'s test to `TEff.pure`, and `let x = table in _` reassembles it.

Results: `refine_of_trun`, `trun_le_of_refinement` and
**`refinement_iff_valid`**.

Not covered:
- discriminators on infinite or non-enumerated input types;
- other sum-valued pure generators, or empty pure results;
- pure equations or orders;
- free names.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg

/-- **Reconstruction**: a term is the leading binding of the pure truth table
over its `d`-free body. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv TEff.pure Γ₀ Δ t (.let₁ table (tAbs 0 t)) A :=
  PreTableProofs.elim_equiv h

/-- The body calls no discriminator. -/
theorem tAbs_dfree {m : Nat} (k : Fin (m + 1)) (t : Tm Empty Σ' m) : TFree (tAbs k t) :=
  PreTableProofs.tAbs_dfree k t

/-- The body is typed at the context with the slot. -/
theorem tAbs_typed {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    HasType Σ' Γ₀ (Δ.snoc TabTy) (tAbs 0 t) A :=
  PreTableProofs.tAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)

/-- **Dispatch**: `d(a) ≡ let y = a in case y of inl _ => fst table | inr _ => snd table`,
everywhere in a term. The argument runs once. -/
theorem tSeq_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv TEff.pure Γ₀ Δ t (tSeq t) A :=
  PreTableProofs.tSeq_equiv h

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tableTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg))

/-- **Readback from the four truth-table models.** -/
theorem refine_of_trun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (tt : Bool × Bool) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (trun tt d ρ) ⊆ Tagged.outcomes (trun tt e ρ)) :
    Refinement TEff.pure Γ₀ Q Δ t u A :=
  PreTableProofs.refine_of_trun d e le

/-- Refinement includes the runs of every truth-table model. -/
theorem trun_le_of_refinement (tt : Bool × Bool) {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Refinement TEff.pure Γ₀ Q Δ t u A) (ρ : BoundEnv (CVal α Σ') Δ) :
    Tagged.outcomes (trun tt d ρ) ⊆ Tagged.outcomes (trun tt e ρ) :=
  PreTableProofs.trun_le_of_valid tt d e (Ordered.valid_of_refinement TEff.pure h d e) ρ

/-- **Ordered strong Elgot conservativity with a pure Boolean discriminator**, at
every bound context. -/
theorem refinement_iff_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement TEff.pure Γ₀ Q Δ t u A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tableTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h d e, PreTableProofs.refinement_of_valid d e⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable
