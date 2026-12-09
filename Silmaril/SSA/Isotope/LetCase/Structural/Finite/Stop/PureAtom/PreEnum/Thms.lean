module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Valid

/-! # Ordered Elgot conservativity with a pure generator between finite enumerations

Scope:
- closed syntax over `ESig G gsrc gtrg K P src trg In Out`: `PreProd`'s
  product-tree pure generators and preordered effectful primitives, plus **one
  pure generator** `d : In.ty → Out.ty`. `In` and `Out` are nonempty finite sum
  trees of `unit` (`ETy`);
- the purity test `EEff.pure`: the generators and `d` are pure;
- the theory `enumTheory`: `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q` on
  the original primitives, with abort sequencing. No axiom mentions `d` or a
  generator;
- every bound context.

Every model of the ordered strong Elgot class interprets `d` as a value map,
which is a fixed truth table `In.Idx → Out.Idx`. So equal inputs select equal
results, while distinct inputs are independent.

Method:
- **the typed table**: `table = tableTm In (fun p => d(lit p))`, one entry of
  type `Out.ty` per canonical input. It has the recursive product type
  `tabTy Out In`;
- **lookup** (`eSeq_equiv`): `d(a) ≡ let y = a in look In table`, derivably.
  `look` cases on the input and projects the table one level of the input tree
  at a time. The proof (`look_equiv`) uses case eta on the input,
  unit eta and pure pair beta. The argument runs once;
- **elimination** (`elim_equiv`): `t ≡ let x = table in eAbs 0 t`. `eAbs 0 t`
  looks calls up in the slot `x` and calls no `d` (`eAbs_efree`);
- **every truth table**: `enumModel tt` interprets `d` by `tt`, and every such
  model is in the class at `EEff.pure`. Every value of the table slot is
  `tabVal tt id` for some `tt`, so the truth tables realize every valuation of
  the table;
- on the `d`-free body, a table run is `PreProd`'s run with the slot at the
  table's value, so `PreProd`'s readback at the context with the slot applies.
  The body refinement transports from `PrSig`'s test to `EEff.pure`, and
  `let x = table in _` reassembles it.

Results: `look_equiv`, `proj_table`, `elim_equiv`, `eSeq_equiv`, `refine_of_erun`,
`erun_le_of_refinement` and **`refinement_iff_valid`**.

`PreTable`'s `B → B` discriminator is the case `In = Out = sum one one`. It is
proved separately there, with a hand-written lookup.

Not covered:
- products or the empty type inside `In` or `Out`, and non-enumerated types;
- more than one sum-valued pure generator;
- pure equations or orders;
- free names.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)
open ETy

section Lookup

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {Out : ETy}

/-- **Lookup reconstruction**, at any signature and purity test: if every entry
of the table `x` is the body `F` at that input, then `F ≡ look A x`. The proof
uses case eta on the input, unit eta, and the equations of the entries. -/
theorem look_equiv (A : ETy) {m : Nat} {γ : BoundCtx (Ty α) m} {F : Tm Empty Φ (m + 1)}
    {x : Tm Empty Φ m} (hF : HasType Φ Γ₀ (γ.snoc A.ty) F (Out.ty (α := α)))
    (hx : HasType Φ Γ₀ γ x (ETy.tabTy (α := α) Out A))
    (h : ∀ p : A.Idx, Equiv pe Γ₀ γ (proj p x) (F.instantiate (lit p)) (Out.ty (α := α))) :
    Equiv pe Γ₀ (γ.snoc A.ty) F (look A x.lift) (Out.ty (α := α)) :=
  PreEnumProofs.look_equiv A hF hx h

/-- The entry of a pure table term at `p` is the term given for `p`. -/
theorem proj_table {m : Nat} {γ : BoundCtx (Ty α) m} {A : ETy} (p : A.Idx)
    {f : A.Idx → Tm Empty Φ m} (hp : ∀ q, LocallyNameless.Pure pe (f q))
    (hf : ∀ q, HasType Φ Γ₀ γ (f q) (Out.ty (α := α))) :
    Equiv pe Γ₀ γ (proj p (tableTm A f)) (f p) (Out.ty (α := α)) :=
  PreEnumProofs.proj_table p hp hf

end Lookup

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {In Out : ETy}

local notation "Σ'" => ESig G gsrc gtrg K P src trg In Out

/-- **Reconstruction**: a term is the leading binding of the pure truth table
over its `d`-free body. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv EEff.pure Γ₀ Δ t (.let₁ table (eAbs 0 t)) A :=
  PreEnumProofs.elim_equiv h

/-- The body calls no discriminator. -/
theorem eAbs_efree {m : Nat} (k : Fin (m + 1)) (t : Tm Empty Σ' m) : EFree (eAbs k t) :=
  PreEnumProofs.eAbs_efree k t

/-- The body is typed at the context with the slot. -/
theorem eAbs_typed {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    HasType Σ' Γ₀ (Δ.snoc (ETy.tabTy (α := α) Out In)) (eAbs 0 t) A :=
  PreEnumProofs.eAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)

/-- **Lookup**: `d(a) ≡ let y = a in look In table`, everywhere in a term. The
argument runs once. -/
theorem eSeq_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) : Equiv EEff.pure Γ₀ Δ t (eSeq t) A :=
  PreEnumProofs.eSeq_equiv h

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (enumTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (In := In) (Out := Out))

/-- **Readback from the truth-table models.** -/
theorem refine_of_erun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (tt : In.Idx → Out.Idx) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (erun tt d ρ) ⊆ Tagged.outcomes (erun tt e ρ)) :
    Refinement EEff.pure Γ₀ Q Δ t u A :=
  PreEnumProofs.refine_of_erun d e le

/-- Refinement includes the runs of every truth-table model. -/
theorem erun_le_of_refinement (tt : In.Idx → Out.Idx) {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Refinement EEff.pure Γ₀ Q Δ t u A) (ρ : BoundEnv (CVal α Σ') Δ) :
    Tagged.outcomes (erun tt d ρ) ⊆ Tagged.outcomes (erun tt e ρ) :=
  PreEnumProofs.erun_le_of_valid tt d e (Ordered.valid_of_refinement EEff.pure h d e) ρ

/-- **Ordered strong Elgot conservativity with a pure enumeration generator**, at
every bound context. -/
theorem refinement_iff_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement EEff.pure Γ₀ Q Δ t u A ↔
      OrderedLocallySmallValidity EEff.pure
        (Ordered.embedTheory (enumTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (In := In) (Out := Out)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement EEff.pure h d e, PreEnumProofs.refinement_of_valid d e⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum
