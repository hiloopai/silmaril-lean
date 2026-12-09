module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreProd

/-! # Product-tree pure generators and a primitive preorder over free contexts

Scope:
- the signature `PreProd.PrSig G gsrc gtrg K P src trg`:
  - pure generators `gen g : gsrc g → (gtrg g).ty`, any argument type, with a
    finite product tree of atoms and unit as result. They are the only
    primitives passing the purity test `false`;
  - effectful primitives with a `Preorder` on each fibre;
- any name universe, any bound context, and a free context `Γ` that is
  `NameResolved` for completeness. Soundness needs no hypothesis on `Γ`;
- the direct open axioms `openProdTheory`, with any open argument, plus abort
  sequencing in `Γ`.

The model class is exactly that of `OrderedLocallySmallValidity` at purity test
`false`. The transport is #8192's, now proved at `PrSig`:
- packing preserves purity and effect witnesses (`OpenPreGen.pack_pure`,
  `OpenPreGen.pack_op`);
- open typing and value coherence follow from the class
  (`OpenPreGen.open_coherent`, `OpenPreGen.open_pure_value`);
- the closed `PreProd` conservativity at the packed environment, then #8114's
  unpacking.

Results: `pullback_iff_direct`, `open_elgot_valid_of_refinement`,
**`open_refinement_iff_elgot`** over a name-resolved free context, and
`refinement_substAll`. `OpenPreGen` is the specialization to atom results.

Not covered:
- anonymous or ill-resolved slots;
- sum or empty components in pure results;
- pure equations, or orders involving pure generators;
- axioms between arbitrary terms.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreProd

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Refinement Tm AbortSequence)
open Structural.Finite.Stop.PureAtom.PreProd (PrSig PTy prodTheory)

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} [∀ k, Preorder (P k)] {ν : Type} [DecidableEq ν]

local notation "Σ'" => PrSig G gsrc gtrg K P src trg
local notation "Q₀" => prodTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg)
local notation "Qo" => openProdTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg) (ν := ν)

/-- The pullback of the closed axioms and the direct open axioms generate the
same open refinement. -/
theorem pullback_iff_direct {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α} :
    Refinement false Γ (openTheory false Q₀ Γ) β a b A ↔
      Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A :=
  ⟨fun h => h.monotone (OpenPreProdProofs.direct_of_pullback false),
    OpenPreProdProofs.pullback_of_direct false⟩

/-- **Soundness**, at every free context. -/
theorem open_elgot_valid_of_refinement {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α}
    (h : Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A) :
    OpenElgotValid false Γ Qo da db :=
  OpenPreProdProofs.openValid_of_refinement false h da db

/-- **Open refinement with product-tree pure generators is exactly open ordered
strong Elgot validity**, over a name-resolved free context. -/
theorem open_refinement_iff_elgot {Γ : Ctx ν (Ty α)} (hΓ : NameResolved Γ) {n : Nat}
    {β : BoundCtx (Ty α) n} {a b : Tm ν Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A) :
    Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A ↔
      OpenElgotValid false Γ Qo da db :=
  ⟨fun h => OpenPreProdProofs.openValid_of_refinement false h da db,
    OpenPreProdProofs.refinement_of_openValid false
      (fun da db hv => (Structural.Finite.Stop.PureAtom.PreProd.refinement_iff_valid da db).2 hv)
      hΓ da db⟩

/-- Typed pure environment substitution transports open refinement. -/
theorem refinement_substAll {ν' : Type} [DecidableEq ν'] {Γ : Ctx ν (Ty α)}
    {Γ' : Ctx ν' (Ty α)} {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {a b : Tm ν Σ' n} {A : Ty α} {ρ : ν → Tm ν' Σ' m} {σ : Fin n → Tm ν' Σ' m}
    (h : Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (s : PureEnvSubst false Γ Γ' β δ ρ σ) :
    Refinement false Γ' (fun γ x y B =>
        openProdTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
          (trg := trg) (ν := ν') γ x y B ∨ AbortSequence Γ' γ x y B) δ
      (substAll ρ σ a) (substAll ρ σ b) A :=
  OpenPreProdProofs.refinement_substAll false h s

end Silmaril.Isotope.LetCase.Syntactic.OpenPreProd
