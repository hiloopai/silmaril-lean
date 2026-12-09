module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreRes.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreGen.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreRes

/-! # Pure generators with typed results over name-resolved free contexts

Scope:
- the signature `PreRes.RSig G gsrc gtrg K P src trg J din dout`: `PreProd`'s
  product-tree pure generators, a finite family of pure generators
  `fam j : din j → dout j` with enumeration inputs and arbitrary result types, and preordered effectful primitives;
- the purity test `PreRes.REff.pure`: both kinds of pure generators are pure;
- any name universe, any bound context, and a free context `Γ` that is
  `NameResolved` for completeness. Soundness needs no hypothesis on `Γ`;
- the direct open axioms `openResTheory`: `op (prim (inl k) p) t ⊑
  op (prim (inl k) q) t` for `p ≤ q`, with `t` any open term, plus abort
  sequencing in `Γ`.

The model class is exactly that of `OrderedLocallySmallValidity` at
`REff.pure`. In it both kinds of pure generators are value maps, so open pure
terms over free names, such as family calls on a free argument, denote central
maps (`OpenPreGen.open_pure_value`). Packing preserves purity
(`OpenPreGen.pack_pure`).

Method. #8192/#8198's transport is now parametric in the purity test
(`OpenPreProdProofs`) and is reused at `REff.pure`:
- open typing coherence follows from closed coherence;
- a model of the closed axioms satisfies the direct open ones;
- open inequalities pack to closed ones;
- the closed `PreRes.refinement_iff_valid` gives completeness at the packed
  environment, and #8114's unpacking returns to `Γ`.
The family's theory and `PrSig`'s full primitive theory have the same
refinements and the same models, because the generator-key axioms are reflexive.

Results:
- `fam_call_pure`, `pack_pure_fam`, `open_central`: family and product-generator
  calls on pure open arguments are pure, packing keeps them pure, and in every
  model of the class an open pure term denotes `J.map` of a value map;
- `pullback_iff_direct`: the typed pullback of the closed family axioms and the
  direct open axioms generate the same refinement;
- `open_elgot_valid_of_refinement`: soundness, at every free context;
- **`open_refinement_iff_elgot`**: over a name-resolved free context, open
  refinement is exactly open ordered strong Elgot validity;
- `refinement_substAll`: typed pure environment substitution transports open
  refinement.

Not covered:
- anonymous or ill-resolved slots;
- non-enumerated generator inputs;
- pure equations or orders.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreRes

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Pure Refinement Tm AbortSequence)
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj)
open Structural.Finite.Stop.PureAtom.PreProd (PTy)
open Structural.Finite.Stop.PureAtom.PreEnum (ETy)
open Structural.Finite.Stop.PureAtom.PreRes (RSig resTheory REff)

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {J : ETy} {din : J.Idx → ETy} {dout : J.Idx → Ty α} [∀ k, Preorder (P k)]
  {ν : Type} [DecidableEq ν]

local notation "Σ'" => RSig G gsrc gtrg K P src trg J din dout
local notation "Qf₀" => resTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg) (J := J) (din := din) (dout := dout)
local notation "Qo" => openResTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg) (J := J) (din := din) (dout := dout) (ν := ν)

omit [∀ k, Preorder (P k)] [DecidableEq ν] in
/-- A family call on a pure open argument is pure: the family is central at
`REff.pure`, whatever free names the argument mentions. -/
theorem fam_call_pure (j : J.Idx) {n : Nat} {t : Tm ν Σ' n} (h : Pure REff.pure t) :
    Pure REff.pure (.op (RSig.fam j : Σ') t) :=
  .op rfl h

omit [∀ k, Preorder (P k)] in
/-- Packing preserves purity at `REff.pure`. -/
theorem pack_pure_fam (Γ : Ctx ν (Ty α)) {n : Nat} {t : Tm ν Σ' n} (h : Pure REff.pure t) :
    Pure REff.pure (pack Γ t) :=
  OpenPreGen.pack_pure REff.pure Γ h

omit [∀ k, Preorder (P k)] in
/-- **Open centrality**: in a model whose pure primitives at `REff.pure` are value
maps, as in every member of the class, an open pure term, such as a family call
on a free argument, denotes `J.map` of a value map. -/
theorem open_central {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J' : V ⥤ C) [StrongElgotFreydCategory J']
    (M : TypeModel (Ty α) V) [InstructionModel J' M Σ']
    (pureInstr : ∀ f : Σ', IsPure REff.pure f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J') (M := M) f = J'.map p)
    {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm ν Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ β t A) (hp : Pure REff.pure t) :
    ∃ p : envObj M Γ β ⟶ M.obj A, Semantics.Categorical.denote J' M d = J'.map p :=
  OpenPreGen.open_pure_value J' M pureInstr d hp

/-- The pullback of the closed family axioms and the direct open axioms generate
the same open refinement. -/
theorem pullback_iff_direct {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α} :
    Refinement REff.pure Γ (openTheory REff.pure Qf₀ Γ) β a b A ↔
      Refinement REff.pure Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A :=
  ⟨fun h => h.monotone OpenPreResProofs.direct_of_pullback, OpenPreResProofs.pullback_of_direct⟩

/-- **Soundness**, at every free context. -/
theorem open_elgot_valid_of_refinement {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α}
    (h : Refinement REff.pure Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A) :
    OpenElgotValid REff.pure Γ Qo da db :=
  (OpenPreResProofs.openValid_prod_iff_fam da db).1
    (OpenPreProdProofs.openValid_of_refinement REff.pure
      (OpenPreResProofs.refine_iff_prod_fam.2 h) da db)

/-- **Open refinement with typed-result pure generators is exactly open
ordered strong Elgot validity**, over a name-resolved free context. -/
theorem open_refinement_iff_elgot {Γ : Ctx ν (Ty α)} (hΓ : NameResolved Γ) {n : Nat}
    {β : BoundCtx (Ty α) n} {a b : Tm ν Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A) :
    Refinement REff.pure Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A ↔
      OpenElgotValid REff.pure Γ Qo da db :=
  ⟨fun h => open_elgot_valid_of_refinement h da db,
    fun hv => OpenPreResProofs.refine_iff_prod_fam.1
      (OpenPreProdProofs.refinement_of_openValid REff.pure
        (fun da db hv => OpenPreResProofs.closed_complete da db hv) hΓ da db
        ((OpenPreResProofs.openValid_prod_iff_fam da db).2 hv))⟩

/-- Typed pure environment substitution transports open refinement. -/
theorem refinement_substAll {ν' : Type} [DecidableEq ν'] {Γ : Ctx ν (Ty α)}
    {Γ' : Ctx ν' (Ty α)} {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {a b : Tm ν Σ' n} {A : Ty α} {ρ : ν → Tm ν' Σ' m} {σ : Fin n → Tm ν' Σ' m}
    (h : Refinement REff.pure Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (s : PureEnvSubst REff.pure Γ Γ' β δ ρ σ) :
    Refinement REff.pure Γ' (fun γ x y B =>
        openResTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
          (trg := trg) (J := J) (din := din) (dout := dout) (ν := ν') γ x y B ∨
          AbortSequence Γ' γ x y B) δ
      (substAll ρ σ a) (substAll ρ σ b) A :=
  OpenPreResProofs.refine_iff_prod_fam.1
    (OpenPreProdProofs.refinement_substAll REff.pure (OpenPreResProofs.refine_iff_prod_fam.2 h) s)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreRes
