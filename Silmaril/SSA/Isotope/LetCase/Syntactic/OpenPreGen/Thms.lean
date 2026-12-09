module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreGen.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreProd

/-! # Pure generators and a primitive preorder over name-resolved free contexts

Scope:
- the mixed-purity signature `PreGen.GSig G gsrc gty K P src trg`:
  - pure generators `gen g : gsrc g → gty g`, any argument type, atom result.
    They are the only primitives passing the purity test `false`;
  - effectful primitives `prim k p : src k → trg k`, with a `Preorder` on each
    fibre;
- any name universe, any bound context, and a free context `Γ` that is
  `NameResolved` for completeness. Soundness needs no hypothesis on `Γ`;
- the direct open axioms `openGenTheory`: `op (prim k p) t ⊑ op (prim k q) t`
  for `p ≤ q`, with `t` any open term. `t` may hold nested pure applications
  over free names, or effectful calls. Plus abort sequencing in `Γ`.

The model class is exactly that of `OrderedLocallySmallValidity` at purity test
`false`: the locally small ordered strong Elgot class with closed typing
coherence, in which pure generators denote value maps. Validity
(`OpenElgotValid false`) quantifies over its members that satisfy the direct
open axioms.

Method (#8172's transport, at the mixed purity test):
- **purity and effect witnesses survive packing**: `pack_pure`, `pack_op`;
- **open typing coherence** follows from closed coherence (`open_coherent`),
  because the packing comparison is a split epimorphism;
- **open value coherence**: an open pure term denotes `J.map` of a value map
  (`open_pure_value`);
- a model of the closed axioms satisfies the direct open axioms, by cancelling
  the variable read. An open inequality packs to the closed one;
- then #8185's closed conservativity at the packed environment, and #8114's
  unpacking over a name-resolved context.

Results:
- `pullback_iff_direct`: the typed pure interpretation of the closed axioms in
  `Γ` (`openTheory`) and the direct open axioms generate the same refinement.
  A direct axiom first sequences its argument, whatever it is.
- `open_elgot_valid_of_refinement`: soundness, at every free context.
- **`open_refinement_iff_elgot`**: over a name-resolved free context, open
  native refinement over the direct axioms is exactly open ordered strong
  Elgot validity.
- `refinement_substAll`: typed pure environment substitution transports open
  refinement between free contexts.

Not covered:
- anonymous or ill-resolved slots, which are needed for completeness only;
- composite pure outputs;
- pure equations, or orders involving pure generators;
- axioms between arbitrary terms.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreGen

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (Derivation HasType Pure Refinement Tm AbortSequence)
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj)
open Structural.Finite.Stop.PureAtom.PreGen (GSig genTheory)

section Pack

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν]

omit [TypeFormers τ] [HasTy Φ τ] in
/-- **Packing preserves purity witnesses** at any purity test. -/
theorem pack_pure (Γ : Ctx ν τ) {n : Nat} {t : Tm ν Φ n} (h : Pure pe t) : Pure pe (pack Γ t) :=
  OpenPreProdProofs.pack_pure pe Γ h

omit [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] in
/-- **Packing preserves effect witnesses**: each call keeps its own generator. -/
theorem pack_op (Γ : Ctx ν τ) {n : Nat} (f : Φ) (t : Tm ν Φ n) :
    pack Γ (.op f t) = .op f (pack Γ t) :=
  rfl

end Pack

section Model

variable {α : Type} {ν : Type} [DecidableEq ν]
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel (Ty α) V) {Φ : Type} [HasTy Φ (Ty α)] [InstructionModel J M Φ]

/-- **Open typing coherence**: in a strong Elgot model, closed coherence of the
embedded syntax gives LetCase coherence at every free context. -/
theorem open_coherent
    (coh₀ : LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ) :
    Semantics.Categorical.TypingCoherent J M ν Φ :=
  OpenPreorderProofs.coherent_open J M (OpenPreorderProofs.coherent_closed J M coh₀)

/-- **Open value coherence**: when pure primitives denote value maps, an open
pure term, e.g. a nested pure application over free names, denotes `J.map` of a
value map. -/
theorem open_pure_value {ε : Type} [HasEff Φ ε] {pe : ε}
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm ν Φ n} {A : Ty α}
    (d : Derivation Φ Γ β t A) (hp : Pure pe t) :
    ∃ p : envObj M Γ β ⟶ M.obj A, Semantics.Categorical.denote J M d = J.map p :=
  Semantics.Categorical.denote_pure_factor J M pureInstr d hp

end Model

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gty : G → α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} [∀ k, Preorder (P k)] {ν : Type} [DecidableEq ν]

local notation "Σ'" => GSig G gsrc gty K P src trg
local notation "Q₀" => genTheory (G := G) (gsrc := gsrc) (gty := gty) (K := K) (P := P)
  (src := src) (trg := trg)
local notation "Qo" => openGenTheory (G := G) (gsrc := gsrc) (gty := gty) (K := K) (P := P)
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

/-- **Open mixed-purity preorder refinement is exactly open ordered strong
Elgot validity**, over a name-resolved free context. -/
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
        openGenTheory (G := G) (gsrc := gsrc) (gty := gty) (K := K) (P := P) (src := src)
          (trg := trg) (ν := ν') γ x y B ∨ AbortSequence Γ' γ x y B) δ
      (substAll ρ σ a) (substAll ρ σ b) A :=
  OpenPreProdProofs.refinement_substAll false h s

end Silmaril.Isotope.LetCase.Syntactic.OpenPreGen
