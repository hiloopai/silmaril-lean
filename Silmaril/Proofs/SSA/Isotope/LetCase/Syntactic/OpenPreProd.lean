module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Substitution.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreorder
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.NativeReflection

/-! # Proofs: product-tree pure generators and a primitive preorder over free contexts

#8172's transport for `PrSig`, at any purity test `pe` with any `HasEff`
instance. Soundness, the pullback and substitution hold at every test.
Completeness takes the closed conservativity at `pe` as a hypothesis
(`refinement_of_openValid`). `OpenPreProd` uses the test `false`, closed by
`PreProd.refinement_iff_valid`. `OpenPreFam` uses `PreFam.FEff.pure`, closed by
`PreFam.refinement_iff_valid`.
- **purity and effect witnesses survive packing**: packing substitutes pure
  projection paths for names (`pack_pure`), and it keeps every primitive call
  with its own generator (`pack_op`). So purity witnesses are those of the open
  term;
- **open typing coherence** follows from closed coherence in every member of
  the ordered strong Elgot class (`OpenPreorderProofs.coherent_open`, now for
  any signature);
- **open value coherence**: in every member, an open pure term, such as a
  nested generator application over free names, denotes `J.map` of a value map
  (`open_pure_value`), from the class's pure-instruction hypothesis;
- **pullback = direct**: the typed pure interpretation of the closed axioms
  (`openTheory`) and the direct open axioms generate the same refinement. A
  direct axiom with any argument (pure, nested, or effectful) first sequences
  its argument;
- then the closed conservativity at the packed environment, and #8114's
  unpacking over a name-resolved context.
-/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreProdProofs

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Derivation Refinement Tm TypedRelation DerivSubst AbortSequence Pure)
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj ctxObj boundObj boundVar)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote TypingCoherent)
open Structural.Finite.Stop.PureAtom.PreProd (PrSig PTy prodTheory)
open OpenPreProd (openProdTheory)
open OpenPreorderProofs (coherent_closed coherent_open bv0_section pack_le)

/-! ## Packing preserves purity and effect witnesses -/

section Pack

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν]

omit [TypeFormers τ] [HasTy Φ τ] in
/-- Packing a pure term gives a pure term. -/
theorem pack_pure (Γ : Ctx ν τ) {n : Nat} {t : Tm ν Φ n} (h : Pure pe t) : Pure pe (pack Γ t) :=
  pure_substAll pe h (fun x => OpenReflectionProofs.freeVarTm_pure pe Γ x)
    (fun i => NativeReflectionProofs.boundVarTm_pure pe i)

omit [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] in
/-- Packing keeps each primitive call with its own generator. -/
theorem pack_op (Γ : Ctx ν τ) {n : Nat} (f : Φ) (t : Tm ν Φ n) :
    pack Γ (.op f t) = .op f (pack Γ t) :=
  rfl

/-- A primitive call sequences its argument: `op f t ≡ let x = t in op f x`, at
any purity test. -/
theorem op_seq_at {Γ : Ctx ν τ} {m : Nat} {γ : BoundCtx τ m} {f : Φ} {t : Tm ν Φ m}
    (ht : HasType Φ Γ γ t (instrSrc f)) :
    LocallyNameless.Equiv pe Γ γ (.op f t) (.let₁ t (.op f (.bv 0))) (instrTrg f) := by
  have e1 : LocallyNameless.Equiv pe Γ γ (.let₁ (.op f t) (.bv 0)) (.op f t) (instrTrg f) :=
    .ax (.structural (.letEta _)) (.let₁ (.op ht) .bv) (.op ht)
  have e2 : LocallyNameless.Equiv pe Γ γ (.let₁ (.op f t) (.bv 0))
      (.let₁ t (.let₁ (.op f (.bv 0)) (.bv 0))) (instrTrg f) :=
    .ax (.sequencing (.bindOp _ _)) (.let₁ (.op ht) .bv) (.let₁ ht (.let₁ (.op .bv) .bv))
  have e3 : LocallyNameless.Equiv pe Γ (γ.snoc (instrSrc f)) (.let₁ (.op f (.bv 0)) (.bv 0))
      (.op f (.bv 0)) (instrTrg f) :=
    .ax (.structural (.letEta _)) (.let₁ (.op .bv) .bv) (.op .bv)
  exact e1.symm.trans (e2.trans (.let₁ (.refl ht) e3))

end Pack

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} [∀ k, Preorder (P k)] {ν : Type} [DecidableEq ν]

local notation "Σ'" => PrSig G gsrc gtrg K P src trg
local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "Q₀" => prodTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg)
local notation "Qo" => openProdTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg) (ν := ν)

/-! ## The open model class -/

section Semantic

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel (Ty α) V) [InstructionModel J M (PrSig G gsrc gtrg K P src trg)]

omit [∀ k, Preorder (P k)] in
/-- **Open value coherence**: an open pure term, e.g. a nested generator
application over free names, denotes `J.map` of a value map. -/
theorem open_pure_value
    (pureInstr : ∀ f : Σ', IsPure false f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm ν Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ β t A) (hp : Pure false t) :
    ∃ p : envObj M Γ β ⟶ M.obj A, denote J M d = J.map p :=
  Semantics.Categorical.denote_pure_factor J M pureInstr d hp

variable [∀ X Y : C, Preorder (X ⟶ Y)]

/-- **A model of the closed axioms satisfies the direct open axioms**, whatever
the argument: it may contain nested pure applications over free names. -/
theorem open_axioms_of_closed (L : LetIter.Semantics.Categorical.Ordered.Laws C)
    (coh₀ : TypingCoherent J M Empty Σ')
    (hR₀ : ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m}
      {B : Ty α}, Ordered.embedTheory Q₀ γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B),
        LetIter.Semantics.Categorical.denote J M dx ≤ LetIter.Semantics.Categorical.denote J M dy)
    {Γ : Ctx ν (Ty α)} {m : Nat} {γ : BoundCtx (Ty α) m} {x y : Tm ν Σ' m} {B : Ty α}
    (h : Qo γ x y B) (dx : Derivation Σ' Γ γ x B) (dy : Derivation Σ' Γ γ y B) :
    denote J M dx ≤ denote J M dy := by
  obtain ⟨k, p, q, t, hpq, rfl, rfl⟩ := h
  have hx := dx.toHasType
  cases hx with
  | op ht =>
    obtain ⟨dt⟩ := Derivation.ofHasType ht
    have cohν : TypingCoherent J M ν Σ' := coherent_open J M coh₀
    rw [cohν dx (.op dt), cohν dy (.op (f := (.prim k q : Σ')) dt)]
    have h₀ := hR₀ ⟨.op (.prim k p) (.bv 0), .op (.prim k q) (.bv 0),
        ⟨k, p, q, .bv 0, hpq, rfl, rfl⟩, rfl, rfl⟩
      (Morphism.CaseIter.derivation (Derivation.op (Φ := Σ') (Γ := Γ₀)
        (β := BoundCtx.nil.snoc (src k)) (f := .prim k p) (.bv (ι := 0))))
      (Morphism.CaseIter.derivation (Derivation.op (Φ := Σ') (Γ := Γ₀)
        (β := BoundCtx.nil.snoc (src k)) (f := .prim k q) (.bv (ι := 0))))
    rw [Semantics.Categorical.Embedded.denote_derivation,
      Semantics.Categorical.Embedded.denote_derivation] at h₀
    change J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc (src k)) 0) ≫
        InstructionModel.denote (J := J) (M := M) (.prim k p : Σ') ≤
      J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc (src k)) 0) ≫
        InstructionModel.denote (J := J) (M := M) (.prim k q : Σ') at h₀
    have hI : InstructionModel.denote (J := J) (M := M) (.prim k p : Σ') ≤
        InstructionModel.denote (J := J) (M := M) (.prim k q : Σ') := by
      have := L.comp_mono (le_refl (J.map (lift (toUnit (M.obj (src k)))
        (lift (toUnit (M.obj (src k))) (𝟙 (M.obj (src k))))))) h₀
      simpa only [← Category.assoc, ← J.map_comp, bv0_section, J.map_id, Category.id_comp] using this
    exact L.comp_mono le_rfl hI

end Semantic

/-! ## Soundness and completeness -/

variable {ε : Type} [HasEff (PrSig G gsrc gtrg K P src trg) ε] (pe : ε)

/-- **Soundness**: open refinement over the direct open axioms holds in every
open ordered strong Elgot model. -/
theorem openValid_of_refinement {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α}
    (h : Refinement pe Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A) :
    OpenElgotValid pe Γ Qo da db := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord L coh₀ shared pure hOpen
  let _ := ord
  have cohC : TypingCoherent J M ν Σ' := coherent_open J M (coherent_closed J M coh₀)
  rw [Semantics.Categorical.Embedded.denote_derivation,
    Semantics.Categorical.Embedded.denote_derivation]
  exact Semantics.Categorical.denote_le_of_refinement J M
    (Semantics.Categorical.Embedded.freydLaws_of_laws L) cohC shared pure
    (fun hr dx dy => by
      have := hOpen hr dx dy
      rwa [Semantics.Categorical.Embedded.denote_derivation,
        Semantics.Categorical.Embedded.denote_derivation] at this) h da db

/-- The typed pure interpretation of the closed axioms is contained in the
direct open axioms. -/
theorem direct_of_pullback {Γ : Ctx ν (Ty α)} {m : Nat} {γ : BoundCtx (Ty α) m}
    {x y : Tm ν Σ' m} {B : Ty α} (h : openTheory pe Q₀ Γ γ x y B) :
    Qo γ x y B ∨ AbortSequence Γ γ x y B := by
  rcases h with h | h
  · cases h with
    | interp h₀ _ _ _ _ =>
      obtain ⟨k, p, q, t, hpq, rfl, rfl⟩ := h₀
      exact Or.inl ⟨k, p, q, _, hpq, rfl, rfl⟩
  · exact Or.inr h

/-- **Completeness**: open ordered strong Elgot validity over a name-resolved
free context reflects into open refinement over the direct axioms. -/
theorem refinement_of_openValid
    (hclosed : ∀ {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
      (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A),
      LetIter.Semantics.Categorical.Ordered.OrderedLocallySmallValidity pe
        (Ordered.embedTheory Q₀) (Morphism.CaseIter.derivation da)
        (Morphism.CaseIter.derivation db) → Refinement pe Γ₀ (Ordered.caseTheory Q₀) β a b A)
    {Γ : Ctx ν (Ty α)} (hΓ : NameResolved Γ) {n : Nat}
    {β : BoundCtx (Ty α) n} {a b : Tm ν Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A)
    (hv : OpenElgotValid pe Γ Qo da db) :
    Refinement pe Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A := by
  have hpa := pack_hasType (Φ := Σ') pe da.toHasType
  have hpb := pack_hasType (Φ := Σ') pe db.toHasType
  rw [envObj_ty] at hpa hpb
  obtain ⟨dpa⟩ := Derivation.ofHasType hpa
  obtain ⟨dpb⟩ := Derivation.ofHasType hpb
  have hcv : LetIter.Semantics.Categorical.Ordered.OrderedLocallySmallValidity pe
      (Ordered.embedTheory Q₀) (Morphism.CaseIter.derivation dpa)
      (Morphism.CaseIter.derivation dpb) := by
    intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord L coh₀ shared pure hR₀
    let _ := ord
    have cohC₀ : TypingCoherent J M Empty Σ' := coherent_closed J M coh₀
    have hle := hv J M ord L coh₀ shared pure (fun hr dx dy => by
      rw [Semantics.Categorical.Embedded.denote_derivation,
        Semantics.Categorical.Embedded.denote_derivation]
      exact open_axioms_of_closed J M L cohC₀ hR₀ hr dx dy)
    rw [Semantics.Categorical.Embedded.denote_derivation,
      Semantics.Categorical.Embedded.denote_derivation] at hle
    rw [Semantics.Categorical.Embedded.denote_derivation,
      Semantics.Categorical.Embedded.denote_derivation]
    exact pack_le J M L cohC₀ da db hle dpa dpb
  have hcr := hclosed dpa dpb hcv
  have hcr' : Refinement pe Γ₀ (theory Q₀)
      (.snoc .nil (envObj (nativeTypeModel (τ := Ty α) (Φ := Σ') pe) Γ β).obj.ty)
      (pack Γ a) (pack Γ b) A := by
    rw [envObj_ty]
    exact hcr
  exact (OpenTheoryProofs.refinement_of_pack pe hΓ da.toHasType db.toHasType hcr').monotone
    (direct_of_pullback pe)

/-- The direct open axioms are derivable from the typed pure interpretation of
the closed axioms, by sequencing the argument, whatever it is. -/
theorem pullback_of_direct {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α}
    (h : Refinement pe Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A) :
    Refinement pe Γ (openTheory pe Q₀ Γ) β a b A := by
  refine Refinement.bind (fun {m γ' x y B} r ha hb => ?_) h
  rcases r with ⟨k, p, q, t, hpq, rfl, rfl⟩ | r
  · cases ha with
    | op ht =>
      have inst : openTheory pe Q₀ Γ (γ'.snoc (src k)) (.op (.prim k p : Σ') (.bv 0))
          (.op (.prim k q : Σ') (.bv 0)) (trg k) :=
        Or.inl (OpenInstance.interp (β₀ := BoundCtx.nil.snoc (src k)) (σ := fun _ => .bv 0)
          (show Q₀ (BoundCtx.nil.snoc (src k)) (.op (.prim k p : Σ') (.bv 0))
            (.op (.prim k q : Σ') (.bv 0)) (trg k) from ⟨k, p, q, .bv 0, hpq, rfl, rfl⟩)
          (.op .bv) (.op .bv) (fun i => Fin.cases .bv (fun j => j.elim0) i) (fun _ => .bv))
      have step : Refinement pe Γ (openTheory pe Q₀ Γ) γ'
          (.let₁ t (.op (.prim k p : Σ') (.bv 0))) (.let₁ t (.op (.prim k q : Σ') (.bv 0)))
          (trg k) :=
        Refinement.let₁ (Refinement.refl ht) (.primitive inst (.op .bv) (.op .bv))
      exact (Refinement.equiv (op_seq_at pe ht)).trans
        (step.trans (Refinement.equiv (op_seq_at pe (f := (.prim k q : Σ')) ht).symm))
  · exact .primitive (Or.inr r) ha hb

/-- Typed pure environment substitution carries open refinement to the target
context. -/
theorem refinement_substAll {ν' : Type} [DecidableEq ν'] {Γ : Ctx ν (Ty α)} {Γ' : Ctx ν' (Ty α)}
    {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m} {a b : Tm ν Σ' n} {A : Ty α}
    {ρ : ν → Tm ν' Σ' m} {σ : Fin n → Tm ν' Σ' m}
    (h : Refinement pe Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (s : PureEnvSubst pe Γ Γ' β δ ρ σ) :
    Refinement pe Γ' (fun γ x y B =>
        openProdTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
          (trg := trg) (ν := ν') γ x y B ∨ AbortSequence Γ' γ x y B) δ
      (substAll ρ σ a) (substAll ρ σ b) A := by
  refine Syntactic.refinement_substAll pe (fun s r => ?_) h s
  rcases r with ⟨k, p, q, t, hpq, rfl, rfl⟩ | r
  · exact Or.inl ⟨k, p, q, _, hpq, rfl, rfl⟩
  · exact Or.inr (abortSequence_substAll pe s r)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreProdProofs
