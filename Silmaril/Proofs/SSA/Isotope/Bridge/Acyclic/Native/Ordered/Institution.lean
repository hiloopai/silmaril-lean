module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Categorical.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
public import Silmaril.SSA.Isotope.Institution.Ordered.Thms

/-! # Proofs: written finite-exit sentences in the ordered refinement institution -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Acyclic (Code FiniteExit Operand)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (denoteRegion unpackLabelExit packLabelExit_unpackLabelExit)
open LetCase.LocallyNameless (Derivation Refinement)

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-! ## Relabelling -/

theorem relabelCode_toSSA_proof (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n} {A : τ} (c : Code P.Instr β A)
    (exit : Nat) : (relabelCode g c).toSSA exit = (c.toSSA exit).mapInstr g.instr := by
  induction c generalizing exit <;>
    simp_all [relabelCode, relabelOperand, Code.toSSA, LambdaSSA.Region.mapInstr,
      Morphism.CaseSSA.erase_mapInstr]

theorem relabelExit_toSSA_proof (g : P ⟶ Q) {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n}
    (c : FiniteExit P.Instr L β) : (relabelExit g c).toSSA = c.toSSA.mapInstr g.instr := by
  induction c <;>
    simp_all [relabelExit, relabelOperand, FiniteExit.toSSA, LambdaSSA.Region.mapInstr,
      Morphism.CaseSSA.erase_mapInstr, relabelCode_toSSA_proof, LambdaSSA.Region.linkExits,
      LambdaSSA.Region.mapInstr_renameLabels]

theorem relabelCode_toLetCase_proof (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n} {A : τ} (c : Code P.Instr β A) :
    (relabelCode g c).toLetCase.1 = c.toLetCase.1.mapInstr g.instr := by
  induction c <;> simp_all [relabelCode, relabelOperand, Code.toLetCase]

theorem tag_relabel (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n} :
    ∀ (L : LambdaSSA.LCtx τ) (i : Nat) {A : τ} (hi : LambdaSSA.At L i A) (a : Operand P.Instr β A),
      (FiniteExit.tag (Φ := Q.Instr) L i hi (relabelOperand g a)).1 =
        (FiniteExit.tag (Φ := P.Instr) L i hi a).1.mapInstr g.instr
  | [], _, _, hi, _ => nomatch hi
  | B :: L, 0, A, hi, a => by
    have h : B = A := Option.some.inj hi
    subst h
    rfl
  | B :: L, i + 1, A, hi, a => by
    have ih := tag_relabel g L i hi a
    simp only [FiniteExit.tag] at ih ⊢
    rw [ih]
    rfl

theorem relabelExit_encode_toSSA_proof (g : P ⟶ Q) {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n}
    (c : FiniteExit P.Instr L β) (exit : Nat) :
    (relabelExit g c).encode.toSSA exit = (c.encode.toSSA exit).mapInstr g.instr := by
  induction c generalizing exit with
  | br hi a =>
    simp only [relabelExit, FiniteExit.encode, Code.toSSA, LambdaSSA.Region.mapInstr, tag_relabel,
      Morphism.CaseSSA.erase_mapInstr]
  | case e l r ihl ihr =>
    simp only [relabelExit, FiniteExit.encode, Code.toSSA, LambdaSSA.Region.mapInstr, ihl, ihr,
      relabelOperand, Morphism.CaseSSA.erase_mapInstr]
  | join a b ih =>
    simp only [relabelExit, FiniteExit.encode, Code.toSSA, LambdaSSA.Region.mapInstr, ih,
      relabelCode_toSSA_proof]
  | let₂ a b ih =>
    simp only [relabelExit, FiniteExit.encode, Code.toSSA, LambdaSSA.Region.mapInstr, ih,
      relabelOperand, Morphism.CaseSSA.erase_mapInstr]

theorem relabelExit_encode_toLetCase_proof (g : P ⟶ Q) {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n}
    (c : FiniteExit P.Instr L β) :
    (relabelExit g c).encode.toLetCase.1 = c.encode.toLetCase.1.mapInstr g.instr := by
  induction c with
  | br hi a => simp only [relabelExit, FiniteExit.encode, Code.toLetCase, tag_relabel]
  | case e l r ihl ihr =>
    simp only [relabelExit, FiniteExit.encode, Code.toLetCase, ihl, ihr, relabelOperand]
    rfl
  | join a b ih =>
    simp only [relabelExit, FiniteExit.encode, Code.toLetCase, ih, relabelCode_toLetCase_proof]
    rfl
  | let₂ a b ih =>
    simp only [relabelExit, FiniteExit.encode, Code.toLetCase, ih, relabelOperand]
    rfl

theorem caseCast_heq {Φ : Type} [HasTy Φ τ] {n : Nat} {β : BoundCtx τ n}
    {a : LetCase.LocallyNameless.Tm Empty Φ n} {A B : τ} (e : A = B) (d : Derivation Φ Γ₀ β a A) :
    HEq (caseCast e d) d := by
  subst e; rfl

theorem caseRelabel_caseCast_heq (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n}
    {a : LetCase.LocallyNameless.Tm Empty P.Instr n} {A B : τ} (e : A = B) (d : Derivation P.Instr Γ₀ β a A) :
    HEq (caseRelabel g (caseCast e d)) (caseRelabel g d) := by
  subst e; rfl

theorem caseRelabel_id {n : Nat} {β : BoundCtx τ n} {a : LetCase.LocallyNameless.Tm Empty P.Instr n} {A : τ}
    (d : Derivation P.Instr Γ₀ β a A) : HEq (caseRelabel (𝟙 P) d) d := by
  induction d with
  | fv h => exact nomatch ‹Empty›
  | bv => exact heq_of_eq (by simp [caseRelabel])
  | op ha ih =>
    simp only [caseRelabel]
    refine (caseCast_heq _ _).trans ?_
    congr 1
    exact LetCase.LocallyNameless.Tm.mapInstr_id _
  | unit => rfl
  | inl _ ih => simp only [caseRelabel]; congr 1; exact LetCase.LocallyNameless.Tm.mapInstr_id _
  | inr _ ih => simp only [caseRelabel]; congr 1; exact LetCase.LocallyNameless.Tm.mapInstr_id _
  | abort _ ih => simp only [caseRelabel]; congr 1; exact LetCase.LocallyNameless.Tm.mapInstr_id _
  | let₁ _ _ iha ihb =>
    simp only [caseRelabel]
    congr 1 <;> exact LetCase.LocallyNameless.Tm.mapInstr_id _
  | pair _ _ iha ihb =>
    simp only [caseRelabel]
    congr 1 <;> exact LetCase.LocallyNameless.Tm.mapInstr_id _
  | let₂ _ _ iha ihc =>
    simp only [caseRelabel]
    congr 1 <;> exact LetCase.LocallyNameless.Tm.mapInstr_id _
  | case _ _ _ ihe ihl ihr =>
    simp only [caseRelabel]
    congr 1 <;> exact LetCase.LocallyNameless.Tm.mapInstr_id _

theorem caseRelabel_comp (f : P ⟶ Q) (g : Q ⟶ S) {n : Nat} {β : BoundCtx τ n}
    {a : LetCase.LocallyNameless.Tm Empty P.Instr n} {A : τ}
    (d : Derivation P.Instr Γ₀ β a A) : HEq (caseRelabel (f ≫ g) d) (caseRelabel g (caseRelabel f d)) := by
  induction d with
  | fv h => exact nomatch ‹Empty›
  | bv => rfl
  | op ha ih =>
    simp only [caseRelabel]
    refine (caseCast_heq _ _).trans ((?_ : HEq _ (caseRelabel g _)).trans
      (caseRelabel_caseCast_heq g _ _).symm)
    simp only [caseRelabel]
    refine HEq.trans ?_ (caseCast_heq _ _).symm
    congr 1
    · exact (LetCase.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm
    · exact (caseCast_heq _ _).trans (ih.trans ((caseRelabel_caseCast_heq g _ _).symm.trans
        (caseCast_heq _ _).symm))
  | unit => rfl
  | inl _ ih =>
    simp only [caseRelabel]; congr 1; exact (LetCase.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm
  | inr _ ih =>
    simp only [caseRelabel]; congr 1; exact (LetCase.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm
  | abort _ ih =>
    simp only [caseRelabel]; congr 1; exact (LetCase.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm
  | let₁ _ _ iha ihb =>
    simp only [caseRelabel]
    congr 1 <;> exact (LetCase.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm
  | pair _ _ iha ihb =>
    simp only [caseRelabel]
    congr 1 <;> exact (LetCase.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm
  | let₂ _ _ iha ihc =>
    simp only [caseRelabel]
    congr 1 <;> exact (LetCase.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm
  | case _ _ _ ihe ihl ihr =>
    simp only [caseRelabel]
    congr 1 <;> exact (LetCase.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm

theorem relabelOperand_id {n : Nat} {β : BoundCtx τ n} {A : τ} (a : Operand P.Instr β A) :
    relabelOperand (𝟙 P) a = a :=
  Sigma.ext (LetCase.LocallyNameless.Tm.mapInstr_id _) (caseRelabel_id a.2)

theorem relabelOperand_comp (f : P ⟶ Q) (g : Q ⟶ S) {n : Nat} {β : BoundCtx τ n} {A : τ}
    (a : Operand P.Instr β A) : relabelOperand (f ≫ g) a = relabelOperand g (relabelOperand f a) :=
  Sigma.ext (LetCase.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm (caseRelabel_comp f g a.2)

theorem relabelCode_id {n : Nat} {β : BoundCtx τ n} {A : τ} (c : Code P.Instr β A) :
    relabelCode (𝟙 P) c = c := by
  induction c <;> simp_all [relabelCode, relabelOperand_id]

theorem relabelCode_comp (f : P ⟶ Q) (g : Q ⟶ S) {n : Nat} {β : BoundCtx τ n} {A : τ}
    (c : Code P.Instr β A) : relabelCode (f ≫ g) c = relabelCode g (relabelCode f c) := by
  induction c <;> simp_all [relabelCode, relabelOperand_comp]

theorem relabelExit_id {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n} (c : FiniteExit P.Instr L β) :
    relabelExit (𝟙 P) c = c := by
  induction c <;> simp_all [relabelExit, relabelOperand_id, relabelCode_id]

theorem relabelExit_comp (f : P ⟶ Q) (g : Q ⟶ S) {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n}
    (c : FiniteExit P.Instr L β) : relabelExit (f ≫ g) c = relabelExit g (relabelExit f c) := by
  induction c <;> simp_all [relabelExit, relabelOperand_comp, relabelCode_comp]

/-- Functors out of a discrete model category are determined by their objects. -/
theorem functor_ext_of_discrete {M D : Type*} [Category* M] [IsDiscrete M]
    [Category* D] {F G : M ⥤ D} (h : ∀ K, F.obj K = G.obj K) : F = G := by
  refine Functor.ext_of_iso (NatIso.ofComponents (fun K => eqToIso (h K)) ?_) h (fun _ => rfl)
  intro K L f
  obtain rfl := obj_ext_of_isDiscrete f
  have hf : f = 𝟙 K := Subsingleton.elim _ _
  subst f
  simp

/-! ## Sentence translations -/

theorem nativeSentence_map_proof (g : P ⟶ Q) (e : ExitInequality P) :
    nativeSentence (mapExit g e) = mapRegionEquation g (nativeSentence e) :=
  Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (relabelExit_toSSA_proof g _))
    (Subtype.ext (relabelExit_toSSA_proof g _))))

theorem packedSentence_map_proof (g : P ⟶ Q) (e : ExitInequality P) :
    packedSentence (mapExit g e) = mapRegionEquation g (packedSentence e) :=
  Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (relabelExit_encode_toSSA_proof g _ _))
    (Subtype.ext (relabelExit_encode_toSSA_proof g _ _))))

theorem mapExit_id_proof (e : ExitInequality P) : mapExit (𝟙 P) e = e :=
  Sigma.ext rfl (heq_of_eq (Prod.ext (relabelExit_id _) (relabelExit_id _)))

theorem mapExit_comp_proof (f : P ⟶ Q) (g : Q ⟶ S) (e : ExitInequality P) :
    mapExit (f ≫ g) e = mapExit g (mapExit f e) :=
  Sigma.ext rfl (heq_of_eq (Prod.ext (relabelExit_comp f g _) (relabelExit_comp f g _)))

/-! ## The exact satisfaction law of packing -/

section Models

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

instance orderedRegionDiscrete (P : InstrSig τ ε) : IsDiscrete (orderedRegionRoom J P).Mod where
  subsingleton _ _ :=
    (ShrinkHoms.inverse.{0} (Discrete (OrderedRegionModel J P))).map_injective.subsingleton
  eq_of_hom f :=
    congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
      (Discrete.eq_of_hom ((ShrinkHoms.inverse.{0} (Discrete (OrderedRegionModel J P))).map f))

/-- **Packing is exact in every ordered region model**: the packed sentence
holds exactly when the original multi-exit sentence does, in the model's own
order. In the model, the packed arrow is the native arrow followed by the
label packing isomorphism. -/
theorem packLe_iff_proof (K : OrderedRegionModel J P) (e : ExitInequality P) :
    RegionLe J K (packedSentence e) ↔ RegionLe J K (nativeSentence e) := by
  let _ := K.model.instructions
  have := K.model.coherent
  let _ := K.order.ord
  have laws := K.order.laws
  change denoteRegion J K.model.types
      (e.2.1.encode.toSSA_hasType (L := [packedExitType (List.ofFn e.1.exits)]) (exit := 0) rfl) ≤
      denoteRegion J K.model.types
        (e.2.2.encode.toSSA_hasType (L := [packedExitType (List.ofFn e.1.exits)]) (exit := 0) rfl) ↔
    denoteRegion J K.model.types e.2.1.toSSA_hasType ≤ denoteRegion J K.model.types e.2.2.toSSA_hasType
  rw [FiniteExit.denote_encode J K.model.types e.2.1, FiniteExit.denote_encode J K.model.types e.2.2]
  constructor
  · intro h
    have h' := laws.comp_mono h (le_refl (J.map (unpackLabelExit K.model.types (List.ofFn e.1.exits))))
    simpa only [Category.assoc, ← J.map_comp, packLabelExit_unpackLabelExit, J.map_id,
      Category.comp_id] using h'
  · intro h
    exact laws.comp_mono h le_rfl

end Models

/-! ## The test signature -/

section TSig

open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open LambdaSSA.Acyclic.Native (ExitLe)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α}
  {src trg : K → Ty α} {a₀ : α}

theorem labelHom_id_proof {P : K → Type} :
    labelHom (G := G) (gsrc := gsrc) (gtrg := gtrg) (src := src) (trg := trg) (a₀ := a₀)
      (P := P) (fun _ => id) = 𝟙 _ :=
  InstrSig.Hom.ext (funext fun f => by cases f with | gen => rfl | prim k p => cases k <;> rfl)

theorem labelHom_comp_proof {P P' P'' : K → Type} (μ : ∀ k, P k → P' k) (ν : ∀ k, P' k → P'' k) :
    labelHom (G := G) (gsrc := gsrc) (gtrg := gtrg) (src := src) (trg := trg) (a₀ := a₀)
      (fun k => ν k ∘ μ k) = labelHom μ ≫ labelHom ν :=
  InstrSig.Hom.ext (funext fun f => by cases f with | gen => rfl | prim k p => cases k <;> rfl)

variable {Pl Pl' : K → Type} [∀ k, Preorder (Pl k)] [∀ k, Preorder (Pl' k)]

local notation "Γt" => (Ctx.nil : Ctx Empty (Ty α))
local notation "Rf" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := Pl) (src := src) (trg := trg) (a₀ := a₀))
local notation "Rf'" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := Pl') (src := src) (trg := trg) (a₀ := a₀))

/-- An order-preserving label reindexing maps the primitive axioms and the
empty (un)sequencing primitives into those of the target signature, so it
transports compiled refinement. -/
theorem refine_relabel_proof (μ : ∀ k, Pl k → Pl' k) (hμ : ∀ k, Monotone (μ k))
    {n : Nat} {β : BoundCtx (Ty α) n} {a b : LetCase.LocallyNameless.Tm Empty (TSig G gsrc gtrg K Pl src trg a₀) n}
    {A : Ty α} (h : Refinement TEff.pure Γt Rf β a b A) :
    Refinement TEff.pure Γt Rf' β (a.mapInstr (labelHom μ).instr) (b.mapInstr (labelHom μ).instr) A := by
  have : (labelHom (G := G) (gsrc := gsrc) (gtrg := gtrg) (src := src) (trg := trg) (a₀ := a₀)
      μ).toSignatureMap.PreservesProducts := ⟨rfl, fun _ _ => rfl⟩
  have : (labelHom (G := G) (gsrc := gsrc) (gtrg := gtrg) (src := src) (trg := trg) (a₀ := a₀)
      μ).toSignatureMap.PreservesSums := ⟨rfl, fun _ _ => rfl⟩
  have hm := Refinement.mapInstr (labelHom (G := G) (gsrc := gsrc) (gtrg := gtrg) (src := src)
    (trg := trg) (a₀ := a₀) μ).toSignatureMap (Q := Rf') (fun {n β a b A} hr => by
      rcases hr with ⟨k, p, q, t, hpq, rfl, rfl⟩ | hs
      · exact Or.inl ⟨k, μ k p, μ k q, t.mapInstr _, hμ k hpq, rfl, rfl⟩
      · cases hs with
        | sequence ha => exact Or.inr (.sequence (ha.mapInstr (labelHom μ).toSignatureMap))
        | unsequence ha => exact Or.inr (.unsequence (ha.mapInstr (labelHom μ).toSignatureMap))) h
  simpa only [InstrSig.Hom.toSignatureMap, Silmaril.Isotope.Ctx.mapTypes_id, BoundCtx.mapTypes_id,
    id_eq] using hm

/-- **Native ordered replay is transported along order-preserving label
reindexings** of written multi-exit code. -/
theorem exitLe_relabel_proof (μ : ∀ k, Pl k → Pl' k) (hμ : ∀ k, Monotone (μ k))
    {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}
    {p q : FiniteExit (TSig G gsrc gtrg K Pl src trg a₀) (List.ofFn E) β}
    (h : ExitLe β (List.ofFn E) p.toSSA q.toSSA) :
    ExitLe β (List.ofFn E) (relabelExit (labelHom μ) p).toSSA (relabelExit (labelHom μ) q).toSSA := by
  rw [LambdaSSA.Acyclic.FiniteExit.exitLe_iff_refine] at h ⊢
  change Refinement TEff.pure Γt Rf' β (relabelExit (labelHom μ) p).encode.toLetCase.1
    (relabelExit (labelHom μ) q).encode.toLetCase.1 _
  rw [relabelExit_encode_toLetCase_proof, relabelExit_encode_toLetCase_proof]
  exact refine_relabel_proof μ hμ h

section Models

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

/-- Native ordered replay is satisfied in every admissible ordered model. -/
theorem regionLe_of_exitLe_proof (M : OrderedRegionModel J (tsig G gsrc gtrg K Pl src trg a₀))
    (hM : Admissible M) (e : ExitInequality (tsig G gsrc gtrg K Pl src trg a₀))
    (h : ExitLe e.1.ctx (List.ofFn e.1.exits) e.2.1.toSSA e.2.2.toSSA) :
    RegionLe J M (nativeSentence e) := by
  let _ := M.model.instructions
  exact h.sound e.2.1.toSSA_hasType e.2.2.toSSA_hasType J M.model.types M.order.ord M.order.laws
    hM.coherent hM.shared hM.pure hM.sound

end Models

end TSig

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
