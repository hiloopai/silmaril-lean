module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LetCaseModels.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Institution.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Syntactic.Join.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Soundness.Thms

/-! # Proofs: LetCase ordered algebras of typed arrows -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Logic.Metatheory.TheoryModel
open LambdaSSA.Acyclic (Code FiniteExit Operand contextMap contextMap_isIso)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (denoteRegion labelInject singletonLabelPayload)
open LetCase.LocallyNameless (Derivation)

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Functors out of a discrete category are determined by their objects. -/
theorem discrete_functor_ext {M D : Type*} [Category* M] [IsDiscrete M]
    [Category* D] {F G : M ⥤ D} (h : ∀ K, F.obj K = G.obj K) : F = G := by
  refine Functor.ext_of_iso (NatIso.ofComponents (fun K => eqToIso (h K)) ?_) h (fun _ => rfl)
  intro K L f
  obtain rfl := obj_ext_of_isDiscrete f
  have hf : f = 𝟙 K := Subsingleton.elim _ _
  subst f
  simp

/-- Evaluation in the presented LetCase syntax is the structural fold. -/
theorem eval_casePSig (A : Algebra (Refinement.casePSig P.Instr Γ₀).sig) {i : Theory.TypingIndex τ}
    (a : (Refinement.casePSig P.Instr Γ₀).syn.Carrier i) :
    Refinement.PSig.eval (Refinement.casePSig P.Instr Γ₀) A a = LetCase.LocallyNameless.Models.denote A a.2 := by
  change ((LetCase.LocallyNameless.Models.syntaxIsInitial P.Instr Γ₀).to A).map a = _
  rw [LetCase.LocallyNameless.Models.syntaxIsInitial_to]
  rfl

/-- Evaluation of syntax in the syntax algebra is the identity. -/
theorem eval_syn {Pr : Refinement.PSig.{0, 0, 0}} {i : Pr.Index} (a : Pr.syn.Carrier i) :
    Refinement.PSig.eval Pr Pr.syn a = a := by
  have h : Pr.isInitial.to Pr.syn = 𝟙 Pr.syn := Pr.isInitial.hom_ext _ _
  change (Pr.isInitial.to Pr.syn).map a = a
  rw [h]
  rfl

section Models

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

/-- **Every LetCase operation of the arrow algebra is monotone** in the model's
hom order (`Ordered.Laws`: composition, binding, pairing, copairing). -/
theorem caseOperation_mono (K : OrderedRegionModel J P) {i : Theory.TypingIndex τ}
    (o : LetCase.LocallyNameless.Models.Operation (Φ := P.Instr) Γ₀ i)
    (a b : (j : Fin o.arity) → caseArrow K.model (o.argSort j))
    (h : ∀ j, (K.order.ord _ _).le (a j) (b j)) :
    (K.order.ord _ _).le (caseOperation K.model o a) (caseOperation K.model o b) := by
  let _ := K.order.ord
  have L := K.order.laws
  cases o with
  | fv h' => exact le_rfl
  | bv i => exact le_rfl
  | op f => exact L.comp_mono (h 0) le_rfl
  | let₁ A _ =>
    exact LetIter.Semantics.Categorical.Ordered.bind_mono J L (h 0) (L.comp_mono le_rfl (h 1))
  | unit => exact le_rfl
  | pair A B => exact L.comp_mono (LetIter.Semantics.Categorical.Ordered.pair_mono J L (h 0) (h 1)) le_rfl
  | let₂ A B _ =>
    exact LetIter.Semantics.Categorical.Ordered.bind_mono J L (h 0)
      (L.comp_mono le_rfl (L.comp_mono le_rfl (h 1)))
  | inl A B => exact L.comp_mono (h 0) le_rfl
  | inr A B => exact L.comp_mono (h 0) le_rfl
  | case A B _ =>
    exact LetIter.Semantics.Categorical.Ordered.caseWithContext_mono J L (L.comp_mono (h 0) le_rfl)
      (L.comp_mono le_rfl (h 1)) (L.comp_mono le_rfl (h 2))
  | abort A => exact L.comp_mono (h 0) le_rfl

variable [FreydCategory.CentralUnit J]

/-- **The order of single-exit code arrows is the order of their LetCase
denotations**: the region arrow is the LetCase arrow between the context
isomorphism and the split singleton label injection. -/
theorem region_le_iff_denote (K : OrderedRegionModel J P) {n : Nat} {β : BoundCtx τ n} {A : τ}
    (c d : Code P.Instr β A) :
    (letI := K.model.instructions
     (K.order.ord _ _).le (denoteRegion J K.model.types (c.toSSA_hasType (L := [A]) (exit := 0) rfl))
      (denoteRegion J K.model.types (d.toSSA_hasType (L := [A]) (exit := 0) rfl))) ↔
    (letI := K.model.instructions
     (K.order.ord _ _).le (LetCase.Semantics.Categorical.denote J K.model.types c.toLetCase.2)
      (LetCase.Semantics.Categorical.denote J K.model.types d.toLetCase.2)) := by
  let _ := K.model.instructions
  let _ := K.order.ord
  have := K.model.coherent
  have L := K.order.laws
  rw [Code.denote_toSSA J K.model.types c rfl, Code.denote_toSSA J K.model.types d rfl]
  have : IsIso (contextMap K.model.types β) := contextMap_isIso K.model.types β
  constructor
  · intro h
    have h' := L.comp_mono (L.comp_mono (le_refl (J.map (inv (contextMap K.model.types β)))) h)
      (le_refl (J.map (singletonLabelPayload K.model.types A)))
    simpa only [Category.assoc, ← J.map_comp_assoc, ← J.map_comp, IsIso.inv_hom_id_assoc,
      LambdaSSA.Semantics.Categorical.SingletonDispatcher.labelInject_payload, J.map_id,
      Category.comp_id, Category.id_comp, IsIso.inv_hom_id, J.map_id] using h'
  · intro h
    exact L.comp_mono le_rfl (L.comp_mono h le_rfl)

omit [FreydCategory.CentralUnit J] in
/-- A LetCase inequality evaluated in the categorical algebra is the order of
the LetCase denotations. -/
theorem pair_le_iff (K : OrderedRegionModel J P) (φ : Refinement.Pair (Refinement.casePSig P.Instr Γ₀)) :
    (K.order.ord _ _).le (Refinement.PSig.eval _ K.model.caseAlgebra φ.2.1)
        (Refinement.PSig.eval _ K.model.caseAlgebra φ.2.2) ↔
      (letI := K.model.instructions
       (K.order.ord _ _).le (LetCase.Semantics.Categorical.denote J K.model.types φ.2.1.2)
        (LetCase.Semantics.Categorical.denote J K.model.types φ.2.2.2)) := by
  let _ := K.model.instructions
  rw [eval_casePSig, eval_casePSig]
  change (K.order.ord _ _).le (LetCase.LocallyNameless.Models.denote
      (freydCaseAlgebra J K.model.types K.model.instructions) φ.2.1.2)
    (LetCase.LocallyNameless.Models.denote (freydCaseAlgebra J K.model.types K.model.instructions) φ.2.2.2) ↔ _
  rw [freydCaseAlgebra_denote, freydCaseAlgebra_denote]

/-- **Exact satisfaction for written finite-exit sentences**: the native
multi-exit sentence holds in the model exactly when its packed LetCase
sentence holds in the categorical algebra, for the model's order. -/
theorem exit_le_iff (K : OrderedRegionModel J P) (e : ExitInequality P) :
    RegionLe J K (nativeSentence e) ↔
      (K.order.ord _ _).le (Refinement.PSig.eval _ K.model.caseAlgebra (packedPair e).2.1)
        (Refinement.PSig.eval _ K.model.caseAlgebra (packedPair e).2.2) := by
  rw [← packLe_iff K e, pair_le_iff]
  exact region_le_iff_denote K e.2.1.encode e.2.2.encode

/-- **Exact satisfaction for reified LetCase sentences.** -/
theorem reified_le_iff (K : OrderedRegionModel J P) (φ : Refinement.Pair (Refinement.casePSig P.Instr Γ₀)) :
    RegionLe J K (reifiedSentence φ) ↔
      (K.order.ord _ _).le (Refinement.PSig.eval _ K.model.caseAlgebra φ.2.1)
        (Refinement.PSig.eval _ K.model.caseAlgebra φ.2.2) := by
  rw [pair_le_iff]
  have h := region_le_iff_denote K (Code.ofLetCase φ.2.1.2) (Code.ofLetCase φ.2.2.2)
  rw [Code.toLetCase_ofLetCase, Code.toLetCase_ofLetCase] at h
  exact h

end Models

/-! ## The obstruction -/

section Obstruction

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

/-- The one-exit index of type `A` over one input of type `A`. -/
abbrev joinIndex (A : τ) : NativeIndex τ := ⟨1, (BoundCtx.nil : BoundCtx τ 0).snoc A, 1, fun _ => A⟩

/-- `join x = a in br₀ x ⊑ br₀ a`. -/
def joinSentence (A : τ) : ExitInequality P :=
  ⟨joinIndex A,
    .join (.br ⟨_, .bv (ι := 0)⟩) (.br (i := 0) rfl ⟨_, .bv (ι := 0)⟩),
    .br (i := 0) rfl ⟨_, .bv (ι := 0)⟩⟩

/-- The join sentence holds in every ordered region model, at a `J` with
shared tensor comparisons: its two sides are natively Paper-equal. -/
theorem joinSentence_holds
    (shared : ∀ E X : V, ∃ h : J.obj E ⊗ J.obj X = J.obj (E ⊗ X),
      Functor.StrongPremonoidal.tensorIso (J := J) E X = eqToIso h)
    (A : τ) (K : OrderedRegionModel J P) : RegionLe J K (nativeSentence (joinSentence (P := P) A)) := by
  let _ := K.model.instructions
  have := K.model.coherent
  let _ := K.order.ord
  have hv : LambdaSSA.Region.ValueBranches [A] (.br 0 (.var 0) : LambdaSSA.Region P.Instr) [A] :=
    .br rfl (.var rfl)
  have hb : LambdaSSA.Region.ValueBranches [A, A] (.br 0 (.var 0) : LambdaSSA.Region P.Instr) [A] :=
    .br rfl (.var rfl)
  have link := LambdaSSA.Region.Paper.linkedJoin hv hb
  have shift : (fun j => [A].length + j) = Nat.succ := by
    funext j; simp only [List.length_singleton]; omega
  have eqv : LambdaSSA.Region.Paper.Eqv [A] (joinSentence (P := P) A).2.1.toSSA
      (joinSentence (P := P) A).2.2.toSSA [A] := by
    change LambdaSSA.Region.Paper.Eqv [A] (LambdaSSA.Region.linkExits (.br 0 (.var 0)) [A]
      (fun _ => .br 0 (.var 0))) (.br 0 (.var 0)) [A]
    unfold LambdaSSA.Region.linkExits
    rw [shift]
    exact link
  exact le_of_eq (LambdaSSA.Region.Paper.Eqv.sound J K.model.types shared eqv _ _)

/-- **No corridor into the unrestricted LetCase refinement room has the packed
sentence map**, at a `J` with shared tensor comparisons: the discrete syntax
algebra would have to validate the packed join sentence, whose two sides are
distinct typed terms. -/
theorem no_packed_corridor
    (shared : ∀ E X : V, ∃ h : J.obj E ⊗ J.obj X = J.obj (E ⊗ X),
      Functor.StrongPremonoidal.tensorIso (J := J) E X = eqToIso h)
    (A : τ) (c : orderedExitRoom J P ⟶ Refinement.room (Refinement.casePSig P.Instr Γ₀))
    (hc : ∀ e, c.sen e = [packedPair e]) : False := by
  let M := Refinement.discrete (Refinement.casePSig P.Instr Γ₀).syn
  have hsat := (c.sat M (joinSentence (P := P) A)).mpr
    (joinSentence_holds shared A (ShrinkHoms.fromShrinkHoms (c.mod.obj M)).as)
  have hsat' := Eq.mp (congrArg (fun s => (Refinement.room (Refinement.casePSig P.Instr Γ₀)).Sat M s)
    (hc (joinSentence A))) hsat
  have h := hsat' (packedPair (joinSentence A)) (List.mem_singleton_self _)
  change Refinement.PSig.eval _ (Refinement.casePSig P.Instr Γ₀).syn (packedPair (joinSentence A)).2.1 =
    Refinement.PSig.eval _ (Refinement.casePSig P.Instr Γ₀).syn (packedPair (joinSentence A)).2.2 at h
  rw [eval_syn, eval_syn] at h
  have h1 := congrArg Sigma.fst h
  cases h1

end Obstruction

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
