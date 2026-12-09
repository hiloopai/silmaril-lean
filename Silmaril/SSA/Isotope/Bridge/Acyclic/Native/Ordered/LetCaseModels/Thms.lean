module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LetCaseModels.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LetCaseModels

/-! # The model-level LetCase bridge

**Obstruction** (`no_packed_corridor`). At a `J` with shared tensor
comparisons, no corridor from written finite-exit inequalities into the
unrestricted LetCase refinement room (`Refinement.room`) has the packed
sentence map. Its model map would have to send the discrete syntax algebra to
an ordered region model satisfying exactly the syntactically trivial packed
inequalities, but `joinSentence` holds in every ordered region model and
packs to two distinct terms.

**The arrow-algebra functor** (models to algebras). For a posetal ordered
region model `M`:
- `M.arrowAlgebra`: the existing categorical LetCase algebra of typed arrows,
  ordered by the model's hom order. Each operation is monotone
  (`caseOperation_mono`, from `Ordered.Laws`);
- **`exit_holds_iff`**: a written finite-exit inequality holds natively in `M`
  exactly when its packed LetCase sentence holds in `M.arrowAlgebra`;
  `reified_holds_iff`: a LetCase inequality holds in `M.arrowAlgebra` exactly
  when its reified single-exit region inequality holds in `M`;
- **`arrowAlgebra_reduct`**: naturality under every signature map, in
  particular request-label reindexings: the arrow algebra of the reduct is the
  LetCase reduct of the arrow algebra (an equality of ordered algebras).

**Realized models.** `realizedRoom J P` has the LetCase refinement sentences
(conjunctions of typed inequations) with satisfaction in the arrow algebras of
posetal models:
- `realizedInst J`: the institution, over `InstrSig τ ε`;
- **`forgetComorphism`**: the forgetful comparison. It is a comorphism from
  the existing LetCase refinement institution over instruction signatures
  (`letCaseRefinementInstitution`) whose sentence map is the identity and
  whose model map sends a posetal model to its arrow algebra; satisfaction is
  literally that of the LetCase institution;
- **`exitRealizedCorridor`**: written finite-exit inequalities to the realized
  room, with the singleton packed LetCase sentence and the model map
  forgetting posetality, with exact satisfaction (`exit_holds_iff`).
  Its sentence-level naturality holds at satisfaction
  (`packedPair_relabel_holds`).

Carried: all posetal ordered region models (antisymmetric hom orders), all
LetCase inequalities and conjunctions, all written finite-exit inequalities.
The syntactic square `packedPair (mapExit g e) = Pair.map (casePres.map g)
(packedPair e)` and the bundled exit-to-realized comorphism are in
`PackedNaturality` (`packedPair_map`, `exitRealizedComorphism`). Non-posetal models reach ordered algebras through the posetal reflection
of their arrow algebras (`Reflection`: `exit_holds_reflected`,
`exitReflectedComorphism`).
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Logic.Institution (Inst Room)
open Silmaril.Logic.Metatheory.TheoryModel
open LambdaSSA.Acyclic (Code FiniteExit)

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

/-! ## The arrow algebra -/

/-- **Every LetCase operation on typed arrows is monotone** in an ordered
model's hom order. -/
theorem caseOperation_monotone (K : OrderedRegionModel J P) {i : Theory.TypingIndex τ}
    (o : LetCase.LocallyNameless.Models.Operation (Φ := P.Instr) Γ₀ i)
    (a b : (j : Fin o.arity) → caseArrow K.model (o.argSort j))
    (h : ∀ j, (K.order.ord _ _).le (a j) (b j)) :
    (K.order.ord _ _).le (caseOperation K.model o a) (caseOperation K.model o b) :=
  caseOperation_mono K o a b h

/-- **The LetCase ordered algebra of typed arrows** of a posetal model. -/
@[expose] noncomputable def PosetalModel.arrowAlgebra (M : PosetalModel J P) :
    OrderedAlgebra (Refinement.casePSig P.Instr Γ₀).sig where
  toAlgebra := M.model.model.caseAlgebra
  order _ := M.homOrder _ _
  monotone_op o a b h := caseOperation_monotone M.model o a b h

/-- **Naturality of the arrow algebra under signature maps.** -/
theorem PosetalModel.arrowAlgebra_reduct (g : P ⟶ Q) (M : PosetalModel J Q) :
    (M.reduct g).arrowAlgebra = (OrderedAlgebra.reduct (casePres.map g)).obj M.arrowAlgebra :=
  Refinement.orderedAlgebra_ext (CoherentRegionModel.caseAlgebra_reduct g M.model.model) (fun _ => HEq.rfl)

/-! ## Realized models -/

/-- LetCase refinement sentences, satisfied in the arrow algebras of posetal
ordered region models. -/
@[expose] noncomputable def realizedRoom (J : V ⥤ C) [StrongElgotFreydCategory J] (P : InstrSig τ ε) :
    Room.{0, 0, 1} where
  Sen := Refinement.Sentence (Refinement.casePSig P.Instr Γ₀)
  Mod := Cat.of (ShrinkHoms (Discrete (PosetalModel J P)))
  Sat M s := Refinement.Sentence.Holds (ShrinkHoms.fromShrinkHoms M).as.arrowAlgebra s

instance realizedDiscrete (P : InstrSig τ ε) : IsDiscrete (realizedRoom J P).Mod where
  subsingleton _ _ :=
    (ShrinkHoms.inverse.{0} (Discrete (PosetalModel J P))).map_injective.subsingleton
  eq_of_hom f :=
    congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
      (Discrete.eq_of_hom ((ShrinkHoms.inverse.{0} (Discrete (PosetalModel J P))).map f))

/-- Posetal models to their arrow algebras. -/
@[expose] noncomputable def arrowFunctor (P : InstrSig τ ε) :
    (realizedRoom J P).Mod ⥤ (Refinement.room (casePres.obj P)).Mod :=
  ShrinkHoms.inverse.{0} (Discrete (PosetalModel J P)) ⋙
    Discrete.functor (fun M => M.arrowAlgebra)

/-- The reduct of posetal models along a signature map. -/
@[expose] noncomputable def posetalReductFunctor (g : P ⟶ Q) :
    (realizedRoom J Q).Mod ⥤ (realizedRoom J P).Mod :=
  ShrinkHoms.inverse.{0} (Discrete (PosetalModel J Q)) ⋙
    Discrete.functor (fun M => Discrete.mk (M.reduct g)) ⋙
    ShrinkHoms.functor.{0} (Discrete (PosetalModel J P))

/-- Relabelling realized sentences: the LetCase sentence map and the posetal reduct. -/
@[expose] noncomputable def realizedCorridor (g : P ⟶ Q) : realizedRoom J P ⟶ realizedRoom J Q where
  sen := Refinement.Sentence.map (casePres.map g)
  mod := posetalReductFunctor g
  sat M s := (Refinement.Sentence.holds_map (casePres.map g) _ s).trans (by
    show Refinement.Sentence.Holds ((OrderedAlgebra.reduct (casePres.map g)).obj
        (ShrinkHoms.fromShrinkHoms M).as.arrowAlgebra) s ↔
      Refinement.Sentence.Holds ((ShrinkHoms.fromShrinkHoms M).as.reduct g).arrowAlgebra s
    rw [PosetalModel.arrowAlgebra_reduct]
    exact Iff.rfl)

theorem PosetalModel.reduct_id (M : PosetalModel J P) : M.reduct (𝟙 P) = M := by
  cases M with
  | mk model antisymm =>
    simp only [PosetalModel.reduct, OrderedRegionModel.reduct_id]

theorem PosetalModel.reduct_comp (f : P ⟶ Q) (g : Q ⟶ S) (M : PosetalModel J S) :
    M.reduct (f ≫ g) = (M.reduct g).reduct f := by
  cases M with
  | mk model antisymm =>
    simp only [PosetalModel.reduct, OrderedRegionModel.reduct_comp]

theorem realizedCorridor_id (P : InstrSig τ ε) : realizedCorridor (J := J) (𝟙 P) = 𝟙 (realizedRoom J P) :=
  Room.hom_ext (funext fun s => by
      show Refinement.Sentence.map (casePres.map (𝟙 P)) s = s
      rw [casePres.map_id]
      exact Refinement.Sentence.map_id s)
    (discrete_functor_ext fun K =>
      congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk) (PosetalModel.reduct_id K.fromShrinkHoms.as))

theorem realizedCorridor_comp (f : P ⟶ Q) (g : Q ⟶ S) :
    realizedCorridor (J := J) (f ≫ g) = realizedCorridor f ≫ realizedCorridor g :=
  Room.hom_ext (funext fun s => by
      show Refinement.Sentence.map (casePres.map (f ≫ g)) s = _
      rw [casePres.map_comp]
      exact Refinement.Sentence.map_comp _ _ s)
    (discrete_functor_ext fun K =>
      congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk) (PosetalModel.reduct_comp f g K.fromShrinkHoms.as))

/-- **The institution of realized LetCase models.** -/
@[expose] noncomputable def realizedInst (J : V ⥤ C) [StrongElgotFreydCategory J] :
    InstrSig τ ε ⥤ Room.{0, 0, 1} where
  obj := realizedRoom J
  map g := realizedCorridor g
  map_id := realizedCorridor_id
  map_comp := realizedCorridor_comp

@[expose] noncomputable def realizedInstitution (J : V ⥤ C) [StrongElgotFreydCategory J] (τ ε : Type)
    [TypeFormers τ] : Inst.{1, 0, 0, 0, 1} :=
  ⟨InstrSig τ ε, realizedInst J⟩

/-- The existing LetCase refinement institution, over instruction signatures. -/
@[expose] noncomputable def letCaseRefinementInstitution (τ ε : Type) [TypeFormers τ] :
    Inst.{1, 0, 0, 0, 1} :=
  ⟨InstrSig τ ε, casePres ⋙ Refinement.institution⟩

/-- The forgetful comparison: identity on sentences, arrow algebras on models. -/
@[expose] noncomputable def forgetCorridor (P : InstrSig τ ε) :
    Refinement.room (casePres.obj P) ⟶ realizedRoom J P where
  sen := id
  mod := arrowFunctor P
  sat _ _ := Iff.rfl

theorem forgetCorridor_natural (g : P ⟶ Q) :
    Refinement.corridor (casePres.map g) ≫ forgetCorridor (J := J) Q =
      forgetCorridor P ≫ realizedCorridor g :=
  Room.hom_ext rfl (discrete_functor_ext fun K =>
    (PosetalModel.arrowAlgebra_reduct g K.fromShrinkHoms.as).symm)

/-- **The forgetful comparison is a comorphism** from the existing LetCase
refinement institution to the realized institution (identity on signatures). -/
@[expose] noncomputable def forgetComorphism (τ ε : Type) [TypeFormers τ] :
    Inst.CoHom (letCaseRefinementInstitution τ ε) (realizedInstitution J τ ε) where
  Φ := 𝟭 _
  ρ := { app := forgetCorridor, naturality := fun _ _ g => forgetCorridor_natural g }

variable [FreydCategory.CentralUnit J]

/-- **Exact satisfaction in every ordered model, before reflection**: a written
finite-exit sentence holds natively exactly when its packed LetCase sentence
is ordered in the categorical arrow algebra, for the model's preorder. -/
theorem OrderedRegionModel.exit_le_eval_iff (K : OrderedRegionModel J P) (e : ExitInequality P) :
    RegionLe J K (nativeSentence e) ↔
      (K.order.ord _ _).le (Refinement.PSig.eval _ K.model.caseAlgebra (packedPair e).2.1)
        (Refinement.PSig.eval _ K.model.caseAlgebra (packedPair e).2.2) :=
  exit_le_iff K e

/-- The same for reified LetCase sentences. -/
theorem OrderedRegionModel.reified_le_eval_iff (K : OrderedRegionModel J P)
    (φ : Refinement.Pair (Refinement.casePSig P.Instr Γ₀)) :
    RegionLe J K (reifiedSentence φ) ↔
      (K.order.ord _ _).le (Refinement.PSig.eval _ K.model.caseAlgebra φ.2.1)
        (Refinement.PSig.eval _ K.model.caseAlgebra φ.2.2) :=
  reified_le_iff K φ

/-- **Exact model-wise satisfaction for written finite-exit sentences.** -/
theorem PosetalModel.exit_holds_iff (M : PosetalModel J P) (e : ExitInequality P) :
    RegionLe J M.model (nativeSentence e) ↔ Refinement.Pair.Holds M.arrowAlgebra (packedPair e) :=
  exit_le_iff M.model e

/-- **Exact model-wise satisfaction for reified LetCase sentences.** -/
theorem PosetalModel.reified_holds_iff (M : PosetalModel J P)
    (φ : Refinement.Pair (Refinement.casePSig P.Instr Γ₀)) :
    RegionLe J M.model (reifiedSentence φ) ↔ Refinement.Pair.Holds M.arrowAlgebra φ :=
  reified_le_iff M.model φ

/-- Sentence-level naturality along a signature map, at satisfaction: the
packed sentence of the relabelled written sentence holds exactly when the
packed sentence holds in the reduct. -/
theorem packedPair_relabel_holds (g : P ⟶ Q) (M : PosetalModel J Q) (e : ExitInequality P) :
    Refinement.Pair.Holds M.arrowAlgebra (packedPair (mapExit g e)) ↔
      Refinement.Pair.Holds (M.reduct g).arrowAlgebra (packedPair e) :=
  (M.exit_holds_iff (mapExit g e)).symm.trans
    (((exitCorridor (J := J) g).sat (ShrinkHoms.toShrinkHoms ⟨M.model⟩) e).trans
      ((M.reduct g).exit_holds_iff e))

/-- Forget posetality. -/
@[expose] noncomputable def forgetPosetal (P : InstrSig τ ε) :
    (realizedRoom J P).Mod ⥤ (orderedExitRoom J P).Mod :=
  ShrinkHoms.inverse.{0} (Discrete (PosetalModel J P)) ⋙
    Discrete.functor (fun M => Discrete.mk M.model) ⋙
    ShrinkHoms.functor.{0} (Discrete (OrderedRegionModel J P))

/-- **Written finite-exit inequalities to realized LetCase models**: the
singleton packed LetCase sentence, posetal models forgotten to ordered models,
exact satisfaction. -/
@[expose] noncomputable def exitRealizedCorridor (P : InstrSig τ ε) :
    orderedExitRoom J P ⟶ realizedRoom J P where
  sen e := [packedPair e]
  mod := forgetPosetal P
  sat M e := List.forall_mem_singleton.trans ((ShrinkHoms.fromShrinkHoms M).as.exit_holds_iff e).symm

section TSig

open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open LambdaSSA.Acyclic.Native (ExitLe)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α}
  {src trg : K → Ty α} {a₀ : α} {Pl : K → Type} [∀ k, Preorder (Pl k)]

/-- **Native ordered replay holds in the arrow algebra of every admissible
posetal model**, as its packed LetCase sentence. -/
theorem exitLe_holds_arrow (M : PosetalModel J (tsig G gsrc gtrg K Pl src trg a₀)) (hM : Admissible M.model)
    (e : ExitInequality (tsig G gsrc gtrg K Pl src trg a₀))
    (h : ExitLe e.1.ctx (List.ofFn e.1.exits) e.2.1.toSSA e.2.2.toSSA) :
    Refinement.Pair.Holds M.arrowAlgebra (packedPair e) :=
  (M.exit_holds_iff e).mp (regionLe_of_exitLe M.model hM e h)

end TSig

/-- **No corridor into the unrestricted LetCase refinement room has the packed
sentence map.** -/
theorem no_packed_corridor_into_letCase
    (shared : ∀ E X : V, ∃ h : J.obj E ⊗ J.obj X = J.obj (E ⊗ X),
      Functor.StrongPremonoidal.tensorIso (J := J) E X = eqToIso h)
    (A : τ) (c : orderedExitRoom J P ⟶ Refinement.room (casePres.obj P))
    (hc : ∀ e, c.sen e = [packedPair e]) : False :=
  no_packed_corridor shared A c hc

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
