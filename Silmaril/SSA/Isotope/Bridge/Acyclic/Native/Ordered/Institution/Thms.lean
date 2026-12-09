module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
public import Silmaril.SSA.Isotope.Institution.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Institution

/-! # Written finite-exit refinement in the ordered refinement institutions

Over the existing signature category `InstrSig τ ε` and the existing ordered
region models (`OrderedRegionModel J P`: coherent region models with a chosen
hom order and `Ordered.Laws`), for a fixed strong Elgot Freyd functor `J`:

- `orderedExitInst J` / `orderedExitInstitution`: the institution of written
  finite-exit inequalities `p ⊑ q` (`orderedExitRoom`). Sentences translate by
  `mapExit` (instruction relabelling of the written code, at the same exit
  list); models reduce by the existing `regionReductFunctor`. Its satisfaction
  condition `exitCorridor` comes from `regionLe_map_iff` through
  `nativeSentence_map`;
- `exitNativeComorphism`: the comorphism, over the identity on signatures, to
  the existing native region refinement institution `orderedRegionInstitution`.
  A sentence goes to the native inequality of its actual multi-exit regions;
  models are unchanged;
- **`exitPackComorphism`**: the comorphism to the same institution whose
  sentence map packs both sides into single-exit code at the nested exit sum
  (`packedSentence`). Its satisfaction condition **`packLe_iff`** is exact in
  every ordered region model, for that model's own order (not validity over
  all models): the label packing isomorphism is postcomposed and inverted.
  Naturality is `packCorridor_natural` (`packedSentence_map`);
- `exitCompileComorphism`: its composite with the existing comorphism to the
  compiled LetIter refinement institution (`orderedEncodeComorphism`).

At the test signature `tsig` (`TEff.pure`):
- `labelHom μ`: request-label reindexings as signature maps (`labelHom_id`,
  `labelHom_comp`), fixing the generators and the test and preserving typing;
- `refine_relabel` / **`exitLe_relabel`**: an order-preserving reindexing
  transports compiled refinement and native ordered replay (`ExitLe`) of
  written multi-exit code;
- `regionLe_of_exitLe`: `ExitLe` is satisfied in every admissible model
  (`Admissible`, the restricted class of `OrderedRegionValidity` at the fixed
  `J`). Reflection is over all admissible models of all `J`
  (`FiniteExit.exitLe_iff_valid`);
- **`exitLe_iff_entails`**: `ExitLe` between the actual regions is exactly
  entailment, in the LetCase refinement institution
  (`Refinement.institution`, theory `caseTheory`), of the packed LetCase
  sentence.

Scope: acyclic written `FiniteExit` code with outward exits; no cyclic or
native flat completeness is claimed.

Remaining obligations:
- a model-level comorphism into the unrestricted LetCase refinement
  institution is obstructed for the packed sentence map
  (`LetCaseModels.no_packed_corridor_into_letCase`). The model-level bridge
  runs from posetal ordered models to their LetCase arrow algebras
  (`LetCaseModels`: `exit_holds_iff`, `arrowAlgebra_reduct`,
  `forgetComorphism`);
- reflection at one fixed `J`. `regionLe_of_exitLe` is soundness at each
  admissible model, while completeness ranges over the admissible models of
  every `J`;
- bundling the order-preserving reindexings as a signature category with a
  theory-morphism functor (`labelHom` and `exitLe_relabel` give the
  components).
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Inst Room)
open LambdaSSA.Acyclic (Code FiniteExit)
open LambdaSSA.Region (packedExitType)
open LetCase.LocallyNameless (Refinement)

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}

/-! ## Relabelling -/

theorem relabelExit_toSSA (g : P ⟶ Q) {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n}
    (c : FiniteExit P.Instr L β) : (relabelExit g c).toSSA = c.toSSA.mapInstr g.instr :=
  relabelExit_toSSA_proof g c

theorem relabelExit_encode_toSSA (g : P ⟶ Q) {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n}
    (c : FiniteExit P.Instr L β) (exit : Nat) :
    (relabelExit g c).encode.toSSA exit = (c.encode.toSSA exit).mapInstr g.instr :=
  relabelExit_encode_toSSA_proof g c exit

theorem relabelExit_encode_toLetCase (g : P ⟶ Q) {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n}
    (c : FiniteExit P.Instr L β) :
    (relabelExit g c).encode.toLetCase.1 = c.encode.toLetCase.1.mapInstr g.instr :=
  relabelExit_encode_toLetCase_proof g c

/-- The native sentence of a relabelled sentence is the relabelled native sentence. -/
theorem nativeSentence_map (g : P ⟶ Q) (e : ExitInequality P) :
    nativeSentence (mapExit g e) = mapRegionEquation g (nativeSentence e) :=
  nativeSentence_map_proof g e

/-- The packed sentence of a relabelled sentence is the relabelled packed sentence. -/
theorem packedSentence_map (g : P ⟶ Q) (e : ExitInequality P) :
    packedSentence (mapExit g e) = mapRegionEquation g (packedSentence e) :=
  packedSentence_map_proof g e

theorem mapExit_id (e : ExitInequality P) : mapExit (𝟙 P) e = e := mapExit_id_proof e

theorem mapExit_comp (f : P ⟶ Q) (g : Q ⟶ S) (e : ExitInequality P) :
    mapExit (f ≫ g) e = mapExit g (mapExit f e) :=
  mapExit_comp_proof f g e

section Rooms

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

/-! ## The institution of written finite-exit inequalities -/

/-- Relabelling written finite-exit inequalities, with the existing model reduct. -/
@[expose] noncomputable def exitCorridor (g : P ⟶ Q) : orderedExitRoom J P ⟶ orderedExitRoom J Q where
  sen := mapExit g
  mod := regionReductFunctor g
  sat K e := (iff_of_eq (congrArg (fun s => (orderedRegionRoom J Q).Sat K s) (nativeSentence_map g e))).trans
    ((regionCorridor g).sat K (nativeSentence e))

theorem exitCorridor_id (P : InstrSig τ ε) : exitCorridor (J := J) (𝟙 P) = 𝟙 (orderedExitRoom J P) :=
  Room.hom_ext (funext mapExit_id) (by
    have h := congrArg Silmaril.Logic.Institution.Corridor.mod (regionCorridor_id (J := J) P)
    exact h)

theorem exitCorridor_comp (f : P ⟶ Q) (g : Q ⟶ S) :
    exitCorridor (J := J) (f ≫ g) = exitCorridor f ≫ exitCorridor g :=
  Room.hom_ext (funext (mapExit_comp f g)) (by
    have h := congrArg Silmaril.Logic.Institution.Corridor.mod (regionCorridor_comp (J := J) f g)
    exact h)

/-- **The ordered institution of written finite-exit inequalities.** -/
@[expose] noncomputable def orderedExitInst (J : V ⥤ C) [StrongElgotFreydCategory J] :
    InstrSig τ ε ⥤ Room.{0, 0, 1} where
  obj := orderedExitRoom J
  map g := exitCorridor g
  map_id := exitCorridor_id
  map_comp := exitCorridor_comp

/-- The bundled institution of written finite-exit inequalities. -/
@[expose] noncomputable def orderedExitInstitution (J : V ⥤ C) [StrongElgotFreydCategory J] (τ ε : Type)
    [TypeFormers τ] : Inst.{1, 0, 0, 0, 1} :=
  ⟨InstrSig τ ε, orderedExitInst J⟩

/-! ## Comorphisms to the native region refinement institution -/

/-- Read a written sentence as the native inequality of its actual regions. -/
@[expose] noncomputable def nativeCorridor (P : InstrSig τ ε) :
    orderedExitRoom J P ⟶ orderedRegionRoom J P where
  sen := nativeSentence
  mod := 𝟭 _
  sat _ _ := Iff.rfl

theorem nativeCorridor_natural (g : P ⟶ Q) :
    exitCorridor (J := J) g ≫ nativeCorridor Q = nativeCorridor P ≫ regionCorridor g :=
  Room.hom_ext (funext fun e => nativeSentence_map g e) (functor_ext_of_discrete fun _ => rfl)

/-- **The written finite-exit institution maps to the native region
refinement institution** (identity on signatures and models). -/
@[expose] noncomputable def exitNativeComorphism (τ ε : Type) [TypeFormers τ] :
    Inst.CoHom (orderedExitInstitution J τ ε) (orderedRegionInstitution J τ ε) where
  Φ := 𝟭 _
  ρ := { app := nativeCorridor, naturality := fun _ _ g => nativeCorridor_natural g }

variable [FreydCategory.CentralUnit J]

/-- **Exact model-wise satisfaction of packing**: in every ordered region
model, for its own order, the packed single-exit sentence holds exactly when
the original multi-exit sentence does. -/
theorem packLe_iff (K : OrderedRegionModel J P) (e : ExitInequality P) :
    RegionLe J K (packedSentence e) ↔ RegionLe J K (nativeSentence e) :=
  packLe_iff_proof K e

/-- Pack a written sentence into single-exit code at the nested exit sum. -/
@[expose] noncomputable def packCorridor (P : InstrSig τ ε) :
    orderedExitRoom J P ⟶ orderedRegionRoom J P where
  sen := packedSentence
  mod := 𝟭 _
  sat K e := packLe_iff (ShrinkHoms.fromShrinkHoms K).as e

theorem packCorridor_natural (g : P ⟶ Q) :
    exitCorridor (J := J) g ≫ packCorridor Q = packCorridor P ≫ regionCorridor g :=
  Room.hom_ext (funext fun e => packedSentence_map g e) (functor_ext_of_discrete fun _ => rfl)

/-- **Packing as a comorphism of refinement institutions.** -/
@[expose] noncomputable def exitPackComorphism (τ ε : Type) [TypeFormers τ] :
    Inst.CoHom (orderedExitInstitution J τ ε) (orderedRegionInstitution J τ ε) where
  Φ := 𝟭 _
  ρ := { app := packCorridor, naturality := fun _ _ g => packCorridor_natural g }

/-- Packing followed by the existing compiler comorphism to compiled LetIter. -/
@[expose] noncomputable def exitCompileComorphism (τ ε : Type) [TypeFormers τ]
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv)) :
    Inst.CoHom (orderedExitInstitution J τ ε) (orderedIterInstitution J τ ε) :=
  (exitPackComorphism τ ε).comp (orderedEncodeComorphism central τ ε)

end Rooms

/-! ## The test signature -/

section TSig

open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open LambdaSSA.Acyclic.Native (ExitLe)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α}
  {src trg : K → Ty α} {a₀ : α}

theorem labelHom_id {Pl : K → Type} :
    labelHom (G := G) (gsrc := gsrc) (gtrg := gtrg) (src := src) (trg := trg) (a₀ := a₀)
      (P := Pl) (fun _ => id) = 𝟙 _ :=
  labelHom_id_proof

theorem labelHom_comp {Pl Pl' Pl'' : K → Type} (μ : ∀ k, Pl k → Pl' k) (ν : ∀ k, Pl' k → Pl'' k) :
    labelHom (G := G) (gsrc := gsrc) (gtrg := gtrg) (src := src) (trg := trg) (a₀ := a₀)
      (fun k => ν k ∘ μ k) = labelHom μ ≫ labelHom ν :=
  labelHom_comp_proof μ ν

variable {Pl Pl' : K → Type} [∀ k, Preorder (Pl k)] [∀ k, Preorder (Pl' k)]

local notation "Γt" => (Ctx.nil : Ctx Empty (Ty α))
local notation "Rf" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := Pl) (src := src) (trg := trg) (a₀ := a₀))
local notation "Rf'" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := Pl') (src := src) (trg := trg) (a₀ := a₀))

/-- An order-preserving label reindexing transports compiled refinement. -/
theorem refine_relabel (μ : ∀ k, Pl k → Pl' k) (hμ : ∀ k, Monotone (μ k))
    {n : Nat} {β : BoundCtx (Ty α) n} {a b : LetCase.LocallyNameless.Tm Empty (TSig G gsrc gtrg K Pl src trg a₀) n}
    {A : Ty α} (h : Refinement TEff.pure Γt Rf β a b A) :
    Refinement TEff.pure Γt Rf' β (a.mapInstr (labelHom μ).instr) (b.mapInstr (labelHom μ).instr) A :=
  refine_relabel_proof μ hμ h

/-- **Native ordered replay is natural for order-preserving label reindexings.** -/
theorem exitLe_relabel (μ : ∀ k, Pl k → Pl' k) (hμ : ∀ k, Monotone (μ k))
    {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}
    {p q : FiniteExit (TSig G gsrc gtrg K Pl src trg a₀) (List.ofFn E) β}
    (h : ExitLe β (List.ofFn E) p.toSSA q.toSSA) :
    ExitLe β (List.ofFn E) (relabelExit (labelHom μ) p).toSSA (relabelExit (labelHom μ) q).toSSA :=
  exitLe_relabel_proof μ hμ h

/-- **Derivability is entailment in the LetCase refinement institution** of the
packed LetCase sentence. -/
theorem exitLe_iff_entails (e : ExitInequality (tsig G gsrc gtrg K Pl src trg a₀)) :
    ExitLe e.1.ctx (List.ofFn e.1.exits) e.2.1.toSSA e.2.2.toSSA ↔
      (Refinement.institution.obj (Refinement.casePSig (TSig G gsrc gtrg K Pl src trg a₀) Γt)).Entails
        (Refinement.caseTheory TEff.pure Γt Rf).sentences
        [⟨⟨e.1.vars, e.1.ctx, packedExitType (List.ofFn e.1.exits)⟩,
          (e.2.1.encode.toLetCase, e.2.2.encode.toLetCase)⟩] :=
  (FiniteExit.exitLe_iff_refine _ _).trans
    (Refinement.case_entails_iff (Φ := TSig G gsrc gtrg K Pl src trg a₀) TEff.pure Γt Rf
      (i := ⟨e.1.vars, e.1.ctx, packedExitType (List.ofFn e.1.exits)⟩)
      e.2.1.encode.toLetCase e.2.2.encode.toLetCase).symm

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

/-- **Native ordered replay is satisfied in every admissible model** of the
room of written finite-exit inequalities. -/
theorem regionLe_of_exitLe (M : OrderedRegionModel J (tsig G gsrc gtrg K Pl src trg a₀))
    (hM : Admissible M) (e : ExitInequality (tsig G gsrc gtrg K Pl src trg a₀))
    (h : ExitLe e.1.ctx (List.ofFn e.1.exits) e.2.1.toSSA e.2.2.toSSA) :
    RegionLe J M (nativeSentence e) :=
  regionLe_of_exitLe_proof M hM e h

end TSig

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
