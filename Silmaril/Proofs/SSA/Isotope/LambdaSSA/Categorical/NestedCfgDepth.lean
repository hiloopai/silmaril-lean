module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Admission.Finite.MultiNested.Depth.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.Live.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgDepthSyntax
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgMultiAdmission
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgMultiSyntax
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgFiniteSyntax
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.CfgReadback.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.CfgReadback.SlotMaps.Boundary.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.CfgReadback.SlotMaps.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Exits.Check.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Exits.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Trim.Check.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Thms

/-! # Recursive typing anchors and comparison for exact nested CFG witnesses -/

public section

universe v u₁ u₂ v₁ v₂

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgDepth

open Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LambdaSSA.NestedAdmission.Finite (branchesTo anchored)
open Silmaril.Isotope.LambdaSSA.NestedAdmission.Finite.MultiNested (InnerMask)
open Silmaril.Isotope.LambdaSSA.NestedAdmission.Finite.MultiNested.Depth
open NestedCfgMultiAdmission (Coordinates payloadType payloadMap wideTypes slot labels localAt exitAt
  local_plain local_tagged leaf_routes select_inner)
open NestedCfgMultiSyntax (Fits)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Φ : Type v} [HasTy Φ (Ty Empty)]

private theorem lookup_local (mask : InnerMask) (tags : Fin (mask.retainedTail + 1) → Option CaseTag)
    (out : RouteLayout Empty) (i : Fin (mask.retainedTail + 1)) :
    (extend mask tags out)[i.val]? = some (mask.types i, tags i) := by
  rw [extend, List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem?_ofFn, dite_eq_left i.isLt]

private theorem lookup_exit (mask : InnerMask) (tags : Fin (mask.retainedTail + 1) → Option CaseTag)
    (out : RouteLayout Empty) (i : Nat) :
    (extend mask tags out)[mask.retainedTail + 1 + i]? = out[i]? := by
  rw [extend, List.getElem?_append_right (by simp only [List.length_ofFn]; omega)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]

private theorem extend_types (mask : InnerMask) (tags : Fin (mask.retainedTail + 1) → Option CaseTag)
    {out : RouteLayout Empty} {L : LCtx (Ty Empty)} (shape : out.map Prod.fst = L) :
    (extend mask tags out).map Prod.fst = labels mask.types L := by
  simp [extend, labels, List.map_ofFn, Function.comp_def, shape]

private def TargetFits (W : LCtx (Ty Empty)) (i : Nat) (A : Ty Empty) : Option CaseTag → Prop
  | none => At W i A
  | some tag => ∃ D, At W i (tag.sumType A D)

private theorem local_fits {n : Nat} {S : Fin n → Ty Empty} {W : LCtx (Ty Empty)} {i : Fin n}
    {A : Ty Empty} {tag : Option CaseTag} (hit : TargetFits (labels S W) i A tag) :
    Fits A tag (S i) := by
  cases tag with
  | none => exact Option.some.inj ((localAt S W i).symm.trans hit)
  | some tag =>
      obtain ⟨D, bound⟩ := hit
      exact ⟨D, Option.some.inj ((localAt S W i).symm.trans bound)⟩

private theorem exit_fits {n : Nat} {S : Fin n → Ty Empty} {W : LCtx (Ty Empty)} {i : Nat}
    {A : Ty Empty} {tag : Option CaseTag} (hit : TargetFits (labels S W) (n + i) A tag) :
    TargetFits W i A tag := by
  cases tag with
  | none => simpa [TargetFits, At, labels, List.getElem?_append_right] using hit
  | some tag => simpa [TargetFits, At, labels, List.getElem?_append_right] using hit

private theorem fit_type {A B : Ty Empty} {choice : Option CaseTag} (fit : Fits A choice B) :
    ∃ D, B = payloadType A D choice := by
  cases choice
  · exact ⟨.empty, fit⟩
  · exact fit

section Model

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C] [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel (Ty Empty) V) [InstructionModel J M Φ]

local notation "Arrow[" Γ ";" L "]" => J.obj (ctxObj M Γ) ⟶ J.obj (labelObj M L)

private def TableTargets (Γ : VCtx (Ty Empty)) (out : RouteLayout Empty) (raw common : Region Φ) : Prop :=
  ∀ {W : LCtx (Ty Empty)}, out.length = W.length →
    ∀ {h : raw.HasType Γ W} {f : Arrow[Γ; W]}, RegionDenotes J M h f →
    ∀ {i A tag}, out[i]? = some (A, tag) → branchesTo i common = true → TargetFits W i A tag

private def RowTargets (Γ : VCtx (Ty Empty)) (out : RouteLayout Empty) (choice : Option CaseTag)
    (P : Ty Empty) (raw common : Region Φ) : Prop :=
  ∀ {W : LCtx (Ty Empty)}, out.length = W.length →
    ∀ {B : Ty Empty}, Fits P choice B →
    ∀ {h : raw.HasType (B :: Γ) W} {f : Arrow[(B :: Γ); W]}, RegionDenotes J M h f →
    ∀ {i A tag}, out[i]? = some (A, tag) → branchesTo i common = true → TargetFits W i A tag

/-- Invert the original exact witness, restrict its own table and use the
checked local paths to recover the payload type and tag at each retained slot. -/
private theorem read_wide {Γ : VCtx (Ty Empty)} {out : RouteLayout Empty} {raw entry : Region Φ}
    (mask : InnerMask) (tags : Fin (mask.retainedTail + 1) → Option CaseTag)
    {table : CfgRestriction Φ (mask.writtenTail + 1)} {rows : Fin (mask.retainedTail + 1) → Region Φ}
    (restrict : table.Valid mask.keep out.length raw)
    (er : table.entry.checkRoutes? (extend mask tags out) Γ = some entry)
    (rt : ∀ i, RowTargets J M Γ (extend mask tags out) (tags i) (mask.types i)
      (table.rows (mask.keep i)) (rows i))
    (paths : ∀ i, i ∈ anchored entry rows mask.retainedTail)
    (roll : IterationRolling C) {W : LCtx (Ty Empty)} (len : out.length = W.length)
    {h : raw.HasType Γ W} {f : Arrow[Γ; W]} (d : RegionDenotes J M h f) :
    ∃ D, CfgDenotesAt J M (wideTypes mask.types tags D) table.entry (fun i => table.rows (mask.keep i)) f := by
  obtain ⟨S, _, slim⟩ := (len ▸ restrict : table.Valid mask.keep W.length raw).readback J M roll d
  let X := fun i => S (mask.keep i)
  have saved := slim
  obtain ⟨he, _, _, _, _, _, dr, _⟩ := slim
  have blockLen : (extend mask tags out).length = (labels X W).length := by simp [extend, labels, len]
  have initial (i : Fin (mask.retainedTail + 1)) (edge : branchesTo i entry = true) :
      Fits (mask.types i) (tags i) (X i) :=
    local_fits (NestedCfgFiniteSyntax.route_target true er edge (lookup_local mask tags out i) he)
  have advance (j i : Fin (mask.retainedTail + 1)) (fit : Fits (mask.types j) (tags j) (X j))
      (edge : branchesTo i (rows j) = true) : Fits (mask.types i) (tags i) (X i) :=
    local_fits (rt j blockLen fit (dr j) (lookup_local mask tags out i) edge)
  have types (i : Fin (mask.retainedTail + 1)) : ∃ D, X i = payloadType (mask.types i) D (tags i) :=
    fit_type (NestedCfgFiniteSyntax.of_worklist initial advance (paths i))
  choose D eq using types
  change CfgDenotesAt J M X _ _ f at saved
  rw [show X = wideTypes mask.types tags D from funext eq] at saved
  exact ⟨D, saved⟩

private def TableComparison (Γ : VCtx (Ty Empty)) (out : RouteLayout Empty) (raw : Region Φ)
    (K : LCtx (Ty Empty)) (f : Arrow[Γ; K]) : Prop :=
  ∀ {W : LCtx (Ty Empty)} (post : labelObj M K ⟶ labelObj M W), Coordinates M out post →
    out.length = W.length →
    ∀ {t : raw.HasType Γ W} {g : Arrow[Γ; W]}, RegionDenotes J M t g → g = f ≫ J.map post

private def RowComparison (Γ : VCtx (Ty Empty)) (out : RouteLayout Empty) (choice : Option CaseTag)
    (P : Ty Empty) (raw : Region Φ) (K : LCtx (Ty Empty)) (f : Arrow[(P :: Γ); K]) : Prop :=
  ∀ {W : LCtx (Ty Empty)} (post : labelObj M K ⟶ labelObj M W), Coordinates M out post →
    out.length = W.length → ∀ D : Ty Empty,
    ∀ {t : raw.HasType (payloadType P D choice :: Γ) W} {g : Arrow[(payloadType P D choice :: Γ); W]},
      RegionDenotes J M t g → J.map (ctxObj M Γ ◁ payloadMap M P D choice) ≫ g = f ≫ J.map post

private def TableResult (Γ : VCtx (Ty Empty)) (out : RouteLayout Empty) (raw common : Region Φ) : Prop :=
  TableTargets J M Γ out raw common ∧
    ∀ {K : LCtx (Ty Empty)}, out.map Prod.fst = K →
      ∃ (f : Arrow[Γ; K]) (h : common.HasType Γ K),
        RegionDenotes J M h f ∧ TableComparison J M Γ out raw K f

private def RowResult (Γ : VCtx (Ty Empty)) (out : RouteLayout Empty) (choice : Option CaseTag)
    (P : Ty Empty) (raw common : Region Φ) : Prop :=
  RowTargets J M Γ out choice P raw common ∧
    ∀ {K : LCtx (Ty Empty)}, out.map Prod.fst = K →
      ∃ (f : Arrow[(P :: Γ); K]) (h : common.HasType (P :: Γ) K),
        RegionDenotes J M h f ∧ RowComparison J M Γ out choice P raw K f

/-- Each induction step reads back its actual retained types and assembles
the common dispatcher from the recursively compared component arrows. -/
private theorem table_result {Γ : VCtx (Ty Empty)} {out : RouteLayout Empty} {raw common : Region Φ}
    (checked : TableCheck Γ out raw common) (roll : IterationRolling C) : TableResult J M Γ out raw common := by
  refine TableCheck.rec
    (motive_1 := fun Γ out raw common _ => TableResult J M Γ out raw common)
    (motive_2 := fun Γ out choice P raw common _ => RowResult J M Γ out choice P raw common)
    ?_ ?_ ?_ checked
  · intro Γ out raw mask tags table entry rows restrict _ entryRoute _ paths ih
    have rowTarget (i : Fin (mask.retainedTail + 1)) :
        RowTargets J M Γ (extend mask tags out) (tags i) (mask.types i)
          (table.rows (mask.keep i)) (rows i) :=
      (ih i).1
    constructor
    · intro W len h f d i A tag atExit edge
      obtain ⟨D, slim⟩ := read_wide J M mask tags restrict entryRoute rowTarget paths roll len d
      obtain ⟨he, _, _, _, _, _, dr, _⟩ := slim
      have hit := (lookup_exit mask tags out i).trans atExit
      rcases Bool.or_eq_true_iff.mp edge with fromEntry | fromBlock
      · exact exit_fits (NestedCfgFiniteSyntax.route_target true entryRoute fromEntry hit he)
      · obtain ⟨j, _, reach⟩ := List.any_eq_true.mp fromBlock
        have blockLen : (extend mask tags out).length = (labels (wideTypes mask.types tags D) W).length := by
          simp [extend, labels, len]
        have fit : Fits (mask.types j) (tags j) (wideTypes mask.types tags D j) := by
          cases ch : tags j <;> simp [Fits, wideTypes, payloadType, ch]
        exact exit_fits (rowTarget j blockLen fit (dr j) hit reach)
    · intro K shape
      have localTypes := extend_types mask tags shape
      have entryChecked := Region.checkRoutes?_sound entryRoute
      have entryTyped := localTypes ▸ entryChecked.hasType
      obtain ⟨fe, de⟩ := regionDenotes_exists J M entryTyped
      have rowFamily i := (ih i).2 localTypes
      choose fb hb db rowEq using rowFamily
      obtain ⟨collective, dc⟩ := collectiveDenotes_exists_succ J M mask.retainedTail Γ mask.types K fb
      let f := cfgDispatchArrow J M mask.types fe collective
      have small : CfgDenotesAt J M mask.types _ _ f :=
        ⟨entryTyped, hb, fe, fb, collective, de, db, dc, rfl⟩
      refine ⟨f, .cfg mask.types entryTyped hb, small.denotes J M, ?_⟩
      intro W post coord len t g actual
      obtain ⟨D, wide⟩ := read_wide J M mask tags restrict entryRoute rowTarget paths roll len actual
      let T := wideTypes mask.types tags D
      let stateMap := slot M mask.types tags D
      let boundary := mapSlotBoundaryAlong M stateMap post
      have coords : Coordinates M (extend mask tags out) boundary :=
        NestedCfgMultiAdmission.extend_coordinates M mask.types tags D coord
      have blockLen : (extend mask tags out).length = (labels T W).length := by simp [extend, labels, len]
      have split_eq {Δ : VCtx (Ty Empty)}
          {a : Arrow[Δ; (labels mask.types K)]} {b : Arrow[Δ; (labels T W)]}
          (eq : b = a ≫ J.map boundary) :
          b ≫ J.map (labelAppendSplit M (List.ofFn T) W) =
            a ≫ J.map (labelAppendSplit M (List.ofFn mask.types) K) ≫
              J.map (coprod.map post (mapSlotLabels M stateMap)) := by
        rw [eq, Category.assoc, ← J.map_comp, mapSlotBoundaryAlong_split, J.map_comp]
      obtain ⟨_, _, ge, gb, other, we, wb, wc, rfl⟩ := wide
      have compared := cfgDispatchArrow_map_of_slot_squares J M (𝟙 (ctxObj M Γ)) stateMap post (e := fe) (e' := ge) dc wc
        (entryRoute := ?_) (rowRoutes := ?_)
      · simpa only [J.map_id, Category.id_comp] using compared.symm
      · rw [J.map_id, Category.id_comp]
        have eq := RegionConstructorRoutes.denotes J M (leaf_routes M coords entryChecked) de we
        rw [J.map_id, Category.comp_id] at eq
        exact split_eq eq.symm
      · intro i
        rw [MonoidalCategory.id_tensorHom]
        have eq := rowEq i boundary coords blockLen (D i) (wb i)
        simpa only [Category.assoc] using split_eq (Δ := mask.types i :: Γ) eq
  · intro Γ out P raw common route
    constructor
    · intro W len B fit h f d i A tag atExit edge
      change B = P at fit
      subst B
      exact NestedCfgFiniteSyntax.route_target true route edge atExit h
    · intro K shape
      have checked := Region.checkRoutes?_sound route
      have typed := shape ▸ checked.hasType
      obtain ⟨f, df⟩ := regionDenotes_exists J M typed
      refine ⟨f, typed, df, ?_⟩
      intro W post coord len D t g actual
      have eq := RegionConstructorRoutes.denotes J M (leaf_routes M coord checked) df actual
      rw [J.map_id, Category.comp_id] at eq
      change J.map (ctxObj M Γ ◁ 𝟙 (M.obj P)) ≫ g = _
      rw [MonoidalCategory.whiskerLeft_id, J.map_id, Category.id_comp]
      exact eq.symm
  · intro Γ out tag P raw body common prune child ih
    constructor
    · intro W len B fit h f d i A routeTag atExit edge
      obtain ⟨D, rfl⟩ := fit
      obtain ⟨_, selected⟩ := select_inner J M prune d
      exact ih.1 len selected atExit edge
    · intro K shape
      obtain ⟨f, typed, df, compare⟩ := ih.2 shape
      refine ⟨f, typed, df, ?_⟩
      intro W post coord len D t g actual
      obtain ⟨_, selected⟩ := select_inner J M prune actual
      exact compare post coord len selected

theorem compare {d : Nat} (shape : Shape d) {Γ : VCtx (Ty Empty)} {L : LCtx (Ty Empty)} {raw : Region Φ}
    (roll : IterationRolling C) (ok : compare? shape raw Γ L = .certified)
    {h h' : raw.HasType Γ L} {f g : Arrow[Γ; L]}
    (left : RegionDenotes J M h f) (right : RegionDenotes J M h' g) : f = g := by
  let out : RouteLayout Empty := L.map (fun A => (A, none))
  cases found : check? shape Γ out raw with
  | none => simp [compare?, out, found] at ok
  | some common =>
      have checked := NestedCfgDepthSyntax.checked shape found
      have layoutTypes : out.map Prod.fst = L := by simp [out, List.map_map, Function.comp_def]
      obtain ⟨base, _, _, transport⟩ := (table_result J M checked roll).2 layoutTypes
      have coord := NestedCfgMultiAdmission.identity_coordinates M L
      have len : out.length = L.length := by simp [out]
      have el := transport (𝟙 _) coord len left
      have er := transport (𝟙 _) coord len right
      exact el.trans er.symm

end Model

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgDepth
