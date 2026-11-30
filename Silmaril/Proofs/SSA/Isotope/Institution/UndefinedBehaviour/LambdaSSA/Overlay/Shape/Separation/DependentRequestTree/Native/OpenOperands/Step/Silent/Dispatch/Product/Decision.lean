module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Defs
import Silmaril.Proofs.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Observer
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Thms
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Product.Search.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Product.Probe.Thms
import Mathlib.Data.Fin.Embedding
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Product.Observer.Defs

public section

namespace Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch

open Silmaril
open Silmaril.Isotope
open Silmaril.Isotope.LambdaSSA.UB.Overlay
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Table
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree (RequestSignature)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (CallerEnumeration ConfigurationEnumeration ReplyEnumeration ProductConfig ProductEdge ProductPath
    Head HeadObserver productContains productContains_iff)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.ProductSearch
  (visits visits_exact visits_path simple_path_bound)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.TwoRequest (Exits Tag)
open CFG.Dependent (Packet)
open CFG.Dependent.Native (withExitUB)
open Syntax (Payload StatePrimitives Primitives model)

universe u v

variable {Φ : Type u} [HasTy Φ Syntax.Ty] [DecidableEq Φ] {S : RequestSignature Φ}
  {R T : List Syntax.Ty} {A : Syntax.Ty}
  {g : Table S R} {h : Table S T} {a : Payload (R.get g.entry)} {b : Payload (T.get h.entry)}
  {replies : ReplyEnumeration S} {left : ConfigurationEnumeration R} {right : ConfigurationEnumeration T}

theorem mismatch_path {point : ProductConfig R T} {trail : List (ProductEdge S R T)}
    (found : g.productMismatch? h a b replies left right = some (point, trail)) :
    ProductPath (g.productEdges h a b replies left right) (⟨g.entry, a⟩, ⟨h.entry, b⟩) trail point ∧
      (g.head left a point.1).checkPair replies (fun _ _ => true) (h.head right b point.2) = false := by
  have listed := List.mem_of_find?_eq_some found
  have path := visits_path (edges := g.productEdges h a b replies left right)
    (entry := (⟨g.entry, a⟩, ⟨h.entry, b⟩)) (left := left) (right := right) listed
  exact ⟨path, by simpa using List.find?_some found⟩

private theorem unit_checker (p : Head S R) (q : Head S T) (related : Packet R → Packet T → Bool) :
    p.checkPairWith replies (fun i j => decide ((i, Value.unit (α := Unit)) = (j, Value.unit))) related q =
      p.checkPair replies related q := by
  cases p <;> cases q <;> (try (cases_type Bool <;> try cases_type Bool)) <;>
    first | rfl | simp [Head.checkPairWith, Head.checkPair]

private theorem unit_mismatch :
    headProductMismatch? (g.head left a) (h.head right b) (fun _ _ => .unit) (fun _ _ => .unit)
      (⟨g.entry, a⟩, ⟨h.entry, b⟩) replies left right = g.productMismatch? h a b replies left right := by
  simp only [headProductMismatch?, Table.productMismatch?, Table.productVisits, unit_checker]
  rfl

section Observer

variable (lower : HeadObserver.{u,v} S R) (upper : HeadObserver.{u,v} S T)
  (start : ProductConfig R T)

local notation "productEdgesFn" => headProductEdges lower.head upper.head replies
local notation "mismatch" => headProductMismatch? lower.head upper.head lower.returnValue upper.returnValue
  start replies left right
local notation "sameReturn" => fun p q i j => decide ((i, lower.returnValue p i) = (j, upper.returnValue q j))

theorem head_sound {σ : Type v} (good : mismatch = none) (prim : StatePrimitives Φ σ) (s : σ) :
    HeadObserver.observe lower prim start.1 s ≤ HeadObserver.observe upper prim start.2 s := by
  let seen := (visits productEdgesFn start left right).map Prod.fst
  have exactVisits := (visits_exact productEdgesFn start left right).2
  let related := productContains seen
  have initial : related start.1 start.2 = true :=
    (productContains_iff _ _ _).mpr ((exactVisits _).mpr ⟨[], .start⟩)
  apply lower.closed_relation_sound upper prim (fun p q => related p q = true) _ initial s
  intro p q mem
  have checked : (lower.head p).checkPairWith replies (sameReturn p q) related (upper.head q) = true := by
    rw [Head.checkPairWith_edges]
    have seenPair : (p, q) ∈ seen := (productContains_iff _ _ _).mp mem
    obtain ⟨visit, listed, atPair⟩ := List.mem_map.mp seenPair
    have localGood := List.find?_eq_none.mp good visit listed
    have localCheck : (lower.head p).checkPairWith replies (sameReturn p q) (fun _ _ => true) (upper.head q) = true := by
      simpa [atPair] using localGood
    refine Bool.and_eq_true_iff.mpr ⟨localCheck, List.all_eq_true.mpr ?_⟩
    intro edge member
    obtain ⟨trail, path⟩ := (exactVisits _).mp seenPair
    exact (productContains_iff _ _ _).mpr ((exactVisits _).mpr ⟨trail ++ [edge], .step path member⟩)
  simpa only [decide_eq_true_eq] using (Head.checkPairWith_iff replies (sameReturn p q) related _ _).mp checked

end Observer

section Witness

variable (lower : HeadObserver.{u,0} S R) (upper : HeadObserver.{u,0} S T)

local notation "productEdgesFn" => headProductEdges lower.head upper.head replies
local notation "sameReturn" => fun p q i j => decide ((i, lower.returnValue p i) = (j, upper.returnValue q j))

private theorem path_refutes {start point : ProductConfig R T} {trail : List (ProductEdge S R T)}
    (walk : ProductPath productEdgesFn start trail point)
    (bad : (lower.head point.1).checkPairWith replies (sameReturn point.1 point.2) (fun _ _ => true) (upper.head point.2) = false) :
    ∃ prim : Primitives Φ (trail.length + 1),
      ¬ HeadObserver.observe lower prim start.1 0 ≤ HeadObserver.observe upper prim start.2 0 := by
  induction trail generalizing start with
  | nil =>
    have same := walk.nil_end
    subst point
    apply lower.local_mismatch_refutes upper start.1 start.2 0
    intro good
    have yes := (Head.checkPairWith_iff replies (sameReturn start.1 start.2) (fun _ _ => true)
      (lower.head start.1) (upper.head start.2)).mpr
      (by simpa using good)
    rw [bad] at yes
    cases yes
  | cons edge trail ih =>
    obtain ⟨listed, rest⟩ := walk.uncons
    obtain ⟨f, arg, next, next', reply, earlier, later, edgeEq⟩ :=
      Head.product_edge_forms replies listed
    obtain ⟨suffix, separates⟩ := ih rest
    rw [edgeEq] at separates
    exact lower.prepend_refutation upper start.1 start.2 earlier later reply suffix 0 separates

theorem head_witness {start : ProductConfig R T} {n : Nat}
    (bound : headProductCutoff lower.head upper.head start replies left right ≤ n)
    (bad : (headProductMismatch? lower.head upper.head lower.returnValue upper.returnValue
      start replies left right).isSome = true) :
    ∃ (prim : Primitives Φ n) (s : Fin n),
      ¬ HeadObserver.observe lower prim start.1 s ≤ HeadObserver.observe upper prim start.2 s := by
  obtain ⟨visit, found⟩ := Option.isSome_iff_exists.mp bad
  have listed := List.mem_of_find?_eq_some found
  have mismatch := List.find?_some found
  have walk := visits_path (edges := productEdgesFn) (entry := start) (left := left) (right := right) listed
  obtain ⟨shortest, path, simple, _⟩ := walk.shortest
  have fits := (simple_path_bound left right path simple).trans bound
  obtain ⟨small, separates⟩ := path_refutes lower upper path (by simpa using mismatch)
  let e := Fin.castLEEmb fits
  let prim : Primitives Φ n := fun f arg t =>
    if inside : t.val < shortest.length + 1 then (small f arg ⟨t.val, inside⟩).mapState e else .diverge
  have agree (f : Φ) (arg : Payload (instrSrc f)) (t : Fin (shortest.length + 1)) :
      prim f arg (e t) = (small f arg t).mapState e := dite_eq_left t.isLt
  refine ⟨prim, e 0, ?_⟩
  rw [lower.mapState e small prim agree, upper.mapState e small prim agree, Behaviour.mapState_le_iff]
  exact separates

end Witness

variable {raw : CFG.Dependent.Native.Typed Φ [R.get g.entry] Exits}
  {raw' : CFG.Dependent.Native.Typed Φ [T.get h.entry] Exits}
  {callers : CallerEnumeration A} {decodeLeft : Payload A → Payload (R.get g.entry)}
  {decodeRight : Payload A → Payload (T.get h.entry)}

theorem none_iff :
    g.checkEntries? h raw raw' callers decodeLeft decodeRight replies left right = none ↔
      g.checkNative raw = false ∨ h.checkNative raw' = false := by
  unfold Table.checkEntries?
  cases g.checkNative raw <;> cases h.checkNative raw' <;> simp

theorem sound {σ : Type v}
    (accepted : g.checkEntries? h raw raw' callers decodeLeft decodeRight replies left right = some true)
    (input : Payload A) (prim : StatePrimitives Φ σ) (s : σ) :
    Shape.denote (withExitUB raw g.selected) (model prim (g.visible.bindings (decodeLeft input))) s ≤
      Shape.denote (withExitUB raw' h.selected) (model prim (h.visible.bindings (decodeRight input))) s := by
  unfold Table.checkEntries? at accepted
  split at accepted
  · rename_i gate
    obtain ⟨checked, checked'⟩ := Bool.and_eq_true_iff.mp gate
    rw [g.observe_entry raw checked left, h.observe_entry raw' checked' right]
    have good := List.all_eq_true.mp (Option.some.inj accepted) input (callers.complete input)
    apply head_sound (replies := replies) (left := left) (right := right) (observer g left (decodeLeft input)) (observer h right (decodeRight input)) (⟨g.entry, decodeLeft input⟩, ⟨h.entry, decodeRight input⟩) _ prim s
    change headProductMismatch? (g.head left (decodeLeft input)) (h.head right (decodeRight input))
      (fun _ _ => .unit) (fun _ _ => .unit) _ replies left right = none
    rw [unit_mismatch]
    exact Option.isNone_iff_eq_none.mp good
  · cases accepted

theorem witness
    (rejected : g.checkEntries? h raw raw' callers decodeLeft decodeRight replies left right = some false) :
    let n := g.cutoff h callers decodeLeft decodeRight replies left right
    ∃ (input : Payload A) (prim : Primitives Φ n) (s : Fin n),
      ¬ Shape.denote (withExitUB raw g.selected) (model prim (g.visible.bindings (decodeLeft input))) s ≤
        Shape.denote (withExitUB raw' h.selected) (model prim (h.visible.bindings (decodeRight input))) s := by
  unfold Table.checkEntries? at rejected
  split at rejected
  · rename_i gate
    obtain ⟨checked, checked'⟩ := Bool.and_eq_true_iff.mp gate
    obtain ⟨input, listed, bad⟩ := List.all_eq_false.mp (Option.some.inj rejected)
    have count : (g.productVisits h (decodeLeft input) (decodeRight input) replies left right).length ≤
        g.cutoff h callers decodeLeft decodeRight replies left right := by
      have mem := List.mem_map_of_mem (f := fun a =>
        (g.productVisits h (decodeLeft a) (decodeRight a) replies left right).length) listed
      rw [Table.cutoff, List.max?_eq_some_max (List.ne_nil_of_mem mem)]
      exact List.le_max_of_mem mem
    have mismatch : (headProductMismatch? (g.head left (decodeLeft input)) (h.head right (decodeRight input))
        (fun _ _ => .unit) (fun _ _ => .unit) (⟨g.entry, decodeLeft input⟩, ⟨h.entry, decodeRight input⟩)
        replies left right).isSome = true := by
      rw [unit_mismatch]
      cases found : g.productMismatch? h (decodeLeft input) (decodeRight input) replies left right with
      | none => exact (bad (Option.isNone_iff_eq_none.mpr found)).elim
      | some _ => rfl
    obtain ⟨prim, s, separates⟩ := head_witness (observer g left (decodeLeft input))
      (observer h right (decodeRight input)) count mismatch
    refine ⟨input, prim, s, ?_⟩
    rw [g.observe_entry raw checked left, h.observe_entry raw' checked' right]
    exact separates
  · cases rejected

theorem cutoff_iff (checked : g.checkNative raw = true) (checked' : h.checkNative raw' = true) :
    let n := g.cutoff h callers decodeLeft decodeRight replies left right
    g.checkEntries? h raw raw' callers decodeLeft decodeRight replies left right = some true ↔
      ∀ (input : Payload A) (prim : Primitives Φ n) (s : Fin n),
        Shape.denote (withExitUB raw g.selected) (model prim (g.visible.bindings (decodeLeft input))) s ≤
          Shape.denote (withExitUB raw' h.selected) (model prim (h.visible.bindings (decodeRight input))) s := by
  constructor
  · exact sound
  · intro valid
    cases verdict : g.checkEntries? h raw raw' callers decodeLeft decodeRight replies left right with
    | none => simpa [checked, checked'] using none_iff.mp verdict
    | some b =>
      cases b with
      | true => rfl
      | false =>
        obtain ⟨input, prim, s, bad⟩ := witness verdict
        exact (bad (valid input prim s)).elim

theorem accepts_iff (checked : g.checkNative raw = true) (checked' : h.checkNative raw' = true) :
    g.checkEntries? h raw raw' callers decodeLeft decodeRight replies left right = some true ↔
      g.DeterministicRefines.{u,v} h raw raw' decodeLeft decodeRight := by
  refine ⟨fun yes _ => sound yes, fun valid => (cutoff_iff checked checked').mpr ?_⟩
  intro input prim s
  let n := g.cutoff h callers decodeLeft decodeRight replies left right
  let e : Fin n ↪ ULift.{v} (Fin n) := ⟨ULift.up, ULift.up_injective⟩
  let lifted : StatePrimitives Φ (ULift.{v} (Fin n)) := fun f arg t => (prim f arg t.down).mapState e
  have agree (f : Φ) (arg : Payload (instrSrc f)) (t : Fin n) :
      lifted f arg (e t) = (prim f arg t).mapState e := rfl
  have observes := valid _ input lifted (e s)
  rw [g.observe_entry raw checked left, h.observe_entry raw' checked' right,
    observeAt_mapState g left _ e prim lifted agree, observeAt_mapState h right _ e prim lifted agree,
    Behaviour.mapState_le_iff] at observes
  rwa [g.observe_entry raw checked left, h.observe_entry raw' checked' right]

theorem rejects_iff (checked : g.checkNative raw = true) (checked' : h.checkNative raw' = true) :
    g.checkEntries? h raw raw' callers decodeLeft decodeRight replies left right = some false ↔
      ¬ g.DeterministicRefines.{u,v} h raw raw' decodeLeft decodeRight := by
  have accepted := accepts_iff.{u,v} (replies := replies) (left := left) (right := right)
    (callers := callers) (decodeLeft := decodeLeft) (decodeRight := decodeRight) checked checked'
  rw [← accepted]
  unfold Table.checkEntries?
  simp [checked, checked', Bool.eq_false_iff]

end Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
