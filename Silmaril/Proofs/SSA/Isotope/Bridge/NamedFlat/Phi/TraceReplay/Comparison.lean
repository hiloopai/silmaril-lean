module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Phi.TraceReplay.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Erasure.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Phi.TraceReplay

open CategoryTheory
open Silmaril.SSA.LambdaRTL
open Silmaril.SSA.LambdaRTL.CFG.Cyclic
open LambdaSSA (Region FiniteCFG)
open LambdaSSA.Acyclic
open LambdaSSA.Semantics.Categorical (ctxObj labelObj labelInject packLabel packLabelIso unpackLabelExit)
open LambdaSSA.Semantics.Interaction (Transfer)
open LambdaSSA.Acyclic.Positional.Capture (ReplayEqv)
open LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution (sig traceRegionModel RankedValid)
open Silmaril.Isotope.Institution.Acyclic.Captured (denoteRanked ranked_trace_iff_lowering_replay
  rankedValid_iff_lowering_replay)
open LetIter.Semantics.Categorical (boundEnv boundObj envObj)
open LetSeq.StraightLine.Structural (Trace)
open LetSeq.StraightLine.Structural.Categorical (traceJ traceTypes traceInstructions)
open NamedFlat.Phi.SourceTyping (external)
open NamedFlat.Phi.SourceReadback (recount recount_erase)
open Silmaril.Isotope.Semantics (encodeValue encodeValue_injective)
open Silmaril.Semantics.NondeterministicTrace (Finite)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ]
  {V K : Type} [DecidableEq V] [DecidableEq K]
  {n : Nat} {β : BoundCtx (Ty Empty) n} {exits : List (Option K)} {exitType : Option K → Ty Empty}
  {s t : Source Φ V K β exits exitType}

local notation "J" => traceJ (α := Empty) (Φ := Φ)
local notation "T" => traceTypes Empty
local notation "ExitTypes" => List.ofFn (external exits exitType)
local notation "M" => LetSeq.StraightLine.Structural.model (α := Empty) (Φ := Φ)
local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty Empty))

private instance : LambdaSSA.Semantics.Interaction.Typed.AtomValues Empty := ⟨Atoms⟩

private theorem failure_bind {A B : Type} (k : A → Trace Empty Φ B) :
    (failure >>= k) = failure := by
  apply Finite.outcomes_injective
  ext p
  rcases p with ⟨b, w⟩
  simp [failure, Finite.mem_bind]

theorem primitive_compatible_proof (f : Φ) (a : Ty.denote Atoms (instrSrc f)) :
    primitive Φ f (encodeValue Atoms (instrSrc f) a) =
      ((M).eval f a >>= fun b => pure (encodeValue Atoms (instrTrg f) b)) := by
  classical
  let h : ∃ x, encodeValue Atoms (instrSrc f) x = encodeValue Atoms (instrSrc f) a := ⟨a, rfl⟩
  unfold primitive
  rw [dite_eq_left h, encodeValue_injective Atoms _ h.choose_spec]

private theorem inputEnv_slot (input : ctxObj T β.toList) (i : Fin n) :
    inputEnv β input i.val =
      encodeValue Atoms (β.get i) (boundEnv (Ty.denote Atoms) (contextMap T β input).2 i) := by
  simp [inputEnv, i.isLt]

private theorem store_slot (input : ctxObj T β.toList) (i : Fin n) :
    s.store input (s.captures i) = inputEnv β input i.val := by
  have found : NamedFlat.first s.captures (s.captures i) = some i := by
    unfold NamedFlat.first
    cases h : (List.finRange n).find? (fun j => decide (s.captures j = s.captures i)) with
    | none =>
      have absent := List.find?_eq_none.mp h i (List.mem_finRange i)
      simp at absent
    | some j =>
      have eq := of_decide_eq_true (List.find?_some (p := fun j => decide (s.captures j = s.captures i)) h)
      rw [s.distinct eq]
  simp [Source.store, found]

theorem source_flat_proof (a : Checked s) (input : ctxObj T β.toList) :
    s.orderedTrace input =
      LambdaSSA.Semantics.Erasure.region failure failure (primitive Φ) (inputEnv β input)
        (recount a.count a.flat.val).erase := by
  have labels : (s.graph.blocks.map Prod.fst).Nodup := by
    have checks := s.inScope
    simp only [Phi.OrderedExits.check, Phi.GlobalSSA.check, Phi.Graph.check, Bool.and_eq_true,
      decide_eq_true_eq] at checks
    simpa [Phi.OrderedExits.forScope, List.map_map, Function.comp_def] using checks.2.1.1.1
  let named := erasureModel (primitive Φ) failure
  have lexical := Phi.Forward.run_lowered named ⟨fun _ _ => rfl⟩ s.graph
    (Phi.Forward.infer s.graph exits s.inputs) (Phi.Forward.check_infer s.graph exits s.inputs labels)
    (s.store input ∘ some)
  have agrees (i : Fin n) :
      inputEnv β input i.val = Phi.inputEnv named (s.store input ∘ some) (s.captures i, 0) := by
    cases h : s.captures i with
    | none =>
      have ty := s.declared i
      rw [h] at ty
      have he : β.get i = .unit := ty
      rw [inputEnv_slot]
      simp only [Phi.inputEnv, Phi.liftStore]
      generalize boundEnv (Ty.denote Atoms) (contextMap T β input).2 i = value
      revert value
      rw [he]
      intro value
      cases value
      rfl
    | some name => simpa [h, Phi.inputEnv, Phi.liftStore] using (store_slot (s := s) input i).symm
  have original : Phi.OrderedExits.run named s.graph (s.store input ∘ some ∘ Sum.inl) =
      runSSA named (Versioning.compile (Phi.OrderedExits.lower s.normalized))
        (Phi.inputEnv named (s.store input ∘ some)) := lexical.symm
  change (Phi.OrderedExits.run named s.graph (s.store input ∘ some ∘ Sum.inl) >>=
      fun p => pure (treeExitNumber exits p)) = _
  rw [original, recount_erase]
  exact compile_run_erased (primitive Φ) failure failure_bind _ exits s.captures
    a.flat.property.1 _ _ agrees

private theorem trace_map_of {X Y : Type} (f : X ⟶ Y) (x : X) :
    (show Trace Empty Φ Y from ((J).map f).of x) = pure (f x) := rfl

private theorem ranked_pack_apply (a : Checked s) (input : ctxObj T β.toList) :
    let := traceInstructions (α := Empty) (Φ := Φ)
    a.rankedTrace input =
      (show Trace Empty Φ _ from (LetCase.Semantics.Categorical.denote J T
        (a.entry.table.toLetCase a.entry.checked a.entry.index a.entry.entry).2).of (contextMap T β input)) >>=
          fun v => pure (encodeValue Atoms (Region.packedExitType ExitTypes) v) := by
  let := traceInstructions (α := Empty) (Φ := Φ)
  let := Native.trace_region_coherent (Φ := Φ)
  have law := Positional.Capture.Table.toLetCase_denote J T a.entry.table a.entry.checked a.entry.index a.entry.entry
  have cancellation :
      (labelInject (L := [Region.packedExitType ExitTypes]) T 0 rfl ≫ unpackLabelExit T ExitTypes) ≫ packLabel T ExitTypes =
        𝟙 _ := by
    rw [Category.assoc, unpackLabelExit, Category.assoc,
      LambdaSSA.Semantics.Categorical.unpackLabel_packLabel, Category.comp_id]
    rw [LambdaSSA.Semantics.Categorical.labelInject_eq_sigma]
    simp [LambdaSSA.Semantics.Categorical.singletonLabelPayload]
  have arrow : a.rankedArrow = _ := law
  change (show Trace Empty Φ _ from a.rankedArrow.of input) >>= _ = _
  have applyLaw := congrArg (fun f => (show Trace Empty Φ (labelObj T ExitTypes) from f.of input)) arrow
  refine (congrArg (fun p => p >>= fun result =>
    pure (encodeValue Atoms (Region.packedExitType ExitTypes) (packLabel T ExitTypes result))) applyLaw).trans ?_
  simp only [Kleisli.Type.comp_of_eq_kleisliRight, Bind.kleisliRight, trace_map_of, bind_assoc, pure_bind]
  apply bind_congr
  intro v
  exact congrArg (fun z => pure (encodeValue Atoms (Region.packedExitType ExitTypes) z))
    (ConcreteCategory.congr_hom cancellation v)

private theorem letCase_apply_erased {A : Ty Empty} {u : LetCase.LocallyNameless.Tm Empty Φ n}
    (d : LetCase.LocallyNameless.Derivation Φ Γ₀ β u A) (input : ctxObj T β.toList) :
    let := traceInstructions (α := Empty) (Φ := Φ)
    ((show Trace Empty Φ _ from (LetCase.Semantics.Categorical.denote J T d).of (contextMap T β input)) >>=
      fun v => pure (encodeValue Atoms A v)) =
      LambdaSSA.Semantics.Erasure.term failure (primitive Φ) (inputEnv β input) (Morphism.CaseSSA.erase u) := by
  let := traceInstructions (α := Empty) (Φ := Φ)
  let x := contextMap T β input
  change ((show Trace Empty Φ (Ty.denote Atoms A) from
    (LetCase.Semantics.Categorical.denote J T d).of x) >>= fun v => pure (encodeValue Atoms A v)) = _
  have includeArrow := LambdaSSA.Acyclic.Native.denote_caseIter J T d
  have app := congrArg (fun f => (show Trace Empty Φ (Ty.denote Atoms A) from f.of x)) includeArrow
  refine (congrArg (fun p => p >>= fun v => pure (encodeValue Atoms A v)) app.symm).trans ?_
  have eval := LetIter.Semantics.Categorical.denoteOfType_eq
    (Ty.denote Atoms) M (Morphism.CaseIter.derivation d) x.1 x.2
  rw [Morphism.CaseIter.denote_derivation] at eval
  have free : LetIter.Semantics.Categorical.freeEnv (Ty.denote Atoms) (Γ := Γ₀) x.1 =
      fun z => z.elim := funext fun z => z.elim
  rw [free] at eval
  rw [← FlatLetCase.denote_erased M (primitive Φ) failure primitive_compatible_proof d
    (boundEnv (Ty.denote Atoms) x.2) _ (inputEnv_slot input)]
  exact congrArg (fun p => p >>= fun v => pure (encodeValue Atoms A v)) eval

theorem source_ranked_proof (a : Checked s) (input : ctxObj T β.toList) :
    (s.orderedTrace input >>= fun out => pure (Region.packedExitValue out.1 out.2)) =
      a.rankedTrace input := by
  let := traceInstructions (α := Empty) (Φ := Φ)
  let delimited := a.witness.delimited_of_shape a.shape
  let checked := a.witness.table_check delimited a.ranked
  let c := a.witness.checkedTable delimited checked
  let d := (FlatLetCase.compile a.witness a.ranked).toLetCase
  rw [source_flat_proof a input,
    ← FlatLetCase.compile_erased (primitive Φ) failure failure_bind a.witness a.ranked,
    ranked_pack_apply a input, letCase_apply_erased]
  change LambdaSSA.Semantics.Erasure.term failure (primitive Φ) (inputEnv β input) (Morphism.CaseSSA.erase d.1) =
    LambdaSSA.Semantics.Erasure.term failure (primitive Φ) (inputEnv β input) (Morphism.CaseSSA.erase c.toLetCase.1)
  have rewrite := a.witness.checkedTable_readback false delimited a.ranked checked
  let env := boundEnv (Ty.denote Atoms) (contextMap T β input).2
  have sound := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil Atoms M
    (ε := Bool) (fun _ pure => by cases pure)
    (.equiv (Morphism.CaseIter.embed_equiv rewrite)) (Morphism.CaseIter.derivation d.2)
    (Morphism.CaseIter.derivation c.toLetCase.2) env
  simp only [Morphism.CaseIter.denote_derivation] at sound
  rw [← FlatLetCase.denote_erased M (primitive Φ) failure primitive_compatible_proof d.2 env _ (inputEnv_slot input),
    ← FlatLetCase.denote_erased M (primitive Φ) failure primitive_compatible_proof c.toLetCase.2 env _ (inputEnv_slot input)]
  exact congrArg (fun p => p >>= fun v => pure (encodeValue Atoms (Region.packedExitType ExitTypes) v)) sound

private theorem result_injective {A B : Type} (f : A → B) (hf : Function.Injective f) :
    Function.Injective (fun p : Trace Empty Φ A => p >>= pure ∘ f) := by
  intro p q eq
  have mapped := congrArg Finite.outcomes eq
  rw [Finite.outcomes_bind_pure, Finite.outcomes_bind_pure] at mapped
  exact Finite.outcomes_injective (Set.image_injective.mpr (hf.prodMap Function.injective_id) mapped)

private theorem packTransfer_injective :
    Function.Injective (fun out : Transfer (Sigma Atoms) => Region.packedExitValue out.1 out.2) := by
  have same {a b : Runtime} {i j : Nat} :
      Region.packedExitValue i a = Region.packedExitValue j b → i = j ∧ a = b := by
    induction i generalizing j with
    | zero => cases j <;> simp [Region.packedExitValue]
    | succ i ih =>
      cases j with
      | zero => simp [Region.packedExitValue]
      | succ j =>
        intro h
        obtain ⟨rfl, rfl⟩ := ih (Silmaril.Isotope.Value.inr.inj h)
        exact ⟨rfl, rfl⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ eq
  obtain ⟨rfl, rfl⟩ := same eq
  rfl

omit [DecidableEq K] in
private theorem packLabel_injective :
    Function.Injective (packLabel T ExitTypes : labelObj T ExitTypes → Ty.denote Atoms (Region.packedExitType ExitTypes)) :=
  (packLabelIso T ExitTypes).toEquiv.injective

theorem orderedTrace_iff_ranked_proof (a : Checked s) (b : Checked t) :
    s.orderedTrace = t.orderedTrace ↔
      a.rankedArrow = b.rankedArrow := by
  constructor
  · intro eq
    apply Kleisli.hom_ext
    apply ConcreteCategory.hom_ext
    intro input
    apply result_injective (Φ := Φ) _ ((encodeValue_injective Atoms _).comp packLabel_injective)
    change a.rankedTrace input = b.rankedTrace input
    rw [← source_ranked_proof a, ← source_ranked_proof b, eq]
  · intro eq
    funext input
    apply result_injective (Φ := Φ) _ packTransfer_injective
    change (s.orderedTrace input >>= fun out => pure (Region.packedExitValue out.1 out.2)) =
      (t.orderedTrace input >>= fun out => pure (Region.packedExitValue out.1 out.2))
    rw [source_ranked_proof a, source_ranked_proof b]
    unfold Checked.rankedTrace
    rw [eq]

end Silmaril.Isotope.Bridge.NamedFlat.Phi.TraceReplay
