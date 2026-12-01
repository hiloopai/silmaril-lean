module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Embedding.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.WeakTree.Thms
import Mathlib.Logic.Small.Basic

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source

open Silmaril.Elgot (Embedding Iterate LawfulElgotMonad iter)
open Silmaril.Elgot.ITree (HasTrace TraceLE eq_iff_traceLE)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

local notation "Weak" => Silmaril.Elgot.ITree.Tree Events

-- A finite encoded trace has no existential reply-type field. The existing
-- trace extensionality theorem makes the resulting set of traces faithful.
theorem small_weak_proof (A : Type) : Small.{0} (Weak A) := by
  let code (t : Weak A) : Set (Except RequestTag A × Word) :=
    {p | HasTrace t (trace p.2 p.1)}
  have respects {t u : Weak A} (h : code t ⊆ code u) : TraceLE t u := by
    intro p seen
    apply (hasTrace_observation u p).2
    cases view : observation p with
    | none => trivial
    | some pair =>
      have observed := (hasTrace_observation t p).1 seen
      rw [view] at observed
      exact h observed
  refine small_of_injective (f := code) ?_
  intro t u same
  exact eq_iff_traceLE.2 ⟨respects (le_of_eq same), respects (le_of_eq same.symm)⟩

attribute [local instance] small_weak_proof

private abbrev SmallWeak (A : Type) := Shrink.{0} (Weak A)

private noncomputable def expand {A : Type} : SmallWeak A ≃ Weak A :=
  (equivShrink (Weak A)).symm

@[instance_reducible] private noncomputable def smallMonad : Monad SmallWeak where
  pure a := expand.symm (pure a)
  bind x f := expand.symm (expand x >>= fun a => expand (f a))

attribute [local instance] smallMonad

@[instance_reducible] private noncomputable def smallIterate : Iterate SmallWeak where
  iter f a := expand.symm (iter (fun x => expand (f x)) a)

attribute [local instance] smallIterate

@[local simp] private theorem expand_pure {A : Type} (a : A) :
    expand (pure a : SmallWeak A) = pure a :=
  expand.apply_symm_apply _

@[local simp] private theorem expand_bind {A B : Type} (x : SmallWeak A) (f : A → SmallWeak B) :
    expand (x >>= f) = (expand x >>= fun a => expand (f a)) :=
  expand.apply_symm_apply _

private theorem expand_iter {A B : Type} (f : A → SmallWeak (B ⊕ A)) (a : A) :
    expand (iter f a) = iter (fun x => expand (f x)) a :=
  expand.apply_symm_apply _

private theorem smallLawfulMonad : LawfulMonad SmallWeak := LawfulMonad.mk' SmallWeak
  (fun x => expand.injective (by change expand (x >>= fun a => pure a) = expand x; simp))
  (fun a f => expand.injective (by simp))
  (fun x f g => expand.injective (by simp [bind_assoc]))

attribute [local instance] smallLawfulMonad

private noncomputable def embedding : Embedding SmallWeak Weak where
  map := expand
  injective := fun h => expand.injective h
  map_pure := expand_pure
  map_bind := expand_bind
  map_iter := expand_iter

private theorem smallLawfulElgot : LawfulElgotMonad SmallWeak := embedding.lawful

attribute [local instance] smallLawfulElgot

private noncomputable def smallInterpretation : Check.Refinement.Ordered.Source.Interpretation SmallWeak where
  request op q := expand.symm (interpretation.request op q)
  raw op v := expand.symm (interpretation.raw op v)
  badTerm := expand.symm interpretation.badTerm
  badRegion := expand.symm interpretation.badRegion
  compatible op q := by
    apply expand.injective
    simpa only [expand_bind, expand_pure, expand.apply_symm_apply, Function.comp_def] using
      interpretation.compatible op q

private theorem expand_evaluate (r : Region Instr) (q : Bool) :
    expand (smallInterpretation.evaluate r q) = runLiteral r q := by
  change embedding.map (smallInterpretation.evaluate r q) = runLiteral r q
  rw [Check.Refinement.Ordered.Source.Interpretation.evaluate, Semantics.Erasure.region_embedding]
  change Semantics.Erasure.region
    (expand (expand.symm interpretation.badTerm))
    (expand (expand.symm interpretation.badRegion))
    (fun op v => expand (expand.symm (interpretation.raw op v)))
    (Semantics.extend (fun _ => .unit) (encodeBit (bit q))) r = _
  simp only [expand.apply_symm_apply]
  exact Semantics.Erasure.region_tree interpretation.raw _ _

variable {K m : Nat}

/-- Apply the existing ordered compiler square in the small copy of the
same weak tree monad, then read both erased regions in the native runner. -/
theorem compile_runLiteral_proof (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    runLiteral (t.enter i) q = runLiteral (Outline.compile t i).enter q := by
  let c := Outline.compile t i
  have compiled := Check.Refinement.Ordered.Source.compile_evaluate smallInterpretation t i q
  have entered : smallInterpretation.evaluate c.enter q =
      Check.Refinement.Ordered.denote smallInterpretation.request c.table (c.select q) :=
    Check.Refinement.Ordered.denote_eq_erased smallInterpretation.request smallInterpretation.raw
      smallInterpretation.badTerm smallInterpretation.badRegion smallInterpretation.compatible
      c.table c.select q
  exact (expand_evaluate (t.enter i) q).symm.trans
    ((congrArg expand (compiled.trans entered.symm)).trans (expand_evaluate c.enter q))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source
