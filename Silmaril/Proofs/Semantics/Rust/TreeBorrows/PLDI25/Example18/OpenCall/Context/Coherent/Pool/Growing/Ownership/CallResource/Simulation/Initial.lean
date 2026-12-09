module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

private theorem empty_relation {scalar : OpenCall.ScalarRel} :
    StateRel scalar (heapletProjection Sparse.empty.blocks.layout ∅ ∅)
      (callProjection Sparse.empty.blocks.layout ∅) Sparse.empty Sparse.empty := by
  refine ⟨fun _ => rfl, fun _ => trivial, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro loc present
    cases present
  · intro c payload found
    simp [callProjection, Iris.Std.get?_empty] at found
  · intro c d p q tag l r found
    simp [callProjection, Iris.Std.get?_empty] at found

private theorem empty_calls : CallResource.Interprets ∅ Sparse.empty := by
  constructor <;> intros <;> simp_all [Iris.Std.get?_empty]

private theorem empty_views : TagView.Mixed.Interpretation ∅ ∅ ∅ Sparse.empty Sparse.empty := by
  have projects : TagView.Mixed.Projects ∅ ∅ Sparse.empty := by
    constructor <;> intros <;> simp_all [Iris.Std.get?_empty]
  refine ⟨?_, projects, projects, fun _ _ => rfl⟩
  intro tag kind found
  simp [Iris.Std.get?_empty] at found

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
local bi (IProp GF)

/-- Allocate the four authorities and interpret the actual empty physical states. -/
theorem init_empty (scalar : OpenCall.ScalarRel) :
    ⊢ |==> ∃ names : Names,
      World (GF := GF) names scalar ∅ ∅ ∅ ∅ Sparse.empty Sparse.empty := by
  have emptyCall : ⊢ |==> ∃ name, CallResource.Authority (GF := GF) name (∅ : CallResource.Table) :=
    ghost_map_alloc_empty
  have emptyTag : ⊢ |==> ∃ name, TagView.Authority (GF := GF) name (∅ : TagView.Table) :=
    ghost_map_alloc_empty
  have emptyHeap : ⊢ |==> ∃ name, ghost_map_auth (GF := GF) name (.own 1) (∅ : HeapView.Map) :=
    ghost_map_alloc_empty
  imod emptyCall with ⟨%callName, callAuth⟩
  imod emptyTag with ⟨%tagName, tagAuth⟩
  imod emptyHeap with ⟨%targetName, targetAuth⟩
  imod emptyHeap with ⟨%sourceName, sourceAuth⟩
  imodintro
  iexists ⟨callName, tagName, targetName, sourceName⟩
  iunfold World
  iunfold CallResource.World
  iunfold TagView.Mixed.Views
  iframe callAuth tagAuth targetAuth sourceAuth
  isplitr []
  · exact pure_intro empty_relation
  isplitr []
  · exact pure_intro ⟨empty_calls, empty_calls⟩
  · exact pure_intro empty_views


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
