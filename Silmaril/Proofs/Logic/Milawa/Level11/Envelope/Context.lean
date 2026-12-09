module

public import Silmaril.Logic.Milawa.Level11.Envelope.Defs
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms

public section

namespace Silmaril.Milawa.Level11.Envelope.Proofs

private theorem subset_of_all {α : Type} [DecidableEq α] {xs ys : List α}
    (h : xs.all (fun x => decide (x ∈ ys)) = true) : xs ⊆ ys :=
  fun _ hx => of_decide_eq_true (List.all_eq_true.mp h _ hx)

theorem checkContextIff (ctx : Context) : checkContext ctx = true ↔ SourceContext ctx := by
  simp only [checkContext, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨ax, th⟩, ar⟩ => ⟨ax, th, ar⟩, fun h => ⟨⟨h.hasAxiom, h.hasTheorem⟩, h.arities⟩⟩

theorem toLevel10 {ctx : Context} (ready : SourceContext ctx) : Level10.Wrapper.SourceContext ctx := by
  have ax : Level10.Wrapper.Source.axiomGates ⊆ Source.axiomGates := subset_of_all (by decide)
  have th : Level10.Wrapper.Source.theoremGates ⊆ Source.theoremGates := subset_of_all (by decide)
  refine ⟨fun f hf => ready.hasAxiom f (ax hf), fun f hf => ready.hasTheorem f (th hf), ?_⟩
  exact ⟨ready.arities ("NOT", 1) (by decide), ready.arities ("EQUAL", 2) (by decide),
    ready.arities ("IFF", 2) (by decide), ready.arities ("IF", 3) (by decide)⟩

theorem toDelta {ctx : Context} (ready : SourceContext ctx) : ContextDelta ctx :=
  ⟨ready.hasAxiom _ (by decide), ready.hasTheorem _ (by decide),
    fun entry h => ready.arities entry (List.mem_append_right _ h)⟩

theorem ofLevel10 {ctx : Context} (ready : Level10.Wrapper.SourceContext ctx)
    (delta : ContextDelta ctx) : SourceContext ctx := by
  have ax : Source.axiomGates ⊆ Source.consOfCarAndCdr :: Level10.Wrapper.Source.axiomGates :=
    subset_of_all (by decide)
  have th : Source.theoremGates ⊆ Source.fertilizeLemma :: Level10.Wrapper.Source.theoremGates :=
    subset_of_all (by decide)
  constructor
  · intro f hf
    rcases List.mem_cons.mp (ax hf) with rfl | prev
    · exact delta.consAxiom
    · exact ready.hasAxiom f prev
  · intro f hf
    rcases List.mem_cons.mp (th hf) with rfl | prev
    · exact delta.fertilizeTheorem
    · exact ready.hasTheorem f prev
  · intro entry h
    rcases List.mem_append.mp h with prev | added
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at prev
      rcases prev with rfl | rfl | rfl | rfl
      · exact ready.arities.ifArity
      · exact ready.arities.equalArity
      · exact ready.arities.iffArity
      · exact ready.arities.notArity
    · exact delta.arities entry added

theorem checkContextIffLevel10 (ctx : Context) : checkContext ctx = true ↔
    Level10.Wrapper.checkContext ctx = true ∧ ContextDelta ctx := by
  rw [checkContextIff, Level10.Wrapper.checkContext_iff]
  exact ⟨fun ready => ⟨toLevel10 ready, toDelta ready⟩, fun ⟨ready, delta⟩ => ofLevel10 ready delta⟩

theorem staticChecksIff (ctx : Context) (defs : List Definition) (worlds : List World) :
    staticChecks ctx defs worlds = true ↔
      SourceContext ctx ∧ DefinitionsOk ctx defs ∧ WorldsOk ctx worlds := by
  simp [staticChecks, checkContextIff, Level8.Wrapper.checkDefinitions_iff,
    Level9.Wrapper.worldsOk_iff, Bool.and_eq_true, and_assoc]

end Silmaril.Milawa.Level11.Envelope.Proofs
