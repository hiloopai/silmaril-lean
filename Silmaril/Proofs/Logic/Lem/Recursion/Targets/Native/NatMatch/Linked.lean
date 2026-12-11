module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Examples
public import Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Source
import all Silmaril.Logic.Lem.Recursion.NatMatch.Examples
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Init.Data.Repr

namespace Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
open Core Examples
open scoped Shallow
set_option maxRecDepth 40000

private theorem governed (t : Surface.Target) (ts : Surface.Targets) (b : Source.Binding) :
    Source.Governed (Power.policy t) (.value (.recursive ts [b])) := by
  constructor
  · intro w s span p v rule
    rcases rule with (h | h) | (h | h)
    · cases h with | symbol h => cases h
    · exact h
    · cases h with
      | mk _ _ _ _ inst => cases inst <;> contradiction
    · cases h.2 with
      | symbol _ => cases ‹Library.Adapter.Origin ..› <;> contradiction
  · intro w s span p v cs rule
    rcases rule with (h | h) | (h | h)
    · contradiction
    · exact h
    · cases h with
      | mk _ _ _ _ inst => cases inst <;> contradiction
    · contradiction

private abbrev key := ["Num", "gen_pow_aux"]

private def found : Elaboration.Job → Bool
  | .install s ⟨_, .value (.recursive _ [b])⟩ _ =>
    decide (s.key (Source.name b) = key ∧ s.pending.lookup (Source.name b) = some ⟨["a"], Kind.square.type⟩)
  | _ => false

private theorem occurrence (isa : Bool) : (Power.project isa).development.files.jobs.any found := by
  cases isa <;> lem_rfl

private theorem canonical (isa : Bool) : (Power.symbol isa).key = key := by cases isa <;> lem_rfl

attribute [local irreducible] Power.project Power.symbol
private theorem atPower (isa : Bool) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (ts : Surface.Targets)
      (b : Source.Binding) (pub : Elaboration.Publication) (w : Elaboration.World),
      Elaboration.Job.install s ⟨span, .value (.recursive ts [b])⟩ pub ∈ (Power.project isa).development.files.jobs ∧
      s.key (Source.name b) = key ∧ w.rules = some (Power.policy (Examples.target isa)) ∧
      NativeAt w s b .square (Power.project isa).development.world.frame := by
  obtain ⟨job, hj, hs⟩ := List.any_eq_true.mp (occurrence isa)
  unfold found at hs
  split at hs
  · rename_i s span ts b pub
    obtain ⟨hk, spec⟩ := of_decide_eq_true hs
    obtain ⟨w, hr, hat⟩ := installed (Power.project isa).development (governed _ ts b) hj spec
    exact ⟨s, span, ts, b, pub, w, hj, hk, hr, hat⟩
  · contradiction

public theorem power (isa : Bool) :
    ∃ (s : Elaboration.Scope) (ts : Surface.Targets) (b : Source.Binding) (w : Elaboration.World)
      (o : Origin w s b) (h : o.kind = Kind.square),
      letI := w.types
      let e : Arms w.frag .square := h ▸ o.arms
      Elaboration.InSources (Power.project isa).inputs s.path (.value (.recursive ts [b])) ∧
      s.key (Source.name b) = ["Num", "gen_pow_aux"] ∧ w.rules = some (Power.policy (Examples.target isa)) ∧
      ∀ δ, Native.Determines (e.operator w.data) (w.runtime.sum Pattern.Primitives.model) δ (Power.value isa δ) := by
  obtain ⟨s, span, ts, b, pub, w, mem, name, rules, h⟩ := atPower isa
  obtain ⟨o, hk, _, _, values⟩ := h.shallow (Power.symbol isa) ((canonical isa).trans name.symm)
  refine ⟨s, ts, b, w, o, hk, ((Power.project isa).development.install_origin mem).1, name, rules, ?_⟩
  intro δ
  obtain ⟨hv, hu⟩ := values δ
  rw [← eq_of_heq hv] at hu
  exact hu

end Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
