module

public import Silmaril.Machine.DriverBag.Inlining.Defs
import Silmaril.Proofs.Machine.DriverBag.Inlining.Splice

namespace Silmaril.Machine.DriverBag.Inlining.Proofs

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Site A World Event : Type} [DecidableEq Site] {Actions Base : Signature.{0, 0}}
variable {bind : Bindings Site Actions Base} {env : Behavior Base World Event}
variable {selected : Finset Site}

private theorem hide_append (front back : List (TraceEvent Site Actions Event)) :
    TraceEvent.hide selected (front ++ back) =
      TraceEvent.hide selected front ++ TraceEvent.hide selected back :=
  List.filter_append front back

private theorem hide_effects (ordinary : List Event) :
    TraceEvent.hide selected (ordinary.map Sum.inl : List (TraceEvent Site Actions Event)) =
      ordinary.map Sum.inl := by
  induction ordinary with
  | nil => rfl
  | cons e rest ih =>
    change Sum.inl e :: TraceEvent.hide selected (rest.map Sum.inl) = Sum.inl e :: rest.map Sum.inl
    rw [ih]

private theorem hide_body {body : DriverBag.Program Base A} {w log a final}
    (run : body.Runs (TraceEvent.effects (Site := Site) (Actions := Actions) env) w log a final) :
    TraceEvent.hide selected log = log := by
  induction run with
  | ret => rfl
  | call invoke _ ih =>
    obtain ⟨effects, _, rfl⟩ := invoke
    rw [hide_append, hide_effects, ih]

private theorem hide_wrapper {q : (Located Site Actions).Request} {reply w batch final}
    (run : (bind q).Runs (TraceEvent.effects env) w batch reply final) :
    TraceEvent.hide selected (batch ++ TraceEvent.marker q reply) =
      batch ++ Mark.hide selected TraceEvent.marker q reply := by
  rw [hide_append, hide_body run]
  by_cases h : q.1 ∈ selected <;> simp [TraceEvent.hide, TraceEvent.keep, TraceEvent.marker, Mark.hide, h]

private theorem hide_return {q : (Located Site Actions).Request} {w log reply final} :
    (bind.link (TraceEvent.effects env) (Mark.hide selected TraceEvent.marker)).returns q w log reply final ↔
      ∃ full, (bind.link (TraceEvent.effects env) TraceEvent.marker).returns q w full reply final ∧
        log = TraceEvent.hide selected full := by
  constructor
  · rintro ⟨batch, run, rfl⟩
    exact ⟨_, ⟨batch, run, rfl⟩, (hide_wrapper run).symm⟩
  · rintro ⟨_, ⟨batch, run, rfl⟩, rfl⟩
    exact ⟨batch, run, hide_wrapper run⟩

public theorem masked_runs {p : DriverBag.Program (Located Site Actions) A} {w log a final} :
    p.Runs (bind.link (TraceEvent.effects env) (Mark.hide selected TraceEvent.marker)) w log a final ↔
      ∃ full, p.Runs (bind.link (TraceEvent.effects env) TraceEvent.marker) w full a final ∧
        log = TraceEvent.hide selected full := by
  induction p generalizing w log a final with
  | ret =>
    constructor
    · intro run
      cases run
      exact ⟨[], .ret, rfl⟩
    · rintro ⟨_, run, rfl⟩
      cases run
      exact .ret
  | call q k ih =>
    rw [call_runs]
    constructor
    · rintro ⟨_, _, reply, mid, invoke, rest, rfl⟩
      obtain ⟨front, original, rfl⟩ := hide_return.mp invoke
      obtain ⟨tail, cont, rfl⟩ := (ih reply).mp rest
      exact ⟨front ++ tail, .call original cont, (hide_append front tail).symm⟩
    · rintro ⟨_, run, rfl⟩
      cases run with
      | call invoke rest =>
        exact ⟨_, _, _, _, hide_return.mpr ⟨_, invoke, rfl⟩,
          (ih _).mpr ⟨_, rest, rfl⟩, hide_append _ _⟩

public theorem keep_union (first second : Finset Site) (e : TraceEvent Site Actions Event) :
    TraceEvent.keep (first ∪ second) e = (TraceEvent.keep first e && TraceEvent.keep second e) := by
  cases e with
  | inl => rfl
  | inr r =>
    by_cases h₁ : r.1.1 ∈ first <;> by_cases h₂ : r.1.1 ∈ second <;>
      simp [TraceEvent.keep, Finset.mem_union, h₁, h₂]

public theorem keep_inter (first second : Finset Site) (e : TraceEvent Site Actions Event) :
    TraceEvent.keep (first ∩ second) e = (TraceEvent.keep first e || TraceEvent.keep second e) := by
  cases e with
  | inl => rfl
  | inr r =>
    by_cases h₁ : r.1.1 ∈ first <;> by_cases h₂ : r.1.1 ∈ second <;>
      simp [TraceEvent.keep, Finset.mem_inter, h₁, h₂]

-- Filtering twice preserves order and is equivalent to selecting the union of hidden sites.
public theorem hide_union (first second : Finset Site) (log : List (TraceEvent Site Actions Event)) :
    TraceEvent.hide (first ∪ second) log = TraceEvent.hide second (TraceEvent.hide first log) := by
  unfold TraceEvent.hide
  rw [List.filter_filter]
  apply congrArg (fun keep => List.filter keep log)
  funext e
  exact (keep_union first second e).trans (Bool.and_comm _ _)

end Silmaril.Machine.DriverBag.Inlining.Proofs
