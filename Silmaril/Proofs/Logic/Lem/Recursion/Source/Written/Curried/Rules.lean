module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Scope

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
open Core
open Elaboration (World Scope)
variable {w : World} {s : Scope} {b : Source.Binding}
  {ps pre : List String} {a t : Ty ps.length} {d : Dispatch w ps t}
  {T : @Model w.types (Spine.decl t)} {pub : Elaboration.Publication}
  {v : Elaboration.Frame} (h : Rule w s b pub v pre d T)

private theorem note (k : Spine.Ordered.Template w.frame s b ps a t) :
    k.note?.toList.length = (dictionaries k).length := by cases k <;> rfl

include h in
theorem signature : signatureAt v (s.key (Source.name b)) = some ⟨ps.length, t⟩ ∧
    v.notes.length = pre.length + w.notes.length := by
  cases h with
  | list o u =>
    exact ⟨congrArg (Option.map Sigma.fst) (ite_eq_left rfl), (Nat.zero_add _).symm⟩
  | ordered o u =>
    refine ⟨congrArg (Option.map Sigma.fst) (ite_eq_left rfl), ?_⟩
    exact (List.length_append ..).trans (congrArg (· + w.notes.length) (note o.code))
  | natural o | signed o | accumulator o | iteration o =>
    constructor
    · simp only [signatureAt, NatMatch.Plan.output, Iteration.Plan.output, batch, World.frame, World.batch,
        NatMatch.Plan.names, Signed.Plan.names, Iteration.Plan.names, ↓reduceIte, Option.map_some]
      rfl
    · first | exact (Nat.zero_add _).symm | exact (Nat.add_comm w.notes.length 1)

include h in
theorem named : v.types = w.types ∧ ∃ c : v.frag.Const ⟨ps.length, t⟩,
    v.lookup (s.key (Source.name b)) = some ⟨_, c⟩ ∧ ∀ δ, HEq (v.runtime _ c δ) (T _ .fresh δ) := by
  cases h with
  | list | ordered => exact ⟨rfl, .inr .fresh, ite_eq_left rfl, fun _ => HEq.rfl⟩
  | natural | signed | accumulator | iteration =>
    refine ⟨rfl, .inr .fresh, ?_, fun _ => HEq.rfl⟩
    simp only [NatMatch.Plan.output, Iteration.Plan.output, batch, World.frame, World.batch,
      NatMatch.Plan.names, Signed.Plan.names, Iteration.Plan.names, ↓reduceIte]
    rfl

include h in
theorem parameters (ok : readable w.frame v s b) : Nonempty (Parameters (ps := ps) b pre t) := by
  obtain ⟨sig, n⟩ := signature h
  unfold readable at ok
  rw [sig, n] at ok
  cases he : formals? b with
  | none => simp [he] at ok
  | some xs =>
    have src : ∃ f pats, b.head = .function f pats ∧ pats.mapM Spine.binder = some xs := by
      unfold formals? at he
      split at he
      · exact ⟨_, _, ‹_›, he⟩
      · cases he
    rw [he] at ok
    have pair := Bool.and_eq_true_iff.mp ok
    have plen : pre.length + w.notes.length - w.frame.notes.length + xs.length = (pre ++ xs).length := by
      change pre.length + w.notes.length - w.notes.length + xs.length = _
      simp
    exact ⟨xs, src, of_decide_eq_true pair.1, plen ▸ Option.get _ pair.2⟩

include h in
theorem valid (std : Standard w.frame) (checked : ∀ c ∈ d.premises s, c.Lowered (w := w)) :
    letI := w.types; d.Equations w.runtime T := by
  let _ := w.types
  cases h with
  | list o u _ imp =>
    exact (list_iff o _ _).mpr ((o.valid_iff _).mp ((imp _ _ std.1 std.2 _).mpr rfl))
  | ordered o u _ imp =>
    rw [ordered_premises] at checked
    exact (Curried.ordered_iff _ _ checked _).mpr
      ((o.code.solution_iff u imp _ std.1 std.2 o.code.runtime_laws _).mpr rfl)
  | natural o p ok => exact (Curried.natural_iff _ _ _).mpr ((p.valid_iff ok _).mpr rfl)
  | signed o h p ok => exact (Curried.indexed_iff _ _ _).mpr ((p.valid_iff ok _).mpr rfl)
  | accumulator o e r ok =>
    exact (Curried.indexed_iff _ _ _).mpr ((Ranked.Accumulator.valid_iff _ _ r ok _).mpr rfl)
  | iteration o p q ok => exact (Curried.iterate_iff _ _ _).mpr (p.valid _ _ q (ok.validates _ std.1))

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
