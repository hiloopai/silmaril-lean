module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Written

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Written.Proofs
open Core Elaboration Reconstruction
open Recursion.Clauses.Written (designated)
open Source.Written (decl)
open Unfold.Written.Local (Owns)
variable {w v : World} {t : Surface.Target} {s : Scope} {bs : List Source.Binding}
  {span : Surface.Span} {ts : Surface.Targets} {pub : Publication}

theorem covered (o : Origin w s t bs) {b} (h : b ∈ bs) : Nonempty (At o b) := by
  have named : Source.name b ∈ names bs := List.mem_eraseDups.mpr (List.mem_map_of_mem h)
  obtain ⟨i, hi⟩ := List.get_of_mem named
  have mem : b ∈ clauses bs ((names bs).get i) := List.mem_filter.mpr ⟨h, beq_iff_eq.mpr hi.symm⟩
  have which : b = (o.pair i).z ∨ b = (o.pair i).c := by
    rcases (o.pair i).order with lead | lead <;> rw [lead] at mem <;> simpa [or_comm] using mem
  rcases which with rfl | rfl
  · exact ⟨.base i⟩
  · exact ⟨.step i⟩

theorem describes (g : Reading t w v s bs) : g.Describes (Development.runtime v) := by
  let _ := g.before.types
  have move {x y : Elaboration.Frame} (eq : x = y) : HEq x.runtime y.runtime := by cases eq; rfl
  have out : HEq v.runtime (g.before.runtime.sum (g.group.code.model g.before.runtime)) := move g.output
  intro Y
  have h := designated (s := s) g.group.lex g.group.ps
  have eq := g.group.unique h Y
  have same : Y = g.group.code.model g.before.runtime ↔ HEq v.runtime (g.before.runtime.sum Y) := by
    refine ⟨fun e => e.symm ▸ out, fun e => ?_⟩
    exact congrArg (Model.reduct Hom.right) (eq_of_heq (e.symm.trans out))
  exact ⟨eq.trans same, (g.group.targets_iff h Y).trans (eq.trans same)⟩

theorem recovery (law : (rules t).declaration w.frame s (Source.Written.decl span ts bs) pub v.frame) :
    selected t ts ∧ pub = {values := names bs} ∧ Nonempty (Reading t w v s bs) := by
  obtain ⟨sel, eq, u, o, Y, prior, out, valid⟩ := law
  let _ := u.types
  have same := (o.unique (designated o.lex _) Y).mp valid
  subst Y
  exact ⟨sel, eq, ⟨⟨u, prior, o, out, fun i => Classical.choice (covered o (bs.get_mem i))⟩⟩⟩

/-- Invert a containing policy at this job only. The ordinary
simultaneous rule requires every head to be unary. -/
theorem authorized {r : Elaboration.Rules} {e : t = r.target}
    (on : w.rules = some ((rules t).union r e)) (many : multiple bs)
    (other : Owns r w.frame s (Source.Written.decl span ts bs) pub v.frame)
    (absent : ∀ n ∈ pub.values, (v.frame.bodyAt (s.key n)).isNone)
    (auth : Authorized w v s (Source.Written.decl span ts bs) pub) :
    (rules t).declaration w.frame s (Source.Written.decl span ts bs) pub v.frame := by
  by_contra bad
  have us : Owns (rules t) w.frame s (Source.Written.decl span ts bs) pub v.frame :=
    ⟨fun a => (bad a).elim, fun _ h => h.elim⟩
  have only := us.union other e
  match bs with
  | [] | [_] => simp [multiple] at many
  | a :: b :: rest =>
    have h := Unfold.Written.Local.interpreted on only absent auth
    obtain ⟨_, _, _, _, _, _, shape, _, _, _, rows, _⟩ := h
    cases shape
    obtain ⟨src, mem, hit⟩ := List.any_eq_true.mp many.2
    obtain ⟨j⟩ := Source.Written.jobs rows mem
    obtain ⟨x, p, unary⟩ := j.rhs.unary
    simp [curried, unary] at hit

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Written.Proofs
