module

public import Silmaril.Logic.Lem.Recursion.Iteration.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Iteration.Loops

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Loop
variable {α : Type} (L : Loop α) {x y z : α}

theorem unique (p : L.Trace x y) (q : L.Trace x z) : y = z :=
  Proofs.unique L p q

theorem trace_iff : L.Trace x y ↔ ∃ n, L.bounded n x = y ∧ L.stop y = true :=
  Proofs.trace_iff L

theorem domain_iff : L.Domain x ↔ Acc L.Follows x :=
  Proofs.domain_iff L

theorem mem_graph : y ∈ L.graph x ↔ L.Trace x y :=
  Proofs.mem_graph L

theorem guarded_iff (g : α → α) : (∀ x, L.Domain x → L.Step g x) ↔ L.Completes g :=
  Proofs.guarded_iff L g

theorem solves_iff (g : α → α) :
    L.Solves g ↔ L.Completes g ∧ ∀ x, ¬L.Domain x → g x = g (L.next x) :=
  Proofs.solves_iff L g

theorem completes (q : ForallNat) (outside : α → α) : L.Completes (L.complete q outside) :=
  Proofs.completes L q outside

theorem complete_outside (q : ForallNat) (outside : α → α) (hx : ¬L.Domain x) :
    L.complete q outside x = outside x :=
  Proofs.complete_outside L q outside hx

theorem uniform (q : ForallNat) (v : α) : L.Solves (L.complete q (fun _ => v)) :=
  Proofs.uniform L q v

theorem returns_seed_iff {g : α → α} (ok : L.Completes g) (h : L.Domain x) :
    g x = x ↔ L.stop x = true := by
  obtain ⟨y, t⟩ := h
  obtain ⟨_, _, done⟩ := L.trace_iff.mp t
  exact ⟨fun e => ((ok x y t).symm.trans e) ▸ done, fun k => ok x x (.done k)⟩

theorem total_iff (q : ForallNat) (v : α) (wf : WellFounded L.Follows) (g : α → α) :
    L.Solves g ↔ g = L.complete q (fun _ => v) :=
  Proofs.total_iff L q v wf g

end Silmaril.Logic.Lem.Recursion.Iteration.Loop
