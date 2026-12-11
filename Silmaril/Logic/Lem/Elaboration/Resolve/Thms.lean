module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Defs
public import Silmaril.Logic.Lem.Inference.Thms
import Silmaril.Proofs.Logic.Lem.Elaboration.Resolve

/-! # Source lowering at every instance of a resolved expression -/

public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

variable {w : World} {ns : Namespace} {ps ls : List String} {e : Surface.ExprNode}
variable {Γ : Ctx ps.length ls.length} {u : Inference.Expr w.frag ls.length} {a : Ty ps.length}

/-- Source type formation uses the same right fold as the pattern resolver.
This concerns Core representation and leaves the original grouping intact. -/
theorem TypeIn.tuple_iff (s : Surface.Span) (x last : Surface.Ty) (xs : List Surface.Ty) :
    TypeIn ns ps (.tuple ((x :: xs) ++ [last])) a ↔
      TypeIn ns ps ((x :: xs).foldr (fun t v => ⟨s, .tuple [t, v]⟩) last).val a :=
  Proofs.type_tuple s x last xs

/-- Both nodes resolve to the same intrinsic expression, including the
order and canonical symbols of every component. -/
theorem Resolved.tuple_iff (s : Surface.Span) (x last : Surface.Expr) (xs : List Surface.Expr) :
    Resolved w ns ls (.tuple ((x :: xs) ++ [last])) u ↔
      Resolved w ns ls ((x :: xs).foldr (fun t v => ⟨s, .tuple [t, v]⟩) last).val u :=
  Proofs.resolved_tuple s x last xs

/-- Dropping reservations for type inference cannot change any resolved
symbol. This says nothing about the executable chosen by a hook. -/
theorem Resolved.of_signatures (h : Resolved w.signatures ns ls e u) : Resolved w ns ls e u :=
  Proofs.registered h

/-- Recovery holds for any well-typed elaboration of this resolved source,
independently of the choice of search procedure. -/
theorem Resolved.lowers (h : Resolved w ns ls e u) {l}
    (typed : HasType w.frag Γ l a) (eq : Inference.forget l = u) : Lowers w ns ps ls Γ e a l :=
  Proofs.recover h typed eq

theorem Resolved.checked (h : Resolved w ns ls e u) {t : Term w.frag Γ a}
    (ok : Inference.check Γ u a = some t) :
    Lowers w ns ps ls Γ e a t.erase ∧ Inference.Unambiguous Γ u a := by
  obtain ⟨eq, unique⟩ := (Inference.check_eq_some_iff t).mp ok
  exact ⟨h.lowers t.erase_typed eq, unique⟩

theorem Resolved.principal {u decl} (h : Resolved w ns [] e u)
    (ok : Inference.generalize u = some decl) : Principal w ns e decl.1 decl.2 := by
  simp only [Principal, Inference.generalize_forget ok]
  exact ⟨h, fun _ a => ⟨Inference.generalize_principal ok a, Inference.generalize_unambiguous ok a⟩⟩

theorem Principal.instance_iff {s b} (h : Principal w ns e s b) (a : Ty ps.length) :
    (∃ t : Term w.frag Fin.elim0 a, Inference.forget t.erase = Inference.forget b.erase ∧
      Lowers w ns ps [] Fin.elim0 e a t.erase) ↔ ∃ args, s.body.subst args = a := by
  rw [← (h.2 _ a).1]
  exact ⟨fun ⟨t, eq, _⟩ => ⟨t, eq⟩, fun ⟨t, eq⟩ => ⟨t, eq, h.1.lowers t.erase_typed eq⟩⟩

end Silmaril.Logic.Lem.Elaboration
