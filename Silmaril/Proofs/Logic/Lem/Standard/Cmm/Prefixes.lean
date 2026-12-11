module

public import Silmaril.Proofs.Logic.Lem.Standard.Cmm.Meaning
public import Silmaril.Logic.Lem.Standard.Cmm.Prefixes
import Silmaril.Logic.Lem.Sugar.Sets.Thms
import Silmaril.Logic.Lem.Sugar.Operators.Thms

public section
namespace Silmaril.Logic.Lem.Standard.Cmm.Proofs
open Core Elaboration Directives.Cmm
open Library.Collections.Client

variable {w : World} (i : Inputs w.frame) (m : Schemas.Symbol w .member)
    (δ : TyEnv 1) (ρ : @Env _ _ w.types δ (ctx.push elt))
    (h : Library.Collections.Carriers w.types) (hm : Library.Collections.Realized .member (Schemas.member h) w.frame)

include hm in
private theorem predecessors_eq :
    letI := w.types
    h.elts δ elt ((predecessors i m).eval w.runtime δ ρ) = {x | h.pred δ pair (ρ 2) (x, ρ 0) = true} := by
  let _ := w.types
  ext x
  unfold predecessors
  simp only [Term.eval]
  erw [i.sets.write_eq]
  change h.pred δ elt ((h.pred δ elt).symm _) x = true ↔ _
  erw [Equiv.apply_symm_apply, Sugar.eval_union]
  simp only [Sugar.Domain.mem, true_and, Term.eval]
  refine (exists_congr (q := fun y => y = x ∧ h.pred δ pair (ρ 2) (y, ρ 0) = true) fun y => ?_).trans ?_
  · erw [Sugar.eval_branch i.lib, ite_eq_left rfl, Sugar.eval_branch i.lib, edge_eval i _ _ h m hm]
    by_cases e : h.pred δ pair (ρ 2) (y, ρ 0) = true
    · erw [ite_eq_left e, Sugar.eval_setLiteral, one, and_iff_left e]
      rfl
    · erw [ite_eq_right e, Sugar.eval_setLiteral]
      exact iff_of_false (fun ⟨_, hn, _⟩ => List.not_mem_nil hn) (fun hv => e hv.2)
  · exact exists_eq_left

theorem prefixes {D : TypeModel} (c : Prefixes w) {v : Library.Collections.Carriers D}
    (mem : Library.Collections.Realized .member (Schemas.member v) w.frame)
    (fin : Library.Collections.Realized .finite v.finite w.frame)
    (b : Bool) (q : @Val _ w.types δ eqDict) (s : Pred δ) (r : Edges δ) :
    c.fn.value δ b q ((members c.inputs.sets.realizes δ pair).symm r)
      ((members c.inputs.sets.realizes δ elt).symm s) = true ↔ FinitePrefixes r s := by
  have hd : w.types = D := mem.choose
  subst D
  let _ := w.types
  rw [← c.eqn]
  simp only [prefixesBody, Term.value, Term.eval]
  erw [every_eval c.inputs _ _ v]
  refine forall_congr' fun y => imp_congr ?_ ?_
  · change v.pred δ elt ((v.pred δ elt).symm s) y = true ↔ _
    erw [Equiv.apply_symm_apply]
  · simp only [Term.eval]
    erw [inst_eval c.finite, symbol_value _ fin]
    change v.finite δ ((predecessors c.inputs c.member).eval w.runtime δ _) = true ↔ _
    erw [v.finite_iff, predecessors_eq _ _ _ _ v mem]
    change Set.Finite {x | v.pred δ pair ((v.pred δ pair).symm r) (x,y) = true} ↔ _
    erw [Equiv.apply_symm_apply]; rfl

end Silmaril.Logic.Lem.Standard.Cmm.Proofs
