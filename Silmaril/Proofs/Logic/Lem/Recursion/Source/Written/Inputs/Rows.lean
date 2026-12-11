module

public import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Inputs.Stored

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Proofs
open Core Elaboration Development Curried
variable {w : World} {s : Scope} {b : Binding} {ps pre : List String} {a t : Ty ps.length}
  {v : Elaboration.Frame} {d : Dispatch w ps t} {T : @Model w.types (Spine.decl t)}
  {pub : Publication} (h : Rule w s b pub v pre d T)

include h in
theorem designated : RealizedRows v s b pre d (runtime w) ⟨v.types, v.runtime⟩ := by
  let _ := w.types
  obtain ⟨_, c, key, hv⟩ := h.named
  refine ⟨c, T, key, hv, fun hd hl _ q r => ?_⟩
  have law := h.valid ⟨hd, hl⟩ r.checked
  exact ⟨law, fun m ok => (r.equation_iff q w.runtime hd hl m ok T).mpr law⟩

private theorem ctorLaws (o : Spine.Ordered.Template w.frame s b ps a t)
    (M : Interpretation w.frag) (ok : Constructors w M) :
    letI := M.types; o.Laws M.terms := by
  cases o with
  | whole | fallback | pair | matrix | boundary | guarded | qualified => trivial
  | nested _ _ _ c => exact ok c.op

include h in
theorem recompute (f : Hom w.frag v.frag) (N : Interpretation v.frag)
    (add : Added w v f (s.key (Source.name b))) (ok : Saved v (s.key (Source.name b)) N) :
    RealizedRows v s b pre d (N.reduct f) N := by
  cases h with
  | list o u _ imp =>
    let _ := N.types
    let M := N.terms.reduct f
    let fresh := (Elaboration.define u).model M
    have eq := definition u N f add ok
    refine ⟨.inr .fresh, fresh, ite_eq_left rfl, fun δ => heq_of_eq (congrFun eq δ), ?_⟩
    intro hd hl _ q r
    have law := (list_iff o M fresh).mpr ((o.valid_iff _).mp ((imp _ _ hd hl fresh).mpr rfl))
    exact ⟨law, fun m hm => (r.equation_iff q M hd hl m hm fresh).mpr law⟩
  | ordered o u _ imp =>
    let _ := N.types
    let M := N.terms.reduct f
    let fresh := (Elaboration.define u).model M
    have eq := definition u N f add ok
    refine ⟨.inr .fresh, fresh, ite_eq_left rfl, fun δ => heq_of_eq (congrFun eq δ), ?_⟩
    intro hd hl hc q r
    have law := (ordered_iff M o.code (ordered_premises o.code ▸ r.checked) fresh).mpr
      ((o.code.solution_iff u imp _ hd hl (ctorLaws _ _ hc) fresh).mpr rfl)
    exact ⟨law, fun m hm => (r.equation_iff q M hd hl m hm fresh).mpr law⟩
  | natural | signed | accumulator | iteration =>
    cases add.2.1.symm.trans (no_batch _ _ add.1)

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Proofs
