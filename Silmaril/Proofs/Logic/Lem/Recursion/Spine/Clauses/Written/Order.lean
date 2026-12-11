module

public import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Defs

/-! # The original position of the nil clause -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Proofs
open Core Elaboration Reconstruction Reconstruction.Expression
open Recursion.Clauses.Written (Lexicon Entry Entries)
variable {ps : List String} {w v : World} {s : Scope} {t : Surface.Target} {e : Extension w v}
    {bs : List Source.Binding} {b : Source.Binding} {ix : Nat} {loc : Surface.Span} {ts : Surface.Targets}

theorem order (h : Input bs b) (cnt : 2 ≤ bs.length) (d : Split s.visible b ix) : ∃ k, Order d bs k := by
  match bs with
  | [] | [_] => simp at cnt
  | _ :: _ :: _ =>
    obtain ⟨pos, fn, x, ps, names, rs, _, rows, rfl⟩ := h
    obtain ⟨_, _, z, pre, post, eq, cons, _, _, nil, _⟩ := d.shape
    have whole := (Surface.ExprNode.cases.inj eq).2
    exact ⟨pre.length, z, pre, post, rfl, cons, nil, x.val, names, whole ▸ rows⟩

theorem bodies (g : Reading t e s bs) {k} (h : Order g.origin.split bs k) :
    (g.bodies k).map Sigma.fst = Whole.operands (Source.Written.decl loc ts bs).val := by
  obtain ⟨z, pre, post, rfl, eq, _, tl, names, rows⟩ := h
  let cs : List (Entry w s (g.lex.forms s g.origin.sig.params)) :=
    List.ofFn fun i => ⟨_, (g.arm i).body⟩
  have fields : cs.map Sigma.fst = (pre ++ post).map Prod.snd := by
    rw [← eq, List.map_map]
    simp only [cs, List.map_ofFn]
    conv => rhs; rw [← List.ofFn_get g.origin.split.rows, List.map_ofFn]
    rfl
  change (cs.take pre.length ++ ⟨_, g.base.body⟩ :: cs.drop pre.length).map Sigma.fst = bs.map Surface.Binding.body
  rw [rows.bodies, List.map_append, List.map_cons, List.map_take, List.map_drop, fields]
  simp

theorem bodies_meet (g : Reading t e s bs) (k : Nat) :
    ∀ u ∈ g.bodies k, u.2.tree.Meets (g.lex.code s g.origin.sig.params) (g.lex.ready s g.origin.sig.params) := by
  let cs : List (Entry w s (g.lex.forms s g.origin.sig.params)) := List.ofFn fun i => ⟨_, (g.arm i).body⟩
  intro u hu
  have arms (h : u ∈ cs) : u.2.tree.Meets (g.lex.code s g.origin.sig.params) (g.lex.ready s g.origin.sig.params) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (g.arm i).ready
  rcases List.mem_append.mp hu with h | h
  · exact arms (List.mem_of_mem_take h)
  rcases List.mem_cons.mp h with rfl | h
  · exact g.base.ready
  · exact arms (List.mem_of_mem_drop h)

end Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Proofs
