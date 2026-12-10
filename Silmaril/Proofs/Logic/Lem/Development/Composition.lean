module

public import Silmaril.Logic.Lem.Development.Examples.Composition.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

public section

namespace Silmaril.Logic.Lem.Development.Examples.Composition.Proofs

open Core Shallow

-- Specialization constructed a function on Fin 1. Identify its one argument.
private def slot := (ToHOL.binding residual.body).refs[0]'(by
  have h : (ToHOL.binding residual.body).refs.length = 2 := by lem_rfl
  rw [h]; decide)

private theorem slots : (ToHOL.binding residual.body).refs = [slot, slot] := by lem_rfl
private theorem shape : slot.scheme = (@cond 0).scheme := by lem_rfl
private def arg (i : Fin 1) : Ty residual.params := slot.args (Fin.cast (congrArg Scheme.arity shape).symm i)
private theorem sym : slot = ⟨_, start.data _ .cond, arg⟩ := by lem_rfl
private theorem arg0 : arg 0 = .bool := by lem_rfl

theorem refs : (ToHOL.binding residual.body).refs = [cond, cond] := by
  have ea : arg = fun _ => .bool := funext fun i => (congrArg arg (Fin.eq_zero i)).trans arg0
  rw [slots, sym, ea]; rfl

theorem atoms : (ToHOL.layout residual.body).types = [] := by lem_rfl

attribute [local irreducible] residual Shallow.Examples.project

private def interp (N : Interpretation start.frag) (ε : TyEnv residual.params) :
    ToHOL.AtomEquiv start.types (ToHOL.layout residual.body) ε ((ToHOL.binding residual.body).model N.terms ε) :=
  fun _ h => False.elim (by rw [atoms] at h; cases h)

theorem represents (N : Interpretation start.frag) (h : N ∈ imported.admitted) :
    CoversInstances residual (runtime start) N := by
  intro ε
  let b := ToHOL.binding residual.body
  refine ⟨ε, ⟨ToHOL.Representation.ofAtoms b _ (interp N ε) ?_⟩⟩
  intro ρ k r hr
  have eq : r = cond := by
    have hm : r ∈ (ToHOL.binding residual.body).refs := List.mem_of_getElem? hr
    simpa only [refs, List.mem_cons, List.not_mem_nil, or_false, or_self] using hm
  subst r
  have hc := b.eval_global N.terms ε ρ hr
  let _ := N.types
  have hv : cond.eval N.terms ε = (fun (b x y : Bool) => if b then x else y) := h.1
  erw [hv] at hc
  exact hc

end Silmaril.Logic.Lem.Development.Examples.Composition.Proofs
