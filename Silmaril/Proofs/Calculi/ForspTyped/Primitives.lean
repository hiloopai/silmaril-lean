module

public import Silmaril.Calculi.ForspTyped.Defs
import Silmaril.Proofs.Calculi.ForspTyped.Representation

/-! # Correctness of the stack signatures for the reference handler -/

namespace Silmaril.Calculi.ForspTyped.Proofs

open Forsp.Reference

variable {s t : Shape}

private def index : Op s t → Prim
  | .sub => .sub | .mul => .mul | .nand => .nand | .lsh => .lsh | .rsh => .rsh
  | .eq => .eq | .cons => .cons | .car => .car | .cdr => .cdr | .cswap => .cswap

private theorem base_lookup (op : Op s t) :
    op.name ∈ reserved ∧ op.name ≠ rules.quote ∧
      Forsp.lookup op.name env = some (.prim (index op)) := by
  cases op <;> simp only [Op.name] <;> exact ⟨by decide, by decide, rfl⟩

private theorem transforms (op : Op s t) {xs : s.Meaning} {vs : List Value}
    (hs : s.Rel xs vs) (e : List (String × Value)) (w : World) :
    ∃ vs' w', handler (index op) ⟨e, vs, w⟩ = (.next, ⟨e, vs', w'⟩) ∧
      Silent w w' ∧ t.Rel (op.denote xs) vs' := by
  cases op with
  | sub | mul | nand | lsh | rsh | eq =>
    obtain ⟨x, y, rest⟩ := xs
    obtain ⟨_, _, rfl, rfl, _, tail, rfl, rfl, hr⟩ := hs
    exact ⟨_, w, rfl, silent_refl w, _, tail, rfl, rfl, hr⟩
  | cons =>
    obtain ⟨x, y, rest⟩ := xs
    obtain ⟨l, _, rfl, hl, r, tail, rfl, hr, ht⟩ := hs
    exact ⟨_, _, rfl, silent_alloc w, _, tail, rfl, ⟨l, r, _, rfl, hl, hr⟩, ht⟩
  | car | cdr =>
    obtain ⟨⟨x, y⟩, rest⟩ := xs
    obtain ⟨_, tail, rfl, ⟨l, r, _, rfl, hl, hr⟩, ht⟩ := hs
    exact ⟨_, w, rfl, silent_refl w, _, tail, rfl, by assumption, ht⟩
  | cswap =>
    obtain ⟨flag, x, y, rest⟩ := xs
    obtain ⟨_, _, rfl, rfl, l, _, rfl, hl, r, tail, rfl, hr, ht⟩ := hs
    cases flag with
    | false => exact ⟨_, w, rfl, silent_refl w, l, _, rfl, hl, r, tail, rfl, hr, ht⟩
    | true => exact ⟨_, w, rfl, silent_refl w, r, _, rfl, hr, l, tail, rfl, hl, ht⟩

public theorem op_contract {Γ : Ctx} {ρ : Env Γ} {xs : s.Meaning} {st : State}
    (op : Op s t) (he : EnvRel Γ ρ st.env) (hs : s.Rel xs st.stack) :
    op.name ≠ rules.quote ∧ ∃ p out, Forsp.lookup op.name st.env = some (.prim p) ∧
      handler p st = (.next, out) ∧ Silent st.world out.world ∧
      Related Γ t (ρ, op.denote xs) out := by
  obtain ⟨mem, ne, h⟩ := base_lookup op
  obtain ⟨vs, w, step, hw, ht⟩ := transforms op hs st.env st.world
  exact ⟨ne, _, ⟨st.env, vs, w⟩, (lookup_reserved he mem).trans h, step, hw, he, ht⟩

end Silmaril.Calculi.ForspTyped.Proofs
