module

public import Silmaril.Calculi.ForspTyped.Defs

/-! # Typed names, static quotation and source labels -/

public section
namespace Silmaril.Calculi.ForspTyped.Proofs

open Forsp.Reference

variable {Γ Δ : Ctx} {a : Ty} {s t : Shape} {x : String}
variable {ρ : Env Γ} {e : List (String × Value)} {v b k : Value}

theorem silent_refl (w : World) : Silent w w := ⟨rfl, rfl, Nat.le_refl _⟩

theorem silent_alloc (w : World) : Silent w (rules.alloc w).2 :=
  ⟨rfl, rfl, Nat.le_succ _⟩

theorem silent_trans {u v w : World} (h : Silent u v) (g : Silent v w) : Silent u w :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, Nat.le_trans h.2.2 g.2.2⟩

theorem read_ref (r : Ref Γ x a) (hr : EnvRel Γ ρ e) :
    x ≠ rules.quote ∧ ∃ v, Forsp.lookup x e = some v ∧ a.Rel (r.read ρ) v := by
  induction r generalizing e with
  | here =>
    obtain ⟨ok, v, es, rfl, hv, _⟩ := hr
    refine ⟨fun eq => ok (by rw [eq]; exact .head _), v, ?_, hv⟩
    simp [Forsp.lookup]
  | there ne _ ih =>
    obtain ⟨_, v, es, rfl, _, h⟩ := hr
    simpa [Forsp.lookup, ne, Ref.read] using ih h

theorem lookup_reserved (hr : EnvRel Γ ρ e) (hx : x ∈ reserved) :
    Forsp.lookup x e = Forsp.lookup x env := by
  induction Γ generalizing e with
  | nil => subst e; rfl
  | cons binding Γ ih =>
    obtain ⟨key, a⟩ := binding
    obtain ⟨ok, v, es, rfl, _, h⟩ := hr
    have ne : x ≠ key := fun eq => ok (eq ▸ hx)
    simpa [Forsp.lookup, ne] using ih h

theorem passive {z : a.Meaning} (h : a.passive) (hv : a.Rel z v) :
    v.isPassive = true := by
  cases a with
  | fn => cases h
  | num | atom | nil => subst v; rfl
  | bool => subst v; cases z <;> rfl
  | pair => obtain ⟨_, _, _, rfl, _⟩ := hv; rfl

theorem literal_rel (l : Literal a) (hv : Relabel l.erase v) : a.Rel l.denote v := by
  induction l generalizing v with
  | num | atom | nil => cases hv; rfl
  | bool flag => cases flag <;> cases hv <;> rfl
  | pair l r il ir =>
    cases hv with
    | pair hl hr => exact ⟨_, _, _, rfl, il hl, ir hr⟩

theorem relabel_refl (v : Value) : Relabel v v := by
  cases v with
  | pair l r _ => exact .pair (relabel_refl l) (relabel_refl r)
  | _ => constructor
termination_by structural v

theorem label_rel (h : Relabel b v) (n : Nat) : Relabel b (label v n).1 := by
  induction h generalizing n with
  | nil => exact .nil
  | sym => exact .sym
  | data => exact .data
  | prim => exact .prim
  | closure => exact .closure
  | pair _ _ il ir => exact .pair (il _) (ir _)

theorem emit_spine (p : Code Γ s Δ t) (hk : k.isSpine = true) :
    (p.emit k).isSpine = true := by
  induction p generalizing k with
  | skip => exact hk
  | seq _ _ ih ig => exact ih (ig hk)
  | _ => rfl

theorem relabel_spine (h : Relabel b v) : v.isSpine = b.isSpine := by
  cases h <;> rfl

end Silmaril.Calculi.ForspTyped.Proofs
