module

public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Constraints.Proofs
open Core Inference
variable {n : Nat} {st : Shape n}

theorem unique (u : st.Closed) {σ : Subst (@Inference.Head.arity n)}
    (h : Solves σ st.equations) (i : Nat) (hi : i < st.next) : σ i = u.subst i := by
  rw [← congrFun (u.principal.2 σ h) i]
  exact ((u.subst i).subst_congr (by simp [u.closed i hi])).trans (Mono.subst_id _)

private theorem closed (ok : st.Determined) {μ : Subst (@Inference.Head.arity n)}
    (h : Solves μ st.equations) (i : Nat) (hi : i < st.next) : (μ i).vars = [] := by
  let b : Subst (@Inference.Head.arity n) := fun _ => Pattern.encode Pattern.rigid .bool
  let z : Subst (@Inference.Head.arity n) := fun _ => Pattern.encode Pattern.rigid .nat
  have same := ok.2 _ _ (h.seq b) (h.seq z) i hi
  have he := congrArg (Pattern.decode (Ty.param (n := n)) (fun _ => .bool)) same
  simp only [Subst.seq, Pattern.decode_subst, b, z, Pattern.decode_rigid, Ty.subst] at he
  have hv := (Pattern.decode_eq_iff ..).mp he
  exact List.eq_nil_iff_forall_not_mem.mpr (fun j hj => by cases hv j hj)

theorem solveClosed_iff (st : Shape n) : st.solveClosed.isSome ↔ st.Determined := by
  constructor
  · rintro hs
    obtain ⟨u, _⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨⟨u.subst, u.principal.1⟩, fun _ _ h k i hi => (unique u h i hi).trans (unique u k i hi).symm⟩
  · intro ok
    obtain ⟨_, h⟩ := ok.1
    obtain ⟨μ, hm⟩ := solve_complete h
    have all : ∀ i ∈ List.range st.next, (μ i).vars = [] :=
      fun i hi => closed ok (solve_sound hm) i (List.mem_range.mp hi)
    unfold Shape.solveClosed
    split
    · rename_i eq
      rw [hm] at eq
      cases eq
    · rename_i σ eq
      cases Option.some.inj (eq.symm.trans hm)
      rw [dite_eq_left all]
      rfl

end Silmaril.Logic.Lem.Pattern.Linker.Constraints.Proofs
