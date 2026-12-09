module

public import Silmaril.Proofs.Semantics.SparcTso.Footprint.Env

/-!
# Proofs: the worked footprint example of §3.4

`P₁ = x̄:=2 → x:=2 → x=3` and `P₂ = x̄:=3 → x=3 → x:=3` under the environments
`Λ₁ = [x̄:=2, x:=2, x:=3, x=3]` and `Λ₂ = [x̄:=3, x:=2, x=3, x:=3]`, through the
linear decompositions the paper takes from Cor. 3.7. The single location `x`
is `()` and values are natural numbers.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Footprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso BState Footstep Example34

universe v w

/-- A read of `x` after a footstep whose effect leaves `v_{n+1}` in the buffer of
`x` must read `v`: the final buffer of a footstep of `S ◁ ⟦x=u⟧` holds `u`. -/
theorem read_after_buffer {Loc : Type v} {Val : Type w} [DecidableEq Loc]
    {S : Set (Footstep Loc Val)} {x : Loc} {u v : Val} {n : ℕ} {s : Footstep Loc Val}
    (hs : s ∈ seqFp S (Act.read x u).footprint) (h : s.2 (.buf x) = some (.succ v n)) :
    v = u := by
  obtain ⟨a, -, r, hr, ok, rfl⟩ := hs
  have hr2 : r.2 = empty := by rcases hr with rfl | ⟨m, rfl⟩ <;> rfl
  have ha : a.2 (.buf x) = some (.succ v n) := by
    simpa [Footstep.seq, hr2] using h
  have hu : upd a.1 a.2 (.buf x) = some (.succ v n) := by simp [ha]
  rcases hr with rfl | ⟨m, rfl⟩
  · have := ok _ _ (BEntry.zero : BEntry Val) hu (by simp [bf, gl, BEntry.mk])
    cases this
  · have := ok _ _ (BEntry.succ u m) hu (by simp [bf, BEntry.mk])
    cases this
    rfl

/-- States over the single location `()` are determined by their two cells. -/
theorem bstate_ext_unit {Val : Type w} {σ τ : BState Unit Val}
    (hg : σ (.glob ()) = τ (.glob ())) (hb : σ (.buf ()) = τ (.buf ())) : σ = τ := by
  funext l; cases l <;> assumption

theorem compat_unit {Val : Type w} {σ τ : BState Unit Val}
    (hg : OC (σ (.glob ())) (τ (.glob ()))) (hb : OC (σ (.buf ())) (τ (.buf ()))) :
    Compat σ τ := by
  intro l; cases l <;> assumption

theorem envStep_mem (a b : ℕ) : ((gl () a, gl () b) : Footstep Unit ℕ) ∈ envFp [((), b)] :=
  (mem_envFp_iff _ _).2 ⟨fun _ => rfl, fun _ => rfl, fun _ => by simp [gl],
    fun _ => by simp [gl, lastWrite]⟩

theorem c₁_mem (v : ℕ) :
    ((union (gl () v) (bf () .zero), union (gl () 3) (bf () .zero)) : Footstep Unit ℕ) ∈ C₁ := by
  refine ⟨_, ⟨_, ⟨(bf () (.mk 0 0), bf () (.mk 2 1)), ⟨0, 0, rfl⟩,
      (union (gl () v) (bf () (.mk 2 1)), union (gl () 2) (bf () (.mk 2 0))), ⟨v, 2, 0, rfl⟩,
      ?_, rfl⟩, (gl () 2, gl () 3), envStep_mem 2 3, ?_, rfl⟩,
    (union (gl () 3) (bf () (.mk 3 0)), empty), Or.inl rfl, ?_, ?_⟩
  · exact compat_unit (by simp [OC, gl, bf, BEntry.mk]) (by simp [OC, gl, bf, BEntry.mk])
  · exact compat_unit (by simp [OC, Footstep.seq, gl, bf, BEntry.mk])
      (by simp [OC, Footstep.seq, gl, bf, BEntry.mk])
  · exact compat_unit (by simp [OC, Footstep.seq, gl, bf, BEntry.mk])
      (by simp [OC, Footstep.seq, gl, bf, BEntry.mk])
  · refine Prod.ext (bstate_ext_unit ?_ ?_) (bstate_ext_unit ?_ ?_) <;>
      simp [Footstep.seq, gl, bf, BEntry.mk]

/-- The paper displays `⟦P₁⟧_{Λ₁} = {([x:v, x̄:v'_n], [x:3, x̄:2_n]) | v, v' ∈ V, n ∈ ℕ}`;
the member with `n = 1` is not a footstep, because a buffered `x̄:2` makes `x=3` unreadable. -/
theorem c₁_not_mem :
    ((union (gl () 0) (bf () (.mk 0 1)), union (gl () 3) (bf () (.mk 2 1))) :
      Footstep Unit ℕ) ∉ C₁ := by
  intro h
  have := read_after_buffer h (v := 2) (n := 0) (by simp [gl, bf, BEntry.mk])
  cases this

theorem c₂_mem (v v' n : ℕ) :
    ((union (gl () v) (bf () (.mk v' n)), union (gl () 3) (bf () (.mk 3 n))) :
      Footstep Unit ℕ) ∈ C₂ := by
  refine ⟨_, ⟨_, ⟨(bf () (.mk v' n), bf () (.mk 3 (n + 1))), ⟨v', n, rfl⟩,
      (gl () v, gl () 2), envStep_mem v 2, ?_, rfl⟩,
      (bf () (.mk 3 (n + 1)), empty), Or.inr ⟨n, rfl⟩, ?_, rfl⟩,
    (union (gl () 2) (bf () (.mk 3 (n + 1))), union (gl () 3) (bf () (.mk 3 n))),
      ⟨2, 3, n, rfl⟩, ?_, ?_⟩
  · exact compat_unit (by simp [OC, gl, bf, BEntry.mk]) (by simp [OC, gl, bf, BEntry.mk])
  · exact compat_unit (by simp [OC, Footstep.seq, gl, bf, BEntry.mk])
      (by simp [OC, Footstep.seq, gl, bf, BEntry.mk])
  · exact compat_unit (by simp [OC, Footstep.seq, gl, bf, BEntry.mk])
      (by simp [OC, Footstep.seq, gl, bf, BEntry.mk])
  · refine Prod.ext (bstate_ext_unit ?_ ?_) (bstate_ext_unit ?_ ?_) <;>
      simp [Footstep.seq, gl, bf, BEntry.mk]

/-- The paper's final footprint `{([x:v, x̄:v₀], [x:3, x̄:v₀])}` is reached by `∥`. -/
theorem par_mem (v : ℕ) :
    ((union (gl () v) (bf () .zero), union (gl () 3) (bf () .zero)) : Footstep Unit ℕ) ∈
      parFp C₁ C₂ := by
  refine ⟨_, c₁_mem v, _, c₂_mem v 0 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro x e h; cases x; simp [gl, bf, BEntry.mk] at h; exact h.symm)
    | exact compat_unit (by simp [OC, gl, bf, BEntry.mk]) (by simp [OC, gl, bf, BEntry.mk])
    | (refine Prod.ext (bstate_ext_unit ?_ ?_) (bstate_ext_unit ?_ ?_) <;>
        simp [gl, bf, BEntry.mk])

/-- The `ζ` examples of §3.4, with `x = false` and `y = true`. -/
theorem zeta_examples :
    Zeta (empty : BState Bool ℕ) ∧ Zeta (union (gl false 1) (bf true (.mk 2 0)) : BState Bool ℕ) ∧
      ¬ Zeta (union (gl false 1) (bf false (.mk 2 5)) : BState Bool ℕ) ∧
      ¬ Zeta (bf true (.mk 1 1) : BState Bool ℕ) := by
  refine ⟨fun _ _ h => by simp at h, fun x e h => ?_, fun h => ?_, fun h => ?_⟩
  · cases x <;> simp [gl, bf, BEntry.mk] at h; exact h.symm
  · cases h false (.succ 2 4) (by simp [gl, bf, BEntry.mk])
  · cases h true (.succ 1 0) (by simp [bf, BEntry.mk])

end Silmaril.Proofs.Semantics.SparcTso.Footprint
