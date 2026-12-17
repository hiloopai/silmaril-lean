module

public import Silmaril.Proofs.SSA.RAInterference.Shadows
public import Silmaril.Proofs.SSA.RAInterference.Necessity

/-! Replay a matching run up to the next required publication, or to the return. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

variable {γ S T U : Mem n V} {A B W : View n}

theorem run_bounds (r : Run p μ a ρ w x) :
    a ≤ w ∧ ∀ m ∈ ρ, m ∉ μ → a < m.view := by
  induction r with
  | ret => exact ⟨le_rfl, fun _ hit no => (no hit).elim⟩
  | get rd _ ih =>
    obtain ⟨_, _, _, _, _, rfl⟩ := load_eval rd
    exact ⟨le_sup_left.trans ih.1, fun m hit no => le_sup_left.trans_lt (ih.2 m hit no)⟩
  | put m wr _ ih =>
    have lt := advances wr
    refine ⟨lt.le.trans ih.1, fun d hd no => ?_⟩
    by_cases eq : d = m
    · subst d; exact lt
    · exact lt.trans (ih.2 d hd (fun g => (mem_add.mp g).elim eq no))

theorem complete (v : ValidMem γ) (sub : μ ⊆ γ) (dec : Decodes γ W a) (le : a ≤ w)
    (all : ∀ d ∈ T, Upper μ d ∨ Lower γ μ d) (r : Run q T B T W x) (low : Below γ b B) :
    Placed w x q b [(μ, μ)] := by
  -- Keep the two endpoints separate for induction on the run.
  generalize post : T = U
  have ev : Run q T B U W x := by rwa [← post]
  clear r
  induction ev generalizing b with
  | ret => exact .skip (.done ((low.bound v dec le_rfl).trans le))
  | get rd tail ih =>
    obtain ⟨d, hd, rfl, rfl, can, rfl⟩ := load_eval rd
    obtain ⟨m, hm, key, val, ok, bound⟩ := replay_get v sub (all _ hd) low can
    rw [← key]
    exact .get m hm ok (by rw [val]; exact ih dec all bound post)
  | put m wr tail _ => exact (wr.new (post.symm ▸ tail.grows new_mem)).elim

-- The designated message must be issued first. Any other fresh write
-- has a strictly later view, so would prevent issuing this one.
theorem through (v : ValidMem γ) (sub : μ ⊆ γ) (new : m ∉ μ)
    (key : d.loc = m.loc) (val : d.val = m.val) (dec : Decodes γ d.view m.view)
    (hit : d ∈ U) (no : d ∉ T) (later : ∀ e ∈ U, e ∉ extend T d → d.view < e.view)
    (all : ∀ l ∈ T, l.time ≤ d.view l.loc → Upper μ l ∨ Lower γ μ l)
    (tail : ∀ k, Run k (extend T d) d.view U W x → Placed w x k m.view ((extend μ m, ρ) :: xs))
    (r : Run q T B U W x) (low : Below γ b B) : Placed w x q b ((μ, ρ) :: xs) := by
  induction r generalizing b with
  | ret => exact (no hit).elim
  | get rd rest ih =>
    obtain ⟨l, hl, rfl, rfl, can, rfl⟩ := load_eval rd
    have cmp := le_sup_right.trans ((run_bounds rest).2 d hit no).le
    obtain ⟨z, hz, loc, value, ok, bound⟩ := replay_get v sub (all l hl (cmp _)) low can
    rw [← loc]
    exact .get z hz ok (by rw [value]; exact ih hit no later all tail bound)
  | put e wr rest _ =>
    have same : e = d := by
      by_contra ne
      have l := later e (rest.grows new_mem) (fun g => (mem_add.mp g).elim ne wr.new)
      have u := (run_bounds rest).2 d hit (fun g => (mem_add.mp g).elim (Ne.symm ne) no)
      exact l.not_ge u.le
    subst e
    rw [key, val]
    exact .put m new (low.bound v dec (advances wr).le) (tail _ rest)

end SSA.RAInterference.Proofs
