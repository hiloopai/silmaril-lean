module

public import Silmaril.SSA.SSAClosurePaths.Progress.Defs
public import Silmaril.Proofs.SSA.SSAClosurePaths.Plan

/-! Every successful activation consumes a bounded number of actions. -/

public section

namespace SSA.Closure.Paths.Proofs

open Source

variable {M : Schema} {I : Runtime M} {R : M.T} {A : Type}

private def Bounded (p : Plan I A) (n : Nat) :=
  ∀ ⦃w a⦄, p.Exec w a → w.length ≤ n

private theorem Bounded.mono {p : Plan I A} {n m : Nat} (h : Bounded p n) (le : n ≤ m) :
    Bounded p m := fun _ _ e => (h e).trans le

private theorem done_bound (a : A) : Bounded (.done a : Plan I A) 0 := by
  intro w a h
  cases h
  exact le_refl _

private theorem arm_bound {p : Plan I A} {n : Nat} (h : Bounded p n) : Bounded (arm p) (n+2) := by
  intro w a e
  obtain ⟨_, rfl, hb⟩ := Plan.tick_iff.mp e
  obtain ⟨v, u, _, hu, hu', rfl⟩ := Plan.bind_iff.mp hb
  obtain ⟨_, rfl, he⟩ := Plan.tick_iff.mp hu'
  obtain ⟨rfl, _⟩ := Plan.done_iff.mp he
  have := h hu
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

private theorem body_bound {Γ : Ctx M.sig} (b : Body M R Γ) (γ : I.ctx Γ) :
    Bounded (body I b γ) (cost b) := by
  induction b with
  | ret _ | call _ _ => exact done_bound _
  | abort a => exact (I.model.interpP a.tm γ).elim
  | let_ _ _ i | label _ _ _ i | pop _ _ _ i | letpair _ _ i => exact i _
  | eop _ _ _ i =>
    intro w a h
    obtain ⟨_, _, rfl, hu⟩ := Plan.ask_iff.mp h
    exact Nat.succ_le_succ (i _ hu)
  | case v _ _ i j =>
    rw [body, cost]
    apply arm_bound
    cases I.model.interpP v.tm γ
    · exact (i _).mono (le_max_left _ _)
    · exact (j _).mono (le_max_right _ _)

private theorem table_bound {k : M.Kind} {E : Ctx M.sig} (γ : I.ctx (M.arg k :: E)) :
    ∀ {s : List (M.Kind × List M.T)} (i : At s (k, E))
      (b : ∀ {l F}, At s (l, F) → Body M R (M.arg l :: F)),
      Bounded (select i (body I (b i) γ)) (tableCost s b)
  | _, .here, _ => arm_bound ((body_bound _ _).mono (le_max_left _ _))
  | _, .there i, b => arm_bound ((table_bound γ i (fun j => b (.there j))).mono (le_max_right _ _))

private theorem finish_bound {n} {p : Plan I (Outcome I R)} (h : Bounded p n)
    {w b} (e : (p.bind (finish I)).Exec w (.inr b)) : 2 ≤ w.length + 1 ∧ w.length + 1 ≤ n + 2 := by
  obtain ⟨v, u, _, hu, hv, rfl⟩ := Plan.bind_iff.mp e
  obtain ⟨_, rfl, e'⟩ := Plan.tick_iff.mp hv
  cases v with
  | inl v =>
    obtain ⟨_, _, h'⟩ := Plan.tick_iff.mp e'
    cases h'
  | inr c =>
    obtain ⟨rfl, _⟩ := Plan.done_iff.mp e'
    have := h hu
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

theorem step_bound {Γ : Ctx M.sig} (P : Program M Γ R) (γ : I.ctx Γ)
    {a b w} (h : (machine I P γ).Step a w b) :
    2 ≤ w.length + 1 ∧ w.length + 1 ≤ budget P := by
  cases a with
  | none => exact finish_bound ((body_bound _ _).mono (le_max_left _ _)) h
  | some c =>
    cases c with
    | enter i e v => exact finish_bound ((table_bound _ i P.block).mono (le_max_right _ _)) h

end SSA.Closure.Paths.Proofs
