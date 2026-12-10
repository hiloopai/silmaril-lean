module

public import Silmaril.Logic.Lem.Inference.Unify.Defs
import Silmaril.Proofs.Logic.Lem.Inference.Unify.Correctness

/-! # Most general unifiers of finite Lem type constraints -/

public section

namespace Silmaril.Logic.Lem.Inference

variable {H : Type} {ar : H → Nat} {cs : Equations ar} {σ τ μ : Subst ar}

theorem Mono.mem_vars_con {h : H} {ts : Fin (ar h) → Mono ar} {x : Nat} :
    x ∈ (Mono.con h ts).vars ↔ ∃ i, x ∈ (ts i).vars :=
  Unify.Proofs.mem_con

@[simp] theorem Mono.subst_id (t : Mono ar) : t.subst Mono.var = t :=
  Unify.Proofs.subst_id t

theorem Mono.subst_seq (t : Mono ar) (σ τ : Subst ar) :
    t.subst (σ.seq τ) = (t.subst σ).subst τ :=
  Unify.Proofs.subst_seq t σ τ

theorem Mono.subst_congr (t : Mono ar) (h : ∀ x ∈ t.vars, σ x = τ x) :
    t.subst σ = t.subst τ :=
  Unify.Proofs.subst_congr t h

theorem Solves.seq (h : Solves σ cs) (τ : Subst ar) : Solves (σ.seq τ) cs := by
  intro e he
  rw [Mono.subst_seq, Mono.subst_seq, h e he]

theorem Principal.factors_iff (h : Principal μ cs) :
    Solves σ cs ↔ ∃ τ, μ.seq τ = σ :=
  ⟨fun hs => ⟨σ, h.2 σ hs⟩, fun ⟨τ, e⟩ => e ▸ h.1.seq τ⟩

theorem Principal.idempotent (h : Principal μ cs) : μ.seq μ = μ :=
  h.2 μ h.1

variable [DecidableEq H]

theorem solve_principal (h : solve cs = some μ) : Principal μ cs :=
  Unify.Proofs.principal h

theorem solve_sound (h : solve cs = some μ) : Solves μ cs :=
  (solve_principal h).1

theorem solve_complete (h : Solves σ cs) : ∃ μ, solve cs = some μ :=
  Unify.Proofs.complete h

/-- No bound on equation size, variable numbers, or solution depth. -/
theorem solve_isSome_iff (cs : Equations ar) :
    (solve cs).isSome ↔ ∃ σ, Solves σ cs := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨μ, h⟩ => ⟨μ, solve_sound h⟩, fun ⟨_, h⟩ => solve_complete h⟩

end Silmaril.Logic.Lem.Inference
