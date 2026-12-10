module

public import Silmaril.Calculi.ForspElgot.Relational.Defs
public import Silmaril.Calculi.ForspTyped.Thms

/-! # Finite operational runs and powerset iteration -/

public section
namespace Silmaril.Calculi.ForspElgot.Proofs

open Forsp Elgot ForspTyped
open scoped Elgot.Nondet

variable {S D P W : Type} [DecidableEq S]
variable (rules : Rules S W) (spec : PrimSpec S D P W)

private theorem mem_step (c : ListConfig S D P W) (r : ListResult S D P W) :
    r ∈ₘ stepM rules (relational spec) c ↔ Step rules spec c r := by
  rw [step_dispatch_iff]
  unfold stepM
  split
  · simp only [*, Nondet.mem_pure_iff, eq_comm]
  · simp only [*, Nondet.mem_bind_iff, Nondet.mem_pure_iff, eq_comm]
    rfl

private def unclassify : Partial.Outcome S D P W ⊕ ListConfig S D P W → ListResult S D P W :=
  Sum.elim Partial.result .more

omit [DecidableEq S] in
private theorem classify_eq (r : ListResult S D P W)
    (x : Partial.Outcome S D P W ⊕ ListConfig S D P W) :
    x = classify r ↔ unclassify x = r := by
  rcases x with (⟨e, st⟩ | st) | c <;> cases r <;>
    simp [classify, unclassify, Partial.result]

private theorem mem_body (c : ListConfig S D P W)
    (x : Partial.Outcome S D P W ⊕ ListConfig S D P W) :
    x ∈ₘ body rules (relational spec) c ↔ Step rules spec c (unclassify x) := by
  simp only [body, Nondet.mem_bind_iff, Function.comp_apply, Nondet.mem_pure_iff,
    mem_step, classify_eq, exists_eq_right']

theorem mem_denoteConfig (c : ListConfig S D P W) (o : Partial.Outcome S D P W) :
    o ∈ₘ denoteConfig rules (relational spec) c ↔ ∃ n, Runs rules spec n c (Partial.result o) := by
  rw [denoteConfig, Nondet.mem_iter_iff]
  constructor
  · intro run
    induction run with
    | done h => exact ⟨1, ((mem_body rules spec _ _).mp h).single⟩
    | more h _ ih =>
      obtain ⟨n, hs⟩ := ih
      exact ⟨n + 1, .step ((mem_body rules spec _ _).mp h) hs⟩
  · rintro ⟨n, run⟩
    generalize eq : Partial.result o = r at run
    induction run with
    | zero => rcases o with ⟨e, st⟩ | st <;> cases eq
    | done h | error h =>
      rw [← eq] at h
      exact .done ((mem_body rules spec _ (.inl o)).mpr h)
    | step h _ ih => exact .more ((mem_body rules spec _ (.inr _)).mpr h) (ih eq)

theorem typed_code {Γ Δ : Ctx} {s t : Shape} (p : Code Γ s Δ t) {b : Reference.Value}
    {st : Reference.State} {x : ForspTyped.Env Γ × s.Meaning}
    (hb : Relabel p.erase b) (hx : Related Γ s x st) :
    ∃ out, Silent st.world out.world ∧ Related Δ t (p.denote x) out ∧
      code Reference.rules (relational (graph Reference.handler)) b st = pure (.ok out) := by
  obtain ⟨out, hs, hr, unique⟩ := ForspTyped.adequacy p hb hx
  refine ⟨out, hs, hr, Nondet.ext fun r => ?_⟩
  rw [code, mem_denoteConfig, ← Partial.adequacy, Partial.executable, unique, Nondet.mem_pure_iff]

end Silmaril.Calculi.ForspElgot.Proofs
