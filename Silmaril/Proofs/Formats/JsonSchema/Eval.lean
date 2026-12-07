module

public import Silmaril.Formats.JsonSchema.Defs

/-! Fuel monotonicity of `eval`: `step` preserves the information order on answers. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonSchema

open Silmaril.Formats.JsonSchema

variable {L : Type}

/-- `r₁` approximates `r₂`: every decided answer of `r₁` is an answer of `r₂`. -/
def Approx (r₁ r₂ : Schema → Inst L → Option Bool) : Prop :=
  ∀ s v b, r₁ s v = some b → r₂ s v = some b

theorem mapM_approx {α β : Type} {f g : α → Option β} :
    ∀ (xs : List α) {ys : List β}, (∀ x ∈ xs, ∀ y, f x = some y → g x = some y) →
      xs.mapM f = some ys → xs.mapM g = some ys
  | [], _, _, h => by simpa using h
  | x :: xs, ys, hfg, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h ⊢
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        have hgx := hfg x (by simp) y hx
        have hgs := mapM_approx xs (fun x' hx' => hfg x' (by simp [hx'])) hxs
        simp [hgx, hgs, h]

theorem run_approx {r₁ r₂ : Schema → Inst L → Option Bool} (h : Approx r₁ r₂) (p : Plan L)
    {b : Bool} : p.run r₁ = some b → p.run r₂ = some b := by
  unfold Plan.run
  cases hq : p.queries.mapM (fun q => r₁ q.1 q.2) with
  | none => simp
  | some bs =>
    have := mapM_approx p.queries (fun q _ y hy => h q.1 q.2 y hy) hq
    simp [this]

theorem step_approx [DecidableEq L] (D : Dialect L) (doc : Document)
    {r₁ r₂ : Schema → Inst L → Option Bool} (h : Approx r₁ r₂) : Approx (step D doc r₁) (step D doc r₂) := by
  intro s v b hs
  cases s with
  | bool c => simpa [step] using hs
  | obj ks =>
    simp only [step] at hs ⊢
    cases hk : ks.mapM (fun k => (plan D doc.defs ks k v).bind (Plan.run r₁)) with
    | none => simp [hk] at hs
    | some bs =>
      have := mapM_approx ks (f := fun k => (plan D doc.defs ks k v).bind (Plan.run r₁))
        (g := fun k => (plan D doc.defs ks k v).bind (Plan.run r₂)) (fun k _ y hy => by
          cases hp : plan D doc.defs ks k v with
          | none => simp [hp] at hy
          | some p => simp only [hp, Option.bind_some] at hy ⊢; exact run_approx h p hy) hk
      simpa [this, hk] using hs

theorem eval_succ_approx [DecidableEq L] (D : Dialect L) (doc : Document) :
    ∀ n, Approx (eval D doc n) (eval D doc (n + 1))
  | 0 => fun _ _ _ h => by simp [eval] at h
  | n + 1 => step_approx D doc (eval_succ_approx D doc n)

theorem eval_mono [DecidableEq L] (D : Dialect L) (doc : Document) {n m : Nat} (hnm : n ≤ m)
    {s : Schema} {v : Inst L} {b : Bool} (h : eval D doc n s v = some b) : eval D doc m s v = some b := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact eval_succ_approx D doc _ s v b ih

theorem decides_unique [DecidableEq L] (D : Dialect L) (doc : Document) {s : Schema} {v : Inst L}
    {b c : Bool} (hb : Decides D doc s v b) (hc : Decides D doc s v c) : b = c := by
  obtain ⟨n, hn⟩ := hb
  obtain ⟨m, hm⟩ := hc
  have h₁ := eval_mono D doc (Nat.le_max_left n m) hn
  have h₂ := eval_mono D doc (Nat.le_max_right n m) hm
  rw [h₁] at h₂
  exact Option.some.inj h₂

end Silmaril.Proofs.Formats.JsonSchema
