module

public import Silmaril.Cerberus.Bmc.CoreGuard.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreGuard

open Silmaril.Cerberus
open Core Bmc.CoreGuard Bmc.Preexec
open Core.Dynamics hiding Bindings

variable {σ : Type}

/-- The existing concrete pure evaluator reads each supplied symbol as the
Boolean already provided by the post-SSA binding at this valuation. -/
theorem eval_of_lowers {ρ : Bindings Sym σ} {e : Pexpr Codec.wireModel BaseType Sym}
    {e' : PE} {g : Guard σ} (h : Lowers ρ e e' g) :
    ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
      (∀ s b, ρ s = some b → env.lookup s = some (boolean (b v))) →
      evalUpdate ∅ fuel file e' env = .ok (boolean (g v)) := by
  induction h with
  | true_ ann =>
    refine ⟨1, ?_⟩
    intro file env v fuel hf _
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  | false_ ann =>
    refine ⟨1, ?_⟩
    intro file env v fuel hf _
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  | sym hs =>
    refine ⟨1, ?_⟩
    intro file env v fuel hf henv
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp [evalUpdate, henv _ _ hs]
      rfl
  | @not ann p p' g hp ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    intro file env v fuel hf henv
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hg := hn file env v fuel (by omega) henv
      cases hb : g v <;> simp [evalUpdate, hg, hb, boolean] <;> rfl
  | @if_ ann c p q c' p' q' g h k hc hp hq ic ip iq =>
    obtain ⟨nc, hnc⟩ := ic
    obtain ⟨np, hnp⟩ := ip
    obtain ⟨nq, hnq⟩ := iq
    refine ⟨max nc (max np nq) + 1, ?_⟩
    intro file env v fuel hf henv
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hg := hnc file env v fuel (by omega) henv
      have hh := hnp file env v fuel (by omega) henv
      have hk := hnq file env v fuel (by omega) henv
      cases hb : g v <;> simp [evalUpdate, hg, hh, hk, hb, boolean] <;> rfl

theorem produce_sound (ρ : Bindings Sym σ) (e : Pexpr Codec.wireModel BaseType Sym)
    (g : Guard σ) (h : produce ρ e = some g) :
    ∃ (e' : PE) (n : Nat), Lowers ρ e e' g ∧
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
        (∀ s b, ρ s = some b → env.lookup s = some (boolean (b v))) →
        evalUpdate ∅ fuel file e' env = .ok (boolean (g v)) := by
  cases hc : certify ρ e with
  | none => simp [produce, hc] at h
  | some out =>
    have hg : out.val = g := by simpa [produce, hc] using h
    obtain ⟨e', he'⟩ := hg ▸ out.property
    obtain ⟨n, hn⟩ := eval_of_lowers he'
    exact ⟨e', n, he', hn⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreGuard
