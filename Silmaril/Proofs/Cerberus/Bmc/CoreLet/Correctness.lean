module

public import Silmaril.Cerberus.Bmc.CoreLet.Defs
public import Silmaril.Cerberus.Bmc.CoreGuard.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreLet

open Silmaril.Cerberus
open Core Bmc.Preexec Bmc.CoreLet
open Core.Dynamics hiding Bindings

variable {σ : Type}

private theorem extend_agrees {ρ : Bmc.CoreGuard.Bindings Sym σ} {env : Env} {v : σ}
    (henv : ∀ t b, ρ t = some b → env.lookup t = some (boolean (b v))) (s : Sym) (g : Guard σ) :
    ∀ t b, extend ρ s g t = some b → (env.insert s (boolean (g v))).lookup t = some (boolean (b v)) := by
  intro t b hb
  by_cases hk : t.key = s.key
  · have hbg : g = b := by simpa [extend, hk] using hb
    have heq : (env.insert s (boolean (g v))).lookup t = (env.insert s (boolean (g v))).lookup s :=
      congrArg (fun key => Finmap.lookup key (env.insert s (boolean (g v)))) hk
    rw [heq, Map.lookup_insert, hbg]
  · exact (Map.lookup_insert_of_key_ne _ _ hk).trans (henv _ _ (by simpa [extend, hk] using hb))

theorem produce_sound (ρ : Bmc.CoreGuard.Bindings Sym σ) (e : Pexpr Codec.wireModel BaseType Sym)
    (g : Guard σ) (h : produce ρ e = some g) :
    ∃ (e' : PE) (n : Nat), Lowers ρ e e' g ∧
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
        (∀ s b, ρ s = some b → env.lookup s = some (boolean (b v))) →
        evalUpdate ∅ fuel file e' env = .ok (boolean (g v)) := by
  unfold produce at h
  split at h
  next ann pann s rhs body =>
    cases hr : Bmc.CoreGuard.produce ρ rhs with
    | none => simp [hr] at h
    | some r =>
      have hb : Bmc.CoreGuard.produce (extend ρ s r) body = some g := by simpa [hr] using h
      obtain ⟨rhs', nr, hpr, evr⟩ := Bmc.CoreGuard.produce_sound ρ rhs r hr
      obtain ⟨body', nb, hpb, evb⟩ := Bmc.CoreGuard.produce_sound (extend ρ s r) body g hb
      refine ⟨_, max nr nb + 1, .let_ hpr hpb, ?_⟩
      intro file env v fuel hf he
      cases fuel with
      | zero => omega
      | succ fuel =>
        have hr' := evr file env v fuel (by omega) he
        have hb' := evb file (env.insert s (boolean (r v))) v fuel (by omega) (extend_agrees he s r)
        simp [evalUpdate, hr']
        exact hb'
  next => contradiction

end Silmaril.Proofs.Cerberus.Bmc.CoreLet
