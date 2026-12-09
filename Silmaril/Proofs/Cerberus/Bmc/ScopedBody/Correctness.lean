module

public import Silmaril.Cerberus.Bmc.ScopedBody.Defs
public import Silmaril.Cerberus.Bmc.CoreLet.Thms
public import Silmaril.Cerberus.Bmc.CoreGuard.Thms
public import Silmaril.Cerberus.Bmc.CoreAdapter.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.ScopedBody

open Silmaril.Cerberus
open Core Bmc.CoreAdapter Bmc.CorePreexec Bmc.Preexec Bmc.ScopedBody
open Core.Dynamics

variable {M : MemoryModel} {a σ : Type}

theorem lowerPreexec_sound (ρ : Bmc.CoreGuard.Bindings Sym σ)
    (leaf : Path → Core.Action M a BaseType Sym → Option Leaf) (e : Expr M a BaseType Sym)
    (deps : DependencyCandidates) (out : Preexecution σ)
    (h : Bmc.ScopedBody.lowerPreexec ρ leaf e deps = .ok out) :
    ∃ t b, Scoped ρ e t ∧ Bmc.CoreAdapter.Lowers (t.facts leaf) [] e b ∧ generate b deps = some out := by
  cases hc : certify ρ [] e with
  | error err => simp [Bmc.ScopedBody.lowerPreexec, hc] at h
  | ok checked =>
    have ha : Bmc.CoreAdapter.lowerPreexec (checked.val.facts leaf) e deps = .ok out := by
      cases he : Bmc.CoreAdapter.lowerPreexec (checked.val.facts leaf) e deps <;>
        simp_all [Bmc.ScopedBody.lowerPreexec]
    obtain ⟨b, hl, hg⟩ := Bmc.CoreAdapter.lowerPreexec_sound _ _ _ _ ha
    exact ⟨checked.val, b, checked.property, hl, hg⟩

theorem let_rhs_sound (ρ : Bmc.CoreGuard.Bindings Sym σ) (s : Sym) (pann : List Annot)
    (rhs : Pexpr Codec.wireModel BaseType Sym) (g : Guard σ) (h : Bmc.CoreGuard.produce ρ rhs = some g) :
    ∃ (rhs' : PE) (n : Nat), Bmc.CoreGuard.Lowers ρ rhs rhs' g ∧
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
        (∀ t b, ρ t = some b → env.lookup t = some (boolean (b v))) →
        evalUpdate ∅ fuel file rhs' env = .ok (boolean (g v)) ∧
        matchPattern (.mk pann (.base (some s, .boolean))) (boolean (g v)) = some [(s, boolean (g v))] ∧
        (∀ t b, Bmc.CoreLet.extend ρ s g t = some b →
          (extendEnv [(s, boolean (g v))] env).lookup t = some (boolean (b v))) := by
  obtain ⟨rhs', n, hl, he⟩ := Bmc.CoreGuard.produce_sound ρ rhs g h
  refine ⟨rhs', n, hl, ?_⟩
  intro file env v fuel hf henv
  exact ⟨he file env v fuel hf henv, rfl, Bmc.CoreLet.extend_agrees henv s g⟩

end Silmaril.Proofs.Cerberus.Bmc.ScopedBody
