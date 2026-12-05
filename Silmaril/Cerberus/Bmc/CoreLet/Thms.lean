module

public import Silmaril.Cerberus.Bmc.CoreLet.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreLet.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreLet

open Core Preexec
open Core.Dynamics hiding Bindings

/-- Updating one binding preserves agreement in the child scope, including
references with the same key but a different symbol description. -/
theorem extend_agrees {σ : Type} {ρ : CoreGuard.Bindings Sym σ} {env : Env} {v : σ}
    (henv : ∀ t b, ρ t = some b → env.lookup t = some (boolean (b v))) (s : Sym) (g : Guard σ) :
    ∀ t b, extend ρ s g t = some b → (env.insert s (boolean (g v))).lookup t = some (boolean (b v)) :=
  Proofs.Cerberus.Bmc.CoreLet.extend_agrees henv s g

/-- A produced guard agrees with the existing concrete pure evaluator on the
annotation-erased let. The premise concerns only the *outer* bindings; the
proof derives agreement for the body scope from evaluation of the RHS. -/
theorem produce_sound {σ : Type} (ρ : CoreGuard.Bindings Sym σ)
    (e : Pexpr Codec.wireModel BaseType Sym) (g : Guard σ) (h : produce ρ e = some g) :
    ∃ (e' : PE) (n : Nat), Lowers ρ e e' g ∧
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
        (∀ s b, ρ s = some b → env.lookup s = some (boolean (b v))) →
        evalUpdate ∅ fuel file e' env = .ok (boolean (g v)) :=
  Proofs.Cerberus.Bmc.CoreLet.produce_sound ρ e g h

end Silmaril.Cerberus.Bmc.CoreLet
