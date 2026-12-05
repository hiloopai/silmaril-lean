module

public import Silmaril.Cerberus.Bmc.ScopedBody.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs
import Silmaril.Proofs.Cerberus.Bmc.ScopedBody.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ScopedBody

open Core CoreAdapter CorePreexec Preexec Core.Dynamics

variable {M : MemoryModel} {a σ : Type}

/-- Generation uses exactly the adapter facts from the scoped check. The
ordinary lowering rules and unique-action-ID generation still apply. -/
theorem lowerPreexec_sound (ρ : CoreGuard.Bindings Sym σ)
    (leaf : Path → Core.Action M a BaseType Sym → Option Leaf) (e : Expr M a BaseType Sym)
    (deps : DependencyCandidates) (out : Preexecution σ)
    (h : ScopedBody.lowerPreexec ρ leaf e deps = .ok out) :
    ∃ t b, Scoped ρ e t ∧ CoreAdapter.Lowers (t.facts leaf) [] e b ∧ generate b deps = some out :=
  Proofs.Cerberus.Bmc.ScopedBody.lowerPreexec_sound ρ leaf e deps out h

/-- For a checked let premise, the RHS evaluates in the parent environment;
matching the named base pattern derives the concrete environment for its
child. Only agreement in the parent scope is assumed. -/
theorem let_rhs_sound (ρ : CoreGuard.Bindings Sym σ) (s : Sym) (pann : List Annot)
    (rhs : Pexpr Codec.wireModel BaseType Sym) (g : Guard σ) (h : CoreGuard.produce ρ rhs = some g) :
    ∃ (rhs' : PE) (n : Nat), CoreGuard.Lowers ρ rhs rhs' g ∧
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
        (∀ t b, ρ t = some b → env.lookup t = some (boolean (b v))) →
        evalUpdate ∅ fuel file rhs' env = .ok (boolean (g v)) ∧
        matchPattern (.mk pann (.base (some s, .boolean))) (boolean (g v)) = some [(s, boolean (g v))] ∧
        (∀ t b, CoreLet.extend ρ s g t = some b →
          (extendEnv [(s, boolean (g v))] env).lookup t = some (boolean (b v))) :=
  Proofs.Cerberus.Bmc.ScopedBody.let_rhs_sound ρ s pann rhs g h

end Silmaril.Cerberus.Bmc.ScopedBody
