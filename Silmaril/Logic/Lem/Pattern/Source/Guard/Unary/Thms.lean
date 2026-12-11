module

public import Silmaril.Logic.Lem.Pattern.Source.Guard.Unary.Defs
public import Silmaril.Logic.Lem.Pattern.Source.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Guard.Unary

/-! # Semantic and lowering laws of the unary let -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Guard.Unary
open Core Linker Elaboration Reconstruction.Expression
/-- The entire source pattern binds the same values as the payload pattern.
This hit uses an arbitrary argument and requires no lowering of either child. -/
theorem Row.priority {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
    {ps : List String} {R : Resolver M ps.length} {l : Locals ps.length} {bind rhs b a}
    (u : Row R l bind rhs b a) (hit : u.pat.irrefutable = true)
    (δ : TyEnv ps.length) (ρ : Env δ l.ctx) (y : Val δ b) :
    ∃ σ, u.pat.Matches δ y l ρ σ ∧ u.arms.Priority δ ρ (u.make.value M δ y) 0 σ := by
  obtain ⟨σ,h⟩ := u.pat.matches_of_irrefutable δ y ρ hit
  exact ⟨σ,h,⟨y,rfl,h⟩,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

variable {w : World} {ns : Namespace} {obs : @Observations w.types} {ps : List String}
    (R : @Resolver w.types obs _ w.runtime ps.length) {D : TypeModel}

@[expose] noncomputable def meaningAt (hd : w.types = D) (δ : TyEnv ps.length) :
    Handler (Form R) (@Site.Value ps D δ) :=
  fun {q n qs} => hd ▸ @meaning w.types obs w.frag w.runtime ps R δ q n qs

theorem realizesAt (hd : w.types = D) (δ : TyEnv ps.length) :
    Realizes (w.runtimeAt hd) δ (code (R := R)) (ready ns) (meaningAt R hd δ) := by
  cases hd
  exact Proofs.realizes δ

theorem licensed {P : Profile} {t : Surface.Target} {host : Rules}
    (inc : (rulesWith P t D).Included host) (hr : w.rules = some host)
    (lib : Imports w.frame) (v : P.Evidence w.frame) :
    Licensed w ns (code (R := P.resolver v lib ns ps)) (ready ns) :=
  Proofs.licensed inc hr lib v

end Silmaril.Logic.Lem.Pattern.Source.Guard.Unary
