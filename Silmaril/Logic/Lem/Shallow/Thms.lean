module

public import Silmaril.Logic.Lem.Shallow.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Correspondence with the Lem linker, Core globals and source claims -/

public section
namespace Silmaril.Logic.Lem.Shallow
open Elaboration

variable {ss prev : Sources} {r : Rules} {D : Core.TypeModel} {hooks : Hooks (some r) D}

theorem Parsed.basic_ok (p : Parsed ss) {t : Surface.Target}
    (h : (linkFiles t p.val).toOption.isSome) :
    linkSources t ss = .ok (p.basic t h) :=
  linkSources_ok p.property (success _ h).property

/-- Staging parsing and checking separately gives the actual source link. -/
theorem Parsed.link_ok (p : Parsed ss) (h : (linkFilesWith r D hooks p.val).toOption.isSome) :
    linkSourcesWith r D hooks ss = .ok (p.link r D hooks h) := by
  unfold linkSourcesWith; split
  · rename_i e eq; cases eq.symm.trans p.property
  · rename_i xs eq; cases Except.ok.inj (eq.symm.trans p.property); rw [(success _ h).property]; rfl

/-- Continuation uses the previous development exactly as supplied. -/
theorem Parsed.after_ok (p : Parsed ss) (imports : SourceDevelopmentWith r D prev)
    (h : (linkAfter hooks imports.development p.val).toOption.isSome) :
    linkAfter hooks imports.development p.val = .ok (p.after imports hooks h).development :=
  (success _ h).property

variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
variable {b : Build t reg w fs} {path : Key} {s : Core.Scheme}

/-- Re-exports of the same canonical symbol have the same native value
at every assignment. -/
theorem Value.apply_eq {other : Key} (v : Value b path s) (u : Value b other s)
    (h : v.key = u.key) (δ : Core.TyEnv s.arity) : v.apply δ = u.apply δ := by
  have e := Option.some.inj (v.found.symm.trans ((congrArg b.world.lookup h).trans u.found))
  have sym : v.symbol = u.symbol := eq_of_heq (Sigma.mk.inj e).2
  rw [apply, apply, sym]

/-- A Core occurrence of the resolved global at any substitution denotes
the native function at the corresponding carriers. -/
theorem Value.global_eq (v : Value b path s) {n : Nat}
    (σ : Fin s.arity → Core.Ty n) (δ : Core.TyEnv n) :
    letI := w.types
    let ref : Core.Ref b.world.frag n := ⟨s, v.symbol, σ⟩
    (Core.Term.global ref).value (b.world.runtimeAt b.files.extension.types_eq) δ =
      cast (congrArg HOL.Pointed.carrier (s.body.denote_subst σ δ).symm)
        (v.apply (fun i => (σ i).denote δ)) := rfl

theorem NamedClaim.key_eq (q : NamedClaim b path) : q.claim.key = path :=
  eq_of_beq (List.find?_some (p := fun c : Claim b.world => c.key == path) q.found)

theorem NamedClaim.origin (q : NamedClaim b path) :
    ∃ k ts n, InSources fs k (.claim q.claim.kind ts n q.claim.source) ∧
      path = k ++ [n.val] ∧ selected t (claimTargets q.claim.kind ts) = true := by
  simpa only [q.key_eq] using b.claim_origin (List.mem_of_find?_eq_some q.found)

/-- Truth of the native goal is equivalent to truth of the actual checked
body in the designated model at its declaration. -/
theorem NamedClaim.holds_iff (q : NamedClaim b path) :
    q.Holds ↔ @Core.Term.value _ q.claim.origin.types _ _ q.claim.origin.runtime
      q.claim.checked.term Fin.elim0 = true := by
  rw [Holds, Claim.run_origin]; rfl

theorem NamedObligation.key_eq (q : NamedObligation b path) : q.claim.key = path :=
  eq_of_beq (List.find?_some (p := fun c : Obligation b.world => c.key == path) q.found)

theorem NamedObligation.origin (q : NamedObligation b path) :
    ∃ k ts n, InSources fs k (.claim q.claim.kind ts n q.claim.source) ∧
      path = k ++ [n.val] ∧ selected t (claimTargets q.claim.kind ts) = true := by
  simpa only [q.key_eq] using b.obligation_origin (List.mem_of_find?_eq_some q.found)

@[expose] def NamedObligation.Holds (q : NamedObligation b path) : Prop :=
  q.claim.sentence.holds ⟨b.world.types, b.world.runtime⟩

end Silmaril.Logic.Lem.Shallow
