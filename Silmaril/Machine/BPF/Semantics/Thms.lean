module

public import Silmaril.Machine.BPF.Semantics.Defs
public import Silmaril.Machine.BPF.Model.Thms
public import Silmaril.Machine.BPF.Verifier.Thms
public import Silmaril.Machine.BPF.Extended.Thms
public import Silmaril.Machine.BPF.Classic.Thms
import Silmaril.Proofs.Machine.BPF.Semantics.Classic
import Silmaril.Proofs.Machine.BPF.Semantics.Extended
import Silmaril.Proofs.Machine.BPF.Semantics.Shared
import Silmaril.Proofs.Machine.BPF.Semantics.Safety

public section

namespace Silmaril.Machine.BPF.Semantics

open Model

variable {P I B E R F V H K σ T : Type}

/-! ## Acceptance and refinement -/

/-- Antitone Galois connection between profiles and acceptance sets. -/
theorem refines_specification_iff (m : Profile P I B) (ok : B → Prop) (a : Verifier.Pred P) :
    m.Refines (specification ok a) ↔ Verifier.Included a (domain ok m) :=
  ⟨fun h p hp => ⟨(h p hp).1, fun i b hb => ((h p hp).2 i b hb).2⟩,
   fun h p hp => ⟨(h p hp).1, fun i b hb => ⟨hp, (h p hp).2 i b hb⟩⟩⟩

theorem domain_specification (ok : B → Prop) (a : Verifier.Pred P) :
    domain ok (specification (I := I) ok a) = a :=
  funext fun _ => propext ⟨And.left, fun hp => ⟨hp, fun _ _ h => h.2⟩⟩

theorem domain_antitone {m n : Profile P I B} (h : m.Refines n) (ok : B → Prop) :
    Verifier.Included (domain ok n) (domain ok m) :=
  fun p hp => ⟨(h p hp.1).1, h.preserves hp.1 hp.2⟩

theorem below_iff (check : V → Verifier.Checker P) (v w : V) (ok : B → Prop) :
    Verifier.Below check v w ↔
      (specification (I := I) ok (Verifier.accepts (check w))).Refines
        (specification ok (Verifier.accepts (check v))) := by
  rw [refines_specification_iff, domain_specification]
  rfl

theorem sound_iff (m : Profile P I (Run E R F)) (check : Verifier.Checker P) :
    Verifier.Sound check (safePrograms m) ↔ Profile.Sound (Verifier.accepts check) m := Iff.rfl

theorem safe_iff (m : Profile P I (Run E R F)) (p : P) :
    safePrograms m p ↔ m.supported p ∧ ∀ i, ¬ ∃ es, m.allows p i (.finite es .ub) :=
  Proofs.Machine.BPF.Semantics.safe_iff m p

/-! ## Classic executions -/

section
variable {support : Verifier.Pred Classic.Program} {input : I → Classic.Env}
variable {p : Classic.Program} {i : I} {r : Result Classic.Halt Empty}

theorem classic_finite :
    (∃ es, (classicProfile support input).allows p i (.finite es r)) ↔
      support p ∧ ∃ n, classicResult (Classic.run p (input i) n {}) = some r :=
  Proofs.Machine.BPF.Semantics.classic_finite

theorem classic_eval :
    (∃ es, (classicProfile support input).allows p i (.finite es r)) ↔
      support p ∧ classicResult (Classic.eval p (input i)) = some r :=
  Proofs.Machine.BPF.Semantics.classic_eval

theorem classic_nonempty (hs : support p) : (classicProfile support input).NonemptyOn p :=
  Proofs.Machine.BPF.Semantics.classic_nonempty hs

theorem classic_no_divergence {es} : ¬ (classicProfile support input).allows p i (.diverges es) :=
  Proofs.Machine.BPF.Semantics.classic_no_divergence

theorem classic_safe_iff (support : Verifier.Pred Classic.Program) (input : I → Classic.Env)
    (p : Classic.Program) :
    safePrograms (classicProfile support input) p ↔
      support p ∧ ∀ i n f, Classic.run p (input i) n {} ≠ .ub f :=
  Proofs.Machine.BPF.Semantics.classic_safe_iff support input p

/-- Lift the existing Classic checker theorem to any domain covering its accepted programs. -/
theorem classic_verify_sound (covers : Verifier.Included (Verifier.accepts Classic.verify) support) :
    Verifier.Sound Classic.verify (safePrograms (classicProfile support input)) := by
  intro p hp; refine (safe_iff _ p).2 ⟨covers p hp, fun i h => ?_⟩
  obtain ⟨_, _, he⟩ := Classic.verify_sound hp (input i)
  have hu := (classic_eval.mp h).2; rw [he] at hu; cases hu

end

/-! ## Extended executions -/

variable {p : Extended.Program H K} {cfg : Extended.Config}
variable {env env' : Extended.Environment H K σ} {s : Extended.State σ}
variable {support : Verifier.Pred (Extended.Program H K)} {input : I → Extended.State σ}

theorem issue_step (d : Extended.Oracle H K σ) :
    (issue cfg p d s).2 = Extended.step cfg p d s :=
  Proofs.Machine.BPF.Semantics.issue_step d

/-- Exact finite outcomes. The witness need only admit the replies the execution uses. -/
theorem extended_finite {i r} :
    (∃ es, (extendedProfile support cfg env input).allows p i (.finite es r)) ↔
      support p ∧ ∃ n d why t, Extended.Follows cfg p env d n (input i) ∧
        Extended.run cfg p d n (input i) = .stop why t ∧ extendedResult why t = r :=
  Proofs.Machine.BPF.Semantics.extended_finite

theorem extended_diverges {i} :
    (∃ es, (extendedProfile support cfg env input).allows p i (.diverges es)) ↔
      support p ∧ ∃ path : Nat → Extended.State σ, path 0 = input i ∧
        ∀ n, Extended.Step cfg p env (path n) (.next (path (n + 1))) :=
  Proofs.Machine.BPF.Semantics.extended_diverges

theorem env_total (h : ∀ q, ∃ a, env q a) : (extendedEnv cfg env).Total :=
  Proofs.Machine.BPF.Semantics.env_total h

theorem extended_nonempty (hs : support p) (h : ∀ q, ∃ a, env q a) :
    (extendedProfile support cfg env input).NonemptyOn p :=
  denote_nonempty hs (fun _ => ⟨_, rfl⟩) ((extendedVM support).single_progress (env_total h) p)

theorem extended_safe_iff (support : Verifier.Pred (Extended.Program H K)) (cfg : Extended.Config)
    (env : Extended.Environment H K σ) (input : I → Extended.State σ) (p : Extended.Program H K) :
    safePrograms (extendedProfile support cfg env input) p ↔
      support p ∧ ∀ i n d, Extended.Follows cfg p env d n (input i) →
        ∀ f t, Extended.run cfg p d n (input i) ≠ .stop (.fault (.ub f)) t :=
  Proofs.Machine.BPF.Semantics.extended_safe_iff support cfg env input p

theorem extended_safe_of_runs (hs : support p)
    (h : ∀ i n f t, ¬ Extended.Run cfg p env n (input i) (.stop (.fault (.ub f)) t)) :
    safePrograms (extendedProfile support cfg env input) p :=
  (extended_safe_iff _ _ _ _ _).2
    ⟨hs, fun i n d hd f t he => h i n f t (he ▸ Extended.run_sound d hd)⟩

theorem extended_refines (h : ∀ q a, env q a → env' q a) :
    (extendedProfile support cfg env input).Refines (extendedProfile support cfg env' input) :=
  (extendedVM support).happy_refines (Proofs.Machine.BPF.Semantics.env_mono h) _

/-! ## Shared executions -/

theorem shared_nonempty {ps : T → Extended.Program H K} (hs : ∀ j, support (ps j))
    (h : ∀ q, ∃ a, env q a) (start : I → Threads T σ) :
    (sharedProfile support cfg env start).NonemptyOn ps :=
  denote_nonempty hs (fun _ => ⟨_, rfl⟩) ((extendedVM support).concurrent_progress (env_total h) ps)

theorem shared_refines (h : ∀ q a, env q a → env' q a) (start : I → Threads T σ) :
    (sharedProfile support cfg env start).Refines (sharedProfile support cfg env' start) :=
  (extendedVM support).concurrent_happy_refines (Proofs.Machine.BPF.Semantics.env_mono h) _

variable [DecidableEq T] {ps : T → Extended.Program H K} {d : Extended.Oracle H K σ}

theorem turn_step (ok : ∀ q, env q (d q)) {j x e y}
    (h : turn cfg ps d j x = some (e, y)) :
    ((extendedVM support).concurrent (extendedEnv cfg env) ps).step x (j, e) y :=
  Proofs.Machine.BPF.Semantics.turn_step ok h

theorem schedule_path (ok : ∀ q, env q (d q)) {js x es y}
    (h : schedule cfg ps d js x = some (es, y)) :
    Path ((extendedVM support).concurrent (extendedEnv cfg env) ps) x es y :=
  Proofs.Machine.BPF.Semantics.schedule_path ok h

theorem schedule_allows (ok : ∀ q, env q (d q)) {start : I → Threads T σ} {i js es y r}
    (hs : ∀ j, support (ps j)) (h : schedule cfg ps d js (start i) = some (es, y))
    (hf : ((extendedVM support).concurrent (extendedEnv cfg env) ps).final y r) :
    (sharedProfile support cfg env start).allows ps i (.finite es r) :=
  ⟨hs, _, rfl, _, schedule_path ok h, hf⟩

end Silmaril.Machine.BPF.Semantics
