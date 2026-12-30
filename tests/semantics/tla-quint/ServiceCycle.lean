module

import all Silmaril.Logic.Temporal.TLA.Elaborator.Defs
import all Silmaril.Logic.Temporal.TLA.Defs
import Silmaril.Logic.Temporal.TLA.Elaborator.Thms
import Silmaril.Logic.Temporal.TLA.Encoding.Thms
import Silmaril.Logic.Temporal.TLA.Thms
import Silmaril.Logic.Temporal.TLA.Import.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Quote
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Temporal.TLA.Import.Defs
meta import Silmaril.ProofFormats.TLA.SurfaceSExp.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Quote
meta import Lean

open Silmaril.Logic.Temporal.TLA
open Silmaril.ProofFormats.TLA
open Elaborator (TemporalFormula)
open Surface (Expr ModuleUnit)

private def profile : Import.Profile := .quintApalache0624 [("phase", .int)]
private def source : String := include_str "ServiceCycle.tla"

private def ref (name : String) : Expr := .ref (.operator (.ident name)) [] []
private def bin (op : String) (left right : Expr) : Expr := .infix (.symbol op) left right
private def defn (name : String) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident name []) body)

private def tree : Surface.Module :=
  let phase := ref "phase"
  let atPhase (n : Nat) := bin "=" phase (.literal (.natural n))
  let setPhase (n : Nat) := bin ":=" (.postfix .prime phase) (.literal (.natural n))
  let branch (n m : Nat) := bin "/\\" (atPhase n) (setPhase m)
  let step := bin "\\/" (bin "\\/" (bin "\\/" (branch 0 1) (branch 1 2))
    (bin "/\\" (bin "\\/" (atPhase 2) (atPhase 3)) (setPhase 1))) (ref "service")
  let safe := bin "/\\" (ref "atStart") (.prefix .always (.action .square (ref "step") phase))
  ⟨"ServiceCycle", ["Integers", "Sequences", "FiniteSets", "TLC", "Apalache", "Variants"],
    [.variables ["phase"], defn "init" (atPhase 0), defn "service" (branch 1 3),
      defn "atStart" (atPhase 0), defn "step" step, defn "q_init" (ref "init"),
      defn "safe" safe, defn "q_step" (ref "step"),
      defn "weak" (bin "/\\" (ref "safe") (.fairness .weak phase (ref "service"))),
      defn "strong" (bin "/\\" (ref "safe") (.fairness .strong phase (ref "service")))]⟩

-- Match the entire parser result to the tree on which the kernel proofs operate.
#guard match Surface.Parser.parseModule source with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText tree
  | .error _ => false

#guard ["safe", "weak", "strong"].all fun name =>
  (Import.importTemporal profile.signature profile.libraries name source).isOk

private def checked := Elaborator.elaborate profile.libraries profile.signature tree
private def ρ := profile.signature.noRigid
private abbrev PhaseState := Kernel.State profile.signature.scope

private def state (phase : Int) : PhaseState
  | .int, _ => phase
  | .bool, _ => false

private def phaseOf (s : PhaseState) : Int := s .int ⟨"phase", rfl⟩

-- Build the same proof as `decide +kernel`, but let the enclosing
-- declaration's normal kernel check reduce it. This avoids both a second
-- evaluation in the elaborator and a synchronous auxiliary lemma per test.
private meta def decideCertificate : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.closeMainGoalUsing `certDecide fun goal _ => do
    Lean.Meta.mkDecideProof (← Lean.instantiateMVars goal)

local macro "certDecide" : tactic => `(tactic| run_tac decideCertificate)

private def step : Kernel.StepPredicate profile.signature.scope :=
  (checked >>= (·.stepPredicate "q_step")).toOption.get (by certDecide)
private def service : Kernel.StepPredicate profile.signature.scope :=
  (checked >>= (·.stepPredicate "service")).toOption.get (by certDecide)
private def observe : Elaborator.Observation profile.signature.scope :=
  let phase := Kernel.Term.flex (Γ := profile.signature.scope) (a := .int) ⟨"phase", rfl⟩
  Kernel.Term.enumeration [Kernel.Term.map Sum.inl phase]

private def safe : TemporalFormula profile.signature.scope :=
  (checked >>= (·.temporalFormula "safe")).toOption.get (by certDecide)
private def weak : TemporalFormula profile.signature.scope :=
  (checked >>= (·.temporalFormula "weak")).toOption.get (by certDecide)
private def strong : TemporalFormula profile.signature.scope :=
  (checked >>= (·.temporalFormula "strong")).toOption.get (by certDecide)

-- Reference semantics from the Quint branches and the documented temporal operators.
private def edge (a b : Int) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3)

private def safeRef (run : Behavior Int) : Prop :=
  run 0 = 0 ∧ ∀ i, edge (run i) (run (i + 1)) ∨ run (i + 1) = run i

private def recurringService (run : Behavior Int) : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ run j = 1 ∧ run (j + 1) = 3

private theorem step_iff (a b : Int) : (step.toAction ρ) (state a) (state b) ↔ edge a b := by
  change (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∨ ((a = 2 ∨ a = 3) ∧ b = 1)) ∨
    (a = 1 ∧ b = 3) ↔ edge a b
  simp only [edge, or_and_right, or_assoc]

private theorem visible_iff (s t : PhaseState) :
    (service.toAction ρ).angle (observe ρ) s t ↔ phaseOf s = 1 ∧ phaseOf t = 3 := by
  change (phaseOf s = 1 ∧ phaseOf t = 3) ∧
    [Sum.inl (β := Bool) (phaseOf t)] ≠ [.inl (phaseOf s)] ↔ _
  exact ⟨And.left, fun ⟨h, k⟩ => ⟨⟨h, k⟩, by simp [h, k]⟩⟩

private theorem enabled_iff (s : PhaseState) :
    ((service.toAction ρ).angle (observe ρ)).enabled s ↔ phaseOf s = 1 := by
  unfold Action.enabled
  simp only [visible_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨state 3, h, rfl⟩⟩

private theorem safe_iff (run : Behavior Int) :
    (safe.toFormula ρ).Sat (run.map state) ↔ safeRef run := by
  change (run 0 = 0 ∧
    ((TemporalFormula.alwaysBracket step observe).toFormula ρ).Sat (run.map state)) ↔ _
  rw [TemporalFormula.sat_alwaysBracket]
  simp only [safeRef, Behavior.map, step_iff]
  change (run 0 = 0 ∧ ∀ i, edge (run i) (run (i + 1)) ∨
    [Sum.inl (β := Bool) (run (i + 1))] = [.inl (run i)]) ↔ _
  simp only [List.cons.injEq, Sum.inl.injEq, and_true]

private theorem weak_iff (run : Behavior Int) :
    (weak.toFormula ρ).Sat (run.map state) ↔ safeRef run ∧
      ((∃ i, ∀ j, i ≤ j → run j = 1) → recurringService run) := by
  change (safe.toFormula ρ).Sat (run.map state) ∧
    ((TemporalFormula.weakFair service observe).toFormula ρ).Sat (run.map state) ↔ _
  rw [safe_iff, TemporalFormula.sat_weakFair]
  simp only [enabled_iff, visible_iff, recurringService, Behavior.map, phaseOf, state]

private theorem strong_iff (run : Behavior Int) :
    (strong.toFormula ρ).Sat (run.map state) ↔ safeRef run ∧
      ((∀ i, ∃ j, i ≤ j ∧ run j = 1) → recurringService run) := by
  change (safe.toFormula ρ).Sat (run.map state) ∧
    ((TemporalFormula.strongFair service observe).toFormula ρ).Sat (run.map state) ↔ _
  rw [safe_iff, TemporalFormula.sat_strongFair]
  simp only [enabled_iff, visible_iff, recurringService, Behavior.map, phaseOf, state]

-- One state of prefix followed by the two-state cycle (1, target), forever.
private def lasso (target : Int) : Behavior Int
  | 0 => 0
  | n + 1 => if n % 2 = 0 then 1 else target

private theorem lasso_safe (target : Int) (h : target = 2 ∨ target = 3) : safeRef (lasso target) := by
  refine ⟨rfl, fun i => Or.inl ?_⟩
  cases i with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n =>
    rcases h with rfl | rfl <;>
      by_cases even : n % 2 = 0 <;>
      simp [edge, lasso, even, show (n + 1) % 2 = 0 ↔ ¬ n % 2 = 0 by omega]

private theorem lasso_pair (target : Int) (i : Nat) :
    lasso target (2 * i + 1) = 1 ∧ lasso target (2 * i + 2) = target := by
  have even : 2 * i % 2 = 0 := by omega
  simp [lasso, even]

private theorem service_lasso :
    (weak.toFormula ρ).Sat ((lasso 3).map state) ∧
    (strong.toFormula ρ).Sat ((lasso 3).map state) := by
  have occurs : recurringService (lasso 3) := fun i => ⟨2 * i + 1, by omega, lasso_pair 3 i⟩
  exact ⟨(weak_iff _).mpr ⟨lasso_safe 3 (Or.inr rfl), fun _ => occurs⟩,
    (strong_iff _).mpr ⟨lasso_safe 3 (Or.inr rfl), fun _ => occurs⟩⟩

private theorem bypass_lasso :
    (weak.toFormula ρ).Sat ((lasso 2).map state) ∧
    ¬ (strong.toFormula ρ).Sat ((lasso 2).map state) := by
  constructor
  · refine (weak_iff _).mpr ⟨lasso_safe 2 (Or.inl rfl), ?_⟩
    rintro ⟨i, alwaysReady⟩
    have := alwaysReady (2 * i + 2) (by omega)
    rw [(lasso_pair 2 i).2] at this
    omega
  · intro fair
    have ready : ∀ i, ∃ j, i ≤ j ∧ lasso 2 j = 1 :=
      fun i => ⟨2 * i + 1, by omega, (lasso_pair 2 i).1⟩
    obtain ⟨j, _, _, serviced⟩ := (strong_iff _).mp fair |>.2 ready 0
    simp [lasso] at serviced
    split at serviced <;> omega

/-! ## Behaviors of the imported formulas against a typed reference system

`Phase` is the reference state type and `Next` the reference relation, one
constructor per Quint branch. `enc` sends each phase to the kernel state with
that integer phase; integers outside `0..3` encode nothing. Only `phase` is
declared, so the observation `phase` determines the kernel state, and the
full-observation specialization `Agreement.sat_iff_full` applies to the
imported `safe`. The imported `service` action and its `WF`/`SF` clauses go
through `AngleAgreement`. -/

namespace ServiceCycleBehaviors

inductive Phase where
  | start
  | ready
  | bypass
  | served
  deriving DecidableEq

def Phase.code : Phase → Int
  | .start => 0
  | .ready => 1
  | .bypass => 2
  | .served => 3

/-- The reference steps, one per Quint branch. -/
inductive Next : Phase → Phase → Prop
  | begin : Next .start .ready
  | skip : Next .ready .bypass
  | rejoin : Next .bypass .ready
  | finish : Next .served .ready
  | serve : Next .ready .served

/-- The reference `service` action. -/
def Serve (s t : Phase) : Prop := s = .ready ∧ t = .served

private def enc (p : Phase) : PhaseState := state p.code

private def atStart : Kernel.StatePredicate profile.signature.scope :=
  (checked >>= (·.statePredicate "atStart")).toOption.get (by certDecide)

/-- `phase` is the only declared variable. -/
private theorem state_phaseOf (σ : PhaseState) : state (phaseOf σ) = σ := by
  funext a ⟨name, hname⟩
  have key := hname
  simp only [profile, Import.Profile.quintApalache0624, List.lookup] at key
  cases a <;> cases e : name == "phase" <;> simp only [e] at key <;>
    first
    | exact absurd key (by decide)
    | (obtain rfl := beq_iff_eq.mp e; rfl)

private theorem enc_injective : Function.Injective enc := by
  intro s t h
  have := congrArg phaseOf h
  cases s <;> cases t <;> first | rfl | exact absurd this (by decide)

private theorem observe_full ⦃σ τ : PhaseState⦄ (h : observe ρ σ = observe ρ τ) : σ = τ := by
  change [Sum.inl (β := Bool) (phaseOf σ)] = [.inl (phaseOf τ)] at h
  simp only [List.cons.injEq, Sum.inl.injEq, and_true] at h
  rw [← state_phaseOf σ, ← state_phaseOf τ, h]

private theorem encoded {σ : PhaseState} (h : 0 ≤ phaseOf σ ∧ phaseOf σ ≤ 3) : ∃ p, enc p = σ := by
  rw [← state_phaseOf σ]
  obtain ⟨h₀, h₃⟩ := h
  rcases (by omega : phaseOf σ = 0 ∨ phaseOf σ = 1 ∨ phaseOf σ = 2 ∨ phaseOf σ = 3)
    with e | e | e | e <;> rw [e]
  exacts [⟨.start, rfl⟩, ⟨.ready, rfl⟩, ⟨.bypass, rfl⟩, ⟨.served, rfl⟩]

private theorem next_iff (s t : Phase) : Next s t ↔ edge s.code t.code := by
  constructor
  · intro h
    cases h <;> simp [edge, Phase.code]
  · intro h
    cases s <;> cases t <;> simp [edge, Phase.code] at h ⊢ <;> constructor

theorem agreement : Kernel.Agreement ρ atStart step enc (· = .start) Next where
  init_iff s := by
    change s = .start ↔ s.code = 0
    cases s <;> simp [Phase.code]
  step_iff s t := by rw [next_iff, enc, enc, step_iff]

theorem closed : Kernel.Closed ρ atStart step enc where
  init σ h := encoded (by change phaseOf σ = 0 at h; omega)
  step s τ h := by
    rw [← state_phaseOf τ, enc, step_iff] at h
    exact encoded (by unfold edge at h; omega)

/-- The imported `safe` (`atStart /\ [][step]_phase`) has exactly the
encodings of reference behaviors of `Init /\ [][Next]_id`. -/
theorem safe_behaviors (σ : Behavior PhaseState) :
    (safe.toFormula ρ).Sat σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ :=
  agreement.sat_iff_full closed enc_injective observe_full σ

/-- The visible `service` steps between encoded states are the reference
`⟨Serve⟩_id` steps, and they stay encoded, so enabledness agrees too. -/
theorem serve_agreement : Kernel.AngleAgreement ρ service observe enc Serve id := by
  refine .of_closed (fun s t => ?_) (fun s τ h => ?_)
  · rw [visible_iff]
    change s.code = 1 ∧ t.code = 3 ↔ (s = .ready ∧ t = .served) ∧ ¬t = s
    cases s <;> cases t <;> simp [Phase.code]
  · rw [visible_iff] at h
    exact encoded (by omega)

private theorem conj_behaviors {K L : Behavior PhaseState → Prop} {R M : Behavior Phase → Prop}
    (safety : ∀ σ, K σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧ R τ)
    (live : ∀ τ : Behavior Phase, L (τ.map enc) ↔ M τ) (σ : Behavior PhaseState) :
    K σ ∧ L σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧ R τ ∧ M τ := by
  constructor
  · rintro ⟨hK, hL⟩
    obtain ⟨τ, rfl, hR⟩ := (safety _).1 hK
    exact ⟨τ, rfl, hR, (live τ).1 hL⟩
  · rintro ⟨τ, rfl, hR, hM⟩
    exact ⟨(safety _).2 ⟨τ, rfl, hR⟩, (live τ).2 hM⟩

/-- The imported `weak` has exactly the encodings of reference behaviors of
`Init /\ [][Next]_id /\ WF_id(Serve)`. -/
theorem weak_behaviors (σ : Behavior PhaseState) :
    (weak.toFormula ρ).Sat σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧
        (Formula.weakFair Serve id).Sat τ :=
  conj_behaviors safe_behaviors serve_agreement.weakFair_map_iff σ

/-- The imported `strong` has exactly the encodings of reference behaviors of
`Init /\ [][Next]_id /\ SF_id(Serve)`. -/
theorem strong_behaviors (σ : Behavior PhaseState) :
    (strong.toFormula ρ).Sat σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧
        (Formula.strongFair Serve id).Sat τ :=
  conj_behaviors safe_behaviors serve_agreement.strongFair_map_iff σ

/-- The decoded reference behavior is unique. -/
theorem safe_unique {σ : Behavior PhaseState} (h : (safe.toFormula ρ).Sat σ) :
    ∃ τ : Behavior Phase, (τ.map enc = σ ∧
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ) ∧
      ∀ τ' : Behavior Phase, τ'.map enc = σ → τ' = τ :=
  (agreement.sat_iff_existsUnique (.of_full enc_injective observe_full)
    (closed.bracketClosed observe_full) enc_injective σ).1 h

end ServiceCycleBehaviors

/-! ## The compiled DataElab formula of `safe`, certified against its resolved input

The native importer above elaborates `safe` with its own kernel elaborator. The
same exact bytes also go through the resolver and the compiled
`DataElab.Temporal.lowerFormula`, the path the pass-to-reference safety
certificate checks (`PassReference.Quint.lowerSafetyCertified`). The registry
links the six `EXTENDS` names; `:=` resolves to the pinned Apalache excerpt.

* **Compiled** (at elaboration time): the parser, `resolveWith .levelSyntax`,
  `lowerFormula` and the certificate check run on the bytes. `by_elab` quotes
  the certificate's resolved input and the compiled form.
* **Kernel**: the quoted input certifies the quoted form (`decide`); its parts
  are read from the quoted `safe` body (`decide`); its definition bodies are
  the units of `tree`, which the parser `#guard` above matches against the
  bytes and which the native elaborator elaborates (`rfl`). The formula is then
  the reference `safety` formula by `SpecInput.certifies_toFormula`, and on
  encoded `Phase` behaviors it agrees with the reference system and with the
  native import through `safe_behaviors`.

The resolver's reference table and binding records are compiled outputs that
the kernel takes as the input; the parser is `partial`. -/

namespace ServiceCycleCertified

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open ServiceCycleBehaviors (Phase Next)

meta section

open Lean Elab Term

private def text : String := include_str "ServiceCycle.tla"

/-- The pinned `strong` line, after which the authored fairness-clause
regressions append one definition (unit 10). -/
private def strongLine : String := "strong == safe /\\ SF_phase(service)\n"

/-- An appended definition `both == body`, typed as the exporter types its
temporal definitions. Authored for the regression, not emitted by Quint. -/
private def appended (body : String) : String :=
  "\n(*\n  @type: (() => Bool);\n*)\nboth == " ++ body ++ "\n"

/-- The exact export bytes, or one edit of them that must apply. -/
private def edited (mutation : String) : TermElabM String := do
  let (old, new) ← match mutation with
    | "none" => return text
    | "guard" => pure ("service == phase = 1 /\\ phase' := 3", "service == phase = 2 /\\ phase' := 3")
    | "endpoint" => pure ("safe == atStart /\\ []([step]_phase)", "safe == atStart /\\ []([service]_phase)")
    | "action" => pure ("WF_phase(service)", "WF_phase(step)")
    | "subscript" => pure ("WF_phase(service)", "WF_<<phase, phase>>(service)")
    | "stutter" => pure ("service == phase = 1 /\\ phase' := 3", "service == phase = 0 /\\ phase' := 0")
    | "atStart" => pure ("weak == safe /\\ WF_phase(service)", "weak == atStart /\\ WF_phase(service)")
    -- Authored regressions (not Quint output): append unit 10 after the pinned `strong`.
    | "both" => pure (strongLine, strongLine ++ appended "safe /\\ WF_phase(step) /\\ SF_phase(service)")
    | "bothSubscripts" =>
      pure (strongLine, strongLine ++ appended "safe /\\ WF_phase(step) /\\ SF_<<phase, phase>>(service)")
    | _ => throwError "unknown mutation {mutation}"
  let result := text.replace old new
  if result == text then throwError "mutation {mutation} does not apply"
  return result

/-- Parse, resolve and run the certified compiled lowering of unit 6, `safe`. -/
private def certifiedSafe (mutation : String) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedSpec checked signature (.declared ⟨"ServiceCycle", [.unit 6]⟩)) := do
  let .ok module := Surface.Parser.parseModule (← edited mutation) | throwError "{mutation}: parse failed"
  match Quint.lowerSafetyCertified signature "ServiceCycle" module 6 with
  | .error _ => throwError "{mutation}: resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "{mutation}: no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitInput (mutation : String) : TermElabM Lean.Expr := do
  quoteSpecInput (← certifiedSafe mutation).2.input

private def emitForm (mutation : String) : TermElabM Lean.Expr := do
  quoteForm (← certifiedSafe mutation).2.formula.form

/-- The certified form of `safe` with its observation emptied. -/
private def emitUnobserved : TermElabM Lean.Expr := do
  let .binary op (.state init) (.alwaysBracket next _) := (← certifiedSafe "none").2.formula.form
    | throwError "unexpected form"
  return node ``DataElab.Temporal.Form.binary #[toExpr op,
    node ``DataElab.Temporal.Form.state #[← quotePredicate init],
    node ``DataElab.Temporal.Form.alwaysBracket #[← quotePredicate next, ← quoteObservation []]]

/-- Lower unit `unit` of the export with the `Apalache` link replaced by the
parsed `apalache` at `id`: `some true` with a certificate, `some false`
without, `none` if resolution or lowering fails. -/
private def withApalache (id : ModuleId) (apalache : String) (unit : Nat := 6) : Option Bool := do
  let .ok module := Surface.Parser.parseModule text | none
  let .ok decoy := Surface.Parser.parseModule apalache | none
  let imports := Quint.imports.map fun (name, target) => (name, if name = "Apalache" then id else target)
  let registry := ("ServiceCycle", .parsed module imports) :: (id, .parsed decoy []) ::
    Quint.libraries.filter (·.1 != apalacheId)
  let .ok checked := resolveWith .levelSyntax registry "ServiceCycle" | none
  let .ok (_, certificate) := lowerSpecCertified checked (IntegerSource.levels checked) signature 64
    (.declared ⟨"ServiceCycle", [.unit unit]⟩) | none
  return certificate.isSome

end

/-! ### Compiled controls -/

private def excerpt (body : String) : String := "---- MODULE Apalache ----\n" ++ body ++ "\n====\n"

-- The excerpt is the first unit of the pinned `Apalache.tla`, as the parser reads it.
#guard match Surface.Parser.parseModule (excerpt "__x := __e == __x = __e") with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText Quint.apalacheModule
  | .error _ => false

-- Through the library registry, `safe` is certified.
#guard withApalache apalacheId (excerpt "__x := __e == __x = __e") == some true
-- A decoy `:=` linked at the pinned identity: the compiled lowering follows its
-- body, emits `/=`, and the certificate refuses it.
#guard withApalache apalacheId (excerpt "__x := __e == __x /= __e") == some false
-- The pinned body at another identity: `:=` is not the admitted declaration.
#guard withApalache "elsewhere/Apalache" (excerpt "__x := __e == __x = __e") == some false
-- `weak` and `strong` add fairness: no safety certificate (the fairness certificate is below).
#guard withApalache apalacheId (excerpt "__x := __e == __x = __e") 8 == some false
#guard withApalache apalacheId (excerpt "__x := __e == __x = __e") 9 == some false

/-! ### Quoted compiled outputs -/

private noncomputable def safeInput : SpecInput := by_elab emitInput "none"
private noncomputable def safeForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm "none"
private noncomputable def guardInput : SpecInput := by_elab emitInput "guard"
private noncomputable def guardForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm "guard"
private noncomputable def serviceInput : SpecInput := by_elab emitInput "endpoint"
private noncomputable def serviceForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm "endpoint"
private noncomputable def unobserved : DataElab.Temporal.Form noPrimitives := by_elab emitUnobserved

private def root : ModuleId := "ServiceCycle"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩
private def phaseId : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩

theorem safe_certified : safeInput.certifies safeForm = true := by certDecide

/-- The kernel reads the endpoints from the quoted `safe` body: `Init` is
`atStart` (unit 3), `Next` is `step` (unit 4), the subscript is `phase`, and
the first `:=` of `step` resolves to the pinned Apalache declaration. -/
theorem safe_parts : SpecInput.parts safeInput.spec =
    some (safeInput.init, safeInput.next, safeInput.subscript) ∧
    safeInput.init = unit 3 ∧ safeInput.next = unit 4 ∧ safeInput.subscript.length = 1 ∧
    safeInput.spec.target [.unit 4, .body, .operand 0, .operand 0, .operand 0, .operand 1] =
      some (.declared apalacheAssign) := by
  certDecide

private def unitBody : Surface.ModuleUnit → Option Surface.Expr
  | .definition (.operator _ _ body) => some body
  | _ => none

/-- The certificate's input is `tree`: the selected body is unit 6 of `tree`,
and each recorded definition is the unit of `tree` at its home. -/
theorem safe_input_tree : some safeInput.spec.body = (tree.units[6]?).bind unitBody ∧
    safeInput.spec.home = ⟨root, [.unit 6]⟩ ∧
    safeInput.definitions = tree.units.zipIdx.filterMap fun (u, i) =>
      (unitBody u).map fun body => (unit i, ⟨root, [.unit i]⟩, body) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Meaning, derived from the general theorem -/

/-- The reference index of each phase. -/
def _root_.ServiceCycleBehaviors.Phase.index : Phase → Nat
  | .start => 0
  | .ready => 1
  | .bypass => 2
  | .served => 3

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

private noncomputable def isPhase (ops : DataOperations V) (B : Booleans V) (s : BindingId → V) (n : Nat) : V :=
  B.ofProp (s phaseId = ops.numeral n)

/-- The reference meanings, as `SpecInput.denoteParts` computes them. -/
private noncomputable def initMeaning (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current _ => isPhase ops B current 0

private noncomputable def nextMeaning (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current next =>
    Logic.or.eval B
      (Logic.or.eval B
        (Logic.or.eval B
          (Logic.and.eval B (isPhase ops B current 0) (isPhase ops B next 1))
          (Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 2)))
        (Logic.and.eval B (Logic.or.eval B (isPhase ops B current 2) (isPhase ops B current 3))
          (isPhase ops B next 1)))
      (Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 3))

private def read : Meaning V := fun current _ => current phaseId

/-- The compiled formula is the reference safety formula, by the general theorem. -/
private theorem formula_of_certified {input : SpecInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next : Meaning V} {observation : List (Meaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation)) :
    form.toFormula I rigid = safety I.booleans init next observation := by
  obtain ⟨init', next', observation', parts', equal⟩ := SpecInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

theorem safe_formula : safeForm.toFormula I rigid =
    safety I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read] :=
  formula_of_certified I rigid safe_certified rfl

/-- One step of `step`, as propositions on the `phase` value. -/
def NextStep (s t : BindingId → V) : Prop :=
  let at_ (u : BindingId → V) (n : Nat) := u phaseId = I.data.numeral n
  (((at_ s 0 ∧ at_ t 1) ∨ (at_ s 1 ∧ at_ t 2)) ∨ ((at_ s 2 ∨ at_ s 3) ∧ at_ t 1)) ∨ (at_ s 1 ∧ at_ t 3)

private theorem holds_isPhase (s : BindingId → V) (n : Nat) :
    I.booleans.holds (isPhase I.data I.booleans s n) ↔ s phaseId = I.data.numeral n :=
  Booleans.holds_ofProp _ _

private theorem holds_next (s t : BindingId → V) :
    I.booleans.holds (nextMeaning I.data I.booleans s t) ↔ NextStep I s t := by
  simp only [nextMeaning, isPhase, eval_ofProp, Booleans.holds_ofProp, Logic.holds, NextStep]

/-- Every kernel behavior of the certified formula keeps `phase` at one of the
four phase numerals: the Core invariance rule on the reference formula. -/
theorem safe_invariant :
    (safeForm.toFormula I rigid).Entails
      (.always (.state fun s => ∃ p : Phase, s phaseId = I.data.numeral p.index)) := by
  rw [safe_formula]
  refine safety_invariant (fun s h => ⟨.start, (holds_isPhase I s 0).mp h⟩) ?_
  intro s t inv step
  rcases step with step | step
  · rcases (holds_next I s t).mp step with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩
    exacts [⟨.ready, h⟩, ⟨.bypass, h⟩, ⟨.ready, h⟩, ⟨.served, h⟩]
  · simp only [Action.unchanged, Action.prime, Action.current, read, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at step
    rw [step]
    exact inv

/-- Each phase, as the valuation whose `phase` is its numeral. -/
noncomputable def encode (p : Phase) : BindingId → V := fun _ => I.data.numeral p.index

private theorem reference_sat_iff (τ : Behavior Phase) :
    (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ↔
      τ 0 = .start ∧ ∀ j, Next (τ j) (τ (j + 1)) ∨ τ (j + 1) = τ j := by
  simp only [Formula.Sat, Formula.Holds, Action.bracket, Action.unchanged, Action.prime,
    Action.current, Nat.zero_le, true_implies, id]

/-- With distinct numerals, the certified formula holds on an encoded behavior
exactly when the `Phase` behavior satisfies the reference `Init /\ [][Next]_id`. -/
theorem safe_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (safeForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ := by
  have code : ∀ p n, encode I p phaseId = I.data.numeral n ↔ p.index = n := fun _ _ =>
    distinct.eq_iff
  have same : ∀ p q, encode I q phaseId = encode I p phaseId ↔ q = p := fun p q => by
    rw [encode, encode, distinct.eq_iff]
    cases p <;> cases q <;> simp [Phase.index]
  have step : ∀ p q, NextStep I (encode I p) (encode I q) ↔ Next p q := fun p q => by
    rw [ServiceCycleBehaviors.next_iff]
    simp only [NextStep, code]
    cases p <;> cases q <;> simp [Phase.index, Phase.code, edge]
  rw [safe_formula, safety_sat_iff, reference_sat_iff]
  simp only [Behavior.map, initMeaning, holds_isPhase, holds_next, read, List.map_cons, List.map_nil,
    List.cons.injEq, and_true, code, step, same]
  cases τ 0 <;> simp [Phase.index]

/-- The two pipelines agree: on every encoded behavior, the certified compiled
formula holds exactly when the natively imported `safe` holds, by
`safe_behaviors`. -/
theorem safe_agrees_native (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (safeForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (safe.toFormula ρ).Sat (τ.map ServiceCycleBehaviors.enc) := by
  rw [safe_map_iff I rigid distinct, ServiceCycleBehaviors.safe_behaviors]
  constructor
  · exact fun h => ⟨τ, rfl, h⟩
  · rintro ⟨τ', h, reference⟩
    obtain rfl : τ' = τ := funext fun i => ServiceCycleBehaviors.enc_injective (congrFun h i)
    exact reference

/-- Stuttering control: staying at `start` forever satisfies the certified
formula, although no step is a `step` step. -/
theorem safe_stutter : (safeForm.toFormula I rigid).Sat (Behavior.map (encode I) fun _ => Phase.start) := by
  rw [safe_formula, safety_sat_iff]
  exact ⟨(holds_isPhase I _ 0).mpr rfl, fun _ => .inr rfl⟩

/-- Observation-change control: a first step from `start` to `bypass` changes
`phase` and is no `step` step, so the certified formula rejects it. -/
theorem safe_rejects_jump (distinct : Function.Injective I.data.numeral) :
    ¬ (safeForm.toFormula I rigid).Sat
      (Behavior.map (encode I) fun j => if j = 0 then Phase.start else Phase.bypass) := by
  intro h
  rcases ((reference_sat_iff _).mp ((safe_map_iff I rigid distinct _).mp h)).2 0 with step | same
  · simp only [↓reduceIte, Nat.add_one_ne_zero] at step
    cases step
  · simp at same

end Meaning

/-! ### Kernel controls: the checked formula is bound to its endpoints, guards and observation -/

/-- Retarget the reference at `path` to `id`. -/
private def retarget (path : Path) (id : BindingId) (input : SpecInput) : SpecInput :=
  { input with spec := { input.spec with references := input.spec.references.map fun (at_, reference) =>
      if at_ = path then (at_, { reference with target := id }) else (at_, reference) } }

/-- A different selected endpoint: the resolved input of
`safe == atStart /\ []([service]_phase)` reads `Next` as `service`, and
rejects the checked `safe` form; the two certificates do not cross; and the
`safe` input with `Next` read as `service`, or `Init` read as `step`, rejects it too. -/
example : serviceInput.next = unit 2 ∧ serviceInput.certifies safeForm = false ∧
    safeInput.certifies serviceForm = false := by certDecide
example : { safeInput with next := unit 2 }.certifies safeForm = false := by certDecide
example : { safeInput with init := unit 4 }.certifies safeForm = false := by certDecide

/-- A different guard: with `service == phase = 2 /\ phase' := 3`, the resolved
input rejects the checked `safe` form, and the other way round. -/
example : guardInput.certifies safeForm = false := by certDecide
example : safeInput.certifies guardForm = false := by certDecide

/-- `:=` resolved to the built-in `/=` instead of the pinned Apalache declaration. -/
example : (retarget [.unit 4, .body, .operand 0, .operand 0, .operand 0, .operand 1]
    (.builtin (.symbol .infix "/=")) safeInput).certifies safeForm = false := by certDecide

/-- Stuttering: the checked form with an empty observation, which makes every
step a stutter step, is rejected. -/
example : safeInput.certifies unobserved = false := by certDecide

end ServiceCycleCertified

/-! ## The compiled DataElab formulas of `weak` and `strong`, certified against their resolved input

`weak == safe /\ WF_phase(service)` and `strong == safe /\ SF_phase(service)`
go through the same resolver and compiled `lowerFormula` as `safe` above, then
through the fairness certificate (`PassReference.Quint.lowerFairCertified`).
The certificate reuses the safety certificate for `safe` unchanged, checks the
fairness action against `service` and the fairness subscript against `phase`.

* **Compiled**: the parser, `resolveWith .levelSyntax`, `lowerFormula` and the
  check run on the exact bytes; `by_elab` quotes the input and the form.
* **Kernel**: `decide` on the quoted terms; the embedded safety input is
  `safeInput` itself and the selected bodies are units of `tree` (`rfl`).
  The formulas are the reference `fairSpec` by `FairInput.certifies_toFormula`,
  and on encoded `Phase` behaviors they agree with the typed reference
  `Init /\ [][Next]_id /\ WF_id(Serve)` (resp. `SF_id(Serve)`) and with the
  native `weak_behaviors` / `strong_behaviors`.

Only this shape is certified; the parser, the resolver and the exporter stay
outside the theorem, as for `safe`. -/

namespace ServiceCycleFair

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open ServiceCycleBehaviors (Phase Next Serve)
open ServiceCycleCertified

meta section

open Lean Elab Term

/-- Parse, resolve and run the certified compiled fairness lowering of `unit`. -/
private def certifiedFair (mutation : String) (unit : Nat) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedFair checked signature (.declared ⟨"ServiceCycle", [.unit unit]⟩)) := do
  let .ok module := Surface.Parser.parseModule (← ServiceCycleCertified.edited mutation)
    | throwError "{mutation}: parse failed"
  match Quint.lowerFairCertified signature "ServiceCycle" module unit with
  | .error _ => throwError "{mutation}: resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "{mutation}: no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitFairInput (mutation : String) (unit : Nat) : TermElabM Lean.Expr := do
  quoteFairInput (← certifiedFair mutation unit).2.input

private def emitFairForm (mutation : String) (unit : Nat) : TermElabM Lean.Expr := do
  quoteFairForm (← certifiedFair mutation unit).2.formula.form

/-- The certified form of `weak` with its fairness observation emptied. -/
private def emitFairUnobserved : TermElabM Lean.Expr := do
  let .binary op safe (.fairness _ p _) := (← certifiedFair "none" 8).2.formula.form
    | throwError "unexpected form"
  return node ``DataElab.Temporal.Form.binary #[toExpr op, ← quoteForm safe,
    node ``DataElab.Temporal.Form.fairness #[quoteFairness .weak, ← quotePredicate p, ← quoteObservation []]]

/-- Lower unit `unit` of the (edited) export through the fairness certificate:
`some true` with a certificate, `some false` without, `none` if parsing,
resolution or lowering fails. -/
private def fairStatus (old new : String) (unit : Nat) : Option Bool := do
  let .ok module := Surface.Parser.parseModule (ServiceCycleCertified.text.replace old new) | none
  let .ok ⟨_, _, certificate⟩ := Quint.lowerFairCertified signature "ServiceCycle" module unit | none
  return certificate.isSome

end

/-! ### Compiled controls -/

-- The pinned `weak` and `strong` are certified.
#guard fairStatus "" "" 8 == some true
#guard fairStatus "" "" 9 == some true
-- `safe` has no fairness conjunct; `q_step` is an action: no fairness certificate.
#guard fairStatus "" "" 6 == some false
-- The left conjunct must be a certified safety definition: `atStart` is not.
#guard fairStatus "weak == safe /\\ WF_phase(service)" "weak == atStart /\\ WF_phase(service)" 8 ==
  some false
-- A second fairness conjunct is outside the one-clause shape (the
-- fairness-clause certificate below admits it).
#guard fairStatus "strong == safe /\\ SF_phase(service)"
  "strong == (safe /\\ WF_phase(service)) /\\ SF_phase(service)" 9 == some false
-- Fairness of an inline action is outside the shape.
#guard fairStatus "WF_phase(service)" "WF_phase(phase = 1 /\\ phase' := 3)" 8 == some false

/-! ### Quoted compiled outputs -/

private noncomputable def weakInput : FairInput := by_elab emitFairInput "none" 8
private noncomputable def weakForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "none" 8
private noncomputable def strongInput : FairInput := by_elab emitFairInput "none" 9
private noncomputable def strongForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "none" 9
private noncomputable def actionInput : FairInput := by_elab emitFairInput "action" 8
private noncomputable def actionForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "action" 8
private noncomputable def subscriptInput : FairInput := by_elab emitFairInput "subscript" 8
private noncomputable def subscriptForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitFairForm "subscript" 8
private noncomputable def endpointInput : FairInput := by_elab emitFairInput "endpoint" 8
private noncomputable def endpointForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "endpoint" 8
private noncomputable def guardWeakInput : FairInput := by_elab emitFairInput "guard" 8
private noncomputable def guardWeakForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "guard" 8
private noncomputable def stutterInput : FairInput := by_elab emitFairInput "stutter" 8
private noncomputable def stutterForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "stutter" 8
private noncomputable def unobservedFair : DataElab.Temporal.Form noPrimitives := by_elab emitFairUnobserved

private def root : ModuleId := "ServiceCycle"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩

theorem weak_certified : weakInput.certifies weakForm = true := by certDecide
theorem strong_certified : strongInput.certifies strongForm = true := by certDecide

/-- The kernel reads the parts from the quoted bodies: `Safe` is `safe`
(unit 6), the action is `service` (unit 2), the subscript is the single
component `phase`, and the kinds are `WF` and `SF`. -/
theorem fair_parts :
    weakInput.safe = unit 6 ∧ weakInput.action = unit 2 ∧ weakInput.subscript.length = 1 ∧
    sameFairness weakInput.kind .weak = true ∧
    strongInput.safe = unit 6 ∧ strongInput.action = unit 2 ∧ strongInput.subscript.length = 1 ∧
    sameFairness strongInput.kind .strong = true ∧
    ((FairInput.parts weakInput.spec).map fun (safe, _, action, subscript) => (safe, action, subscript)) =
      some (weakInput.safe, weakInput.action, weakInput.subscript) := by
  certDecide

/-- The fairness certificates embed the safety certificate's input for `safe`
unchanged, and their selected bodies are units 8 and 9 of `tree`. -/
theorem fair_input_tree : weakInput.safety = safeInput ∧ strongInput.safety = safeInput ∧
    some weakInput.spec.body = (tree.units[8]?).bind unitBody ∧ weakInput.spec.home = ⟨root, [.unit 8]⟩ ∧
    some strongInput.spec.body = (tree.units[9]?).bind unitBody ∧
    strongInput.spec.home = ⟨root, [.unit 9]⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Meaning, derived from the general theorem -/

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

private noncomputable def serviceMeaning (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current next => Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 3)

/-- The compiled formula is the reference formula, by the general theorem. -/
private theorem formula_of_certified {input : FairInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next action : Meaning V}
    {observation fairObservation : List (Meaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation, action, fairObservation)) :
    form.toFormula I rigid = fairSpec I.booleans input.kind init next observation action fairObservation := by
  obtain ⟨_, _, _, _, _, parts', equal⟩ := FairInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

theorem weak_formula : weakForm.toFormula I rigid =
    fairSpec I.booleans .weak (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      (serviceMeaning I.data I.booleans) [read] :=
  formula_of_certified I rigid weak_certified rfl

theorem strong_formula : strongForm.toFormula I rigid =
    fairSpec I.booleans .strong (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      (serviceMeaning I.data I.booleans) [read] :=
  formula_of_certified I rigid strong_certified rfl

private theorem holds_service (s t : BindingId → V) :
    I.booleans.holds (serviceMeaning I.data I.booleans s t) ↔
      s phaseId = I.data.numeral 1 ∧ t phaseId = I.data.numeral 3 := by
  simp only [serviceMeaning, isPhase, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

/-- `⟨service⟩_phase` between encoded states is the reference `⟨Serve⟩_id`. -/
private theorem serve_step (distinct : Function.Injective I.data.numeral) (p q : Phase) :
    fairStep I.booleans (serviceMeaning I.data I.booleans) [read] (encode I p) (encode I q) ↔
      Action.angle Serve id p q := by
  simp only [fairStep, holds_service, subscriptValue, ServiceCycleCertified.read, encode, List.map_cons, List.map_nil, ne_eq,
    List.cons.injEq, and_true, distinct.eq_iff, Action.angle, Action.unchanged, Action.prime,
    Action.current, Serve, id]
  cases p <;> cases q <;> simp [Phase.index]

/-- `ENABLED ⟨service⟩_phase` at an encoded state is `ENABLED ⟨Serve⟩_id`.
The kernel successor ranges over every valuation, not only encoded ones. -/
private theorem serve_enabled (distinct : Function.Injective I.data.numeral) (p : Phase) :
    fairEnabled I.booleans (serviceMeaning I.data I.booleans) [read] (encode I p) ↔
      (Action.angle Serve id).enabled p := by
  constructor
  · rintro ⟨t, step, _⟩
    rw [holds_service] at step
    have ready : p = .ready := by
      have := distinct step.1
      cases p <;> simp_all [Phase.index]
    exact ⟨.served, by subst ready; simp [Action.angle, Action.unchanged, Action.prime, Action.current,
      Serve]⟩
  · rintro ⟨q, step⟩
    exact ⟨encode I q, (serve_step I distinct p q).mpr step⟩

private theorem fair_map_iff (distinct : Function.Injective I.data.numeral) (kind : Surface.Fairness)
    (τ : Behavior Phase) :
    (fairClause I.booleans kind (serviceMeaning I.data I.booleans) [read]).Sat (τ.map (encode I)) ↔
      (fairPremise kind fun j => (Action.angle Serve id).enabled (τ j)) →
        ∀ i, ∃ j, i ≤ j ∧ Action.angle Serve id (τ j) (τ (j + 1)) := by
  rw [fairClause_sat_iff]
  simp only [Behavior.map, serve_enabled I distinct, serve_step I distinct]

/-- With distinct numerals, the certified `weak` holds on an encoded behavior
exactly when the `Phase` behavior satisfies `Init /\ [][Next]_id /\ WF_id(Serve)`. -/
theorem weak_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (weakForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧
        (Formula.weakFair Serve id).Sat τ := by
  have safe := safe_map_iff I rigid distinct τ
  rw [safe_formula] at safe
  rw [weak_formula]
  refine and_congr safe ((fair_map_iff I distinct .weak τ).trans ?_)
  rw [Formula.Sat, Formula.holds_weakFair]
  simp only [fairPremise, Nat.zero_le, true_and, true_implies]

/-- The same for the certified `strong` and `SF_id(Serve)`. -/
theorem strong_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (strongForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧
        (Formula.strongFair Serve id).Sat τ := by
  have safe := safe_map_iff I rigid distinct τ
  rw [safe_formula] at safe
  rw [strong_formula]
  refine and_congr safe ((fair_map_iff I distinct .strong τ).trans ?_)
  rw [Formula.Sat, Formula.holds_strongFair]
  simp only [fairPremise, Nat.zero_le, true_implies]

/-- The two pipelines agree: on every encoded behavior, the certified compiled
`weak` holds exactly when the natively imported `weak` holds, by `weak_behaviors`. -/
theorem weak_agrees_native (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (weakForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (weak.toFormula ρ).Sat (τ.map ServiceCycleBehaviors.enc) := by
  rw [weak_map_iff I rigid distinct, ServiceCycleBehaviors.weak_behaviors]
  constructor
  · exact fun ⟨s, f⟩ => ⟨τ, rfl, s, f⟩
  · rintro ⟨τ', h, s, f⟩
    obtain rfl : τ' = τ := funext fun i => ServiceCycleBehaviors.enc_injective (congrFun h i)
    exact ⟨s, f⟩

/-- The same for `strong`, by `strong_behaviors`. -/
theorem strong_agrees_native (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (strongForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (strong.toFormula ρ).Sat (τ.map ServiceCycleBehaviors.enc) := by
  rw [strong_map_iff I rigid distinct, ServiceCycleBehaviors.strong_behaviors]
  constructor
  · exact fun ⟨s, f⟩ => ⟨τ, rfl, s, f⟩
  · rintro ⟨τ', h, s, f⟩
    obtain rfl : τ' = τ := funext fun i => ServiceCycleBehaviors.enc_injective (congrFun h i)
    exact ⟨s, f⟩

/-! ### Weak versus strong: the bypass cycle -/

/-- `start`, then `ready`, `bypass`, `ready`, `bypass`, … forever: `service` is
enabled infinitely often but never continuously, and never taken. -/
def bypassRun : Behavior Phase
  | 0 => .start
  | n + 1 => if n % 2 = 0 then .ready else .bypass

private theorem bypassRun_enc : bypassRun.map ServiceCycleBehaviors.enc = (lasso 2).map state := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    by_cases h : n % 2 = 0 <;>
      simp [bypassRun, lasso, h, Behavior.map, ServiceCycleBehaviors.enc, ServiceCycleBehaviors.Phase.code]

/-- The certified `weak` accepts the bypass cycle and the certified `strong`
rejects it (through the native `bypass_lasso`). -/
theorem bypass_weak_not_strong (distinct : Function.Injective I.data.numeral) :
    (weakForm.toFormula I rigid).Sat (bypassRun.map (encode I)) ∧
      ¬ (strongForm.toFormula I rigid).Sat (bypassRun.map (encode I)) := by
  rw [weak_agrees_native I rigid distinct, strong_agrees_native I rigid distinct, bypassRun_enc]
  exact bypass_lasso

/-! ### The fairness subscript: staying `ready` -/

/-- `start`, then `ready` forever: `⟨service⟩_phase` is enabled continuously
and never taken. -/
def stuckRun : Behavior Phase := fun j => if j = 0 then .start else .ready

/-- The certified `weak` rejects staying `ready`. -/
theorem weak_rejects_stuck (distinct : Function.Injective I.data.numeral) :
    ¬ (weakForm.toFormula I rigid).Sat (stuckRun.map (encode I)) := by
  rw [weak_map_iff I rigid distinct]
  rintro ⟨_, fair⟩
  rw [Formula.Sat, Formula.holds_weakFair] at fair
  have enabled : ∀ j, 1 ≤ j → (Action.angle Serve id).enabled (stuckRun j) := fun j hj =>
    ⟨.served, by simp [stuckRun, show j ≠ 0 by omega, Action.angle, Action.unchanged, Action.prime,
      Action.current, Serve]⟩
  obtain ⟨j, -, step⟩ := fair ⟨1, Nat.zero_le _, enabled⟩ 0 (Nat.zero_le _)
  simp [stuckRun, Action.angle, Serve] at step

/-- With the fairness subscript emptied, `⟨service⟩_<<>>` is never enabled,
so the reference formula accepts staying `ready`: the subscript is load-bearing. -/
theorem unobserved_accepts_stuck (distinct : Function.Injective I.data.numeral) :
    (fairSpec I.booleans .weak (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      (serviceMeaning I.data I.booleans) []).Sat (stuckRun.map (encode I)) := by
  rw [fairSpec_sat_iff, ← safe_formula I (encode I .start), safe_map_iff I _ distinct]
  refine ⟨⟨rfl, fun j _ => ?_⟩, fun ⟨i, h⟩ => absurd (h i le_rfl) fun ⟨_, _, ne⟩ => ne rfl⟩
  by_cases h : j = 0
  · subst h; exact .inl (by simp [stuckRun]; exact .begin)
  · exact .inr (by simp [Action.unchanged, Action.prime, Action.current, stuckRun, h])

/-! ### Raw versus nonstuttering enabledness: `service == phase = 0 /\ phase' := 0` -/

private noncomputable def stutterService (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current next => Logic.and.eval B (isPhase ops B current 0) (isPhase ops B next 0)

private noncomputable def stutterNext (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current next =>
    Logic.or.eval B
      (Logic.or.eval B
        (Logic.or.eval B
          (Logic.and.eval B (isPhase ops B current 0) (isPhase ops B next 1))
          (Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 2)))
        (Logic.and.eval B (Logic.or.eval B (isPhase ops B current 2) (isPhase ops B current 3))
          (isPhase ops B next 1)))
      (stutterService ops B current next)

theorem stutter_certified : stutterInput.certifies stutterForm = true := by certDecide

theorem stutter_formula : stutterForm.toFormula I rigid =
    fairSpec I.booleans .weak (initMeaning I.data I.booleans) (stutterNext I.data I.booleans) [read]
      (stutterService I.data I.booleans) [read] :=
  formula_of_certified I rigid stutter_certified rfl

private theorem holds_stutterService (s t : BindingId → V) :
    I.booleans.holds (stutterService I.data I.booleans s t) ↔
      s phaseId = I.data.numeral 0 ∧ t phaseId = I.data.numeral 0 := by
  simp only [stutterService, isPhase, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

/-- In the mutated export every `service` step keeps `phase`. At `phase = 0`
the raw `ENABLED service` holds but `ENABLED ⟨service⟩_phase` does not; the
certified compiled `weak` accepts staying at `start` forever, while the same
formula with the raw test (`weakFairWhen` with `Action.enabled`) rejects it. -/
theorem stutter_raw_differs :
    (stutterForm.toFormula I rigid).Sat (fun _ => encode I .start) ∧
    (∀ s : BindingId → V, s phaseId = I.data.numeral 0 →
      (∃ t, I.booleans.holds (stutterService I.data I.booleans s t)) ∧
        ¬ fairEnabled I.booleans (stutterService I.data I.booleans) [read] s) ∧
    ¬ (Formula.weakFairWhen (fun s t => I.booleans.holds (stutterService I.data I.booleans s t))
        (subscriptValue [read])
        (Action.enabled fun s t => I.booleans.holds (stutterService I.data I.booleans s t))).Sat
      (fun _ => encode I .start) := by
  have never : ∀ s : BindingId → V, s phaseId = I.data.numeral 0 →
      ¬ fairEnabled I.booleans (stutterService I.data I.booleans) [read] s := by
    rintro s hs ⟨t, step, ne⟩
    rw [holds_stutterService] at step
    exact ne (by simp [subscriptValue, ServiceCycleCertified.read, step.2, hs])
  refine ⟨?_, fun s hs => ⟨⟨s, (holds_stutterService I s s).mpr ⟨hs, hs⟩⟩, never s hs⟩, ?_⟩
  · rw [stutter_formula, fairSpec_sat_iff, safety_sat_iff]
    exact ⟨⟨(holds_isPhase I _ 0).mpr rfl, fun _ => .inr rfl⟩,
      fun ⟨i, h⟩ => absurd (h i le_rfl) (never _ rfl)⟩
  · rw [Formula.Sat, Formula.holds_weakFairWhen]
    intro fair
    obtain ⟨j, -, -, same⟩ := fair ⟨0, le_rfl, fun _ _ =>
      ⟨encode I .start, (holds_stutterService I _ _).mpr ⟨rfl, rfl⟩⟩⟩ 0 le_rfl
    exact same rfl

end Meaning

/-! ### Kernel controls: the checked formula is bound to its kind, action, subscript and endpoints -/

/-- Weak versus strong: the certificates do not cross, and the kind is checked. -/
example : weakInput.certifies strongForm = false ∧ strongInput.certifies weakForm = false := by certDecide
example : { weakInput with kind := .strong }.certifies weakForm = false := by certDecide

/-- A changed fairness action: `WF_phase(step)` reads the action as `step`. -/
example : actionInput.action = unit 4 ∧ actionInput.certifies weakForm = false ∧
    weakInput.certifies actionForm = false := by certDecide
example : { weakInput with action := unit 4 }.certifies weakForm = false := by certDecide

/-- A changed fairness subscript: `WF_<<phase, phase>>(service)` has two
components; an empty subscript or an emptied observation is rejected. -/
example : subscriptInput.subscript.length = 2 ∧ subscriptInput.certifies weakForm = false ∧
    weakInput.certifies subscriptForm = false := by certDecide
example : { weakInput with subscript := [] }.certifies weakForm = false := by certDecide
example : weakInput.certifies unobservedFair = false := by certDecide

/-- A mutated endpoint: with `safe == atStart /\ []([service]_phase)`, the
embedded safety input reads `Next` as `service`; the certificates do not cross.
`Safe` read as `atStart`, or the safety input of the mutated `safe`, is rejected. -/
example : endpointInput.safety.next = unit 2 ∧ endpointInput.certifies weakForm = false ∧
    weakInput.certifies endpointForm = false := by certDecide
example : { weakInput with safe := unit 3 }.certifies weakForm = false := by certDecide
example : { weakInput with safety := serviceInput }.certifies weakForm = false := by certDecide

/-- A changed guard of `service`, which is both a `step` branch and the fairness action. -/
example : guardWeakInput.certifies weakForm = false ∧ weakInput.certifies guardWeakForm = false := by certDecide

/-- The stuttering `service`: the certificates do not cross. -/
example : stutterInput.certifies weakForm = false ∧ weakInput.certifies stutterForm = false := by certDecide

end ServiceCycleFair

/-! ## An authored two-clause conjunction, certified against its resolved input

**Provenance.** This is an authored regression, not Quint output. The pinned
`ServiceCycle.tla` bytes get one appended definition (unit 10):

```
both == safe /\ WF_phase(step) /\ SF_phase(service)
```

The parser groups infix `/\` to the left, so the body is
`(safe /\ WF_phase(step)) /\ SF_phase(service)` (`both_body`), and the
compiled `lowerFormula` output is the left-nested chain the fairness-clause
certificate admits (`PassReference.Quint.lowerFairClausesCertified`). The
certificate reuses the safety certificate of `safe` and checks each clause's
kind, action and subscript in source order.

* **Compiled**: the parser, `resolveWith .levelSyntax`, `lowerFormula` and the
  check run on the edited bytes; `by_elab` quotes the input and the form.
* **Kernel**: `decide` on the quoted terms; the general
  `FairClausesInput.certifies_toFormula` and `fairClausesSpec_sat_iff` give
  the meaning. Each clause rejects a behavior the other accepts
  (`both_each_clause`): `WF_phase(step)` rejects staying at `start`, which
  `SF_phase(service)` accepts, and `SF_phase(service)` rejects the bypass cycle,
  which `WF_phase(step)` accepts. -/

namespace ServiceCycleFairClauses

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open ServiceCycleBehaviors (Phase Next Serve)
open ServiceCycleCertified ServiceCycleFair

meta section

open Lean Elab Term

/-- Parse, resolve and run the certified compiled fairness-clause lowering of `unit`. -/
private def certifiedClauses (mutation : String) (unit : Nat) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedFairClauses checked signature (.declared ⟨"ServiceCycle", [.unit unit]⟩)) := do
  let .ok module := Surface.Parser.parseModule (← ServiceCycleCertified.edited mutation)
    | throwError "{mutation}: parse failed"
  match Quint.lowerFairClausesCertified signature "ServiceCycle" module unit with
  | .error _ => throwError "{mutation}: resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "{mutation}: no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitClausesInput (mutation : String) (unit : Nat) : TermElabM Lean.Expr := do
  quoteFairClausesInput (← certifiedClauses mutation unit).2.input

private def emitClausesForm (mutation : String) (unit count : Nat) : TermElabM Lean.Expr := do
  quoteFairClausesForm count (← certifiedClauses mutation unit).2.formula.form

/-- Lower unit `unit` of the export, with `both == body` appended when `body`
is given, through the fairness-clause certificate (`clauses := true`) or the
one-clause certificate: `some true` with a certificate, `some false` without,
`none` if parsing, resolution or lowering fails. -/
private def clausesStatus (body : Option String) (unit : Nat := 10) (clauses : Bool := true) : Option Bool := do
  let text := match body with
    | some body => ServiceCycleCertified.text.replace strongLine (strongLine ++ appended body)
    | none => ServiceCycleCertified.text
  let .ok module := Surface.Parser.parseModule text | none
  if clauses then
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairClausesCertified signature "ServiceCycle" module unit | none
    return certificate.isSome
  else
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairCertified signature "ServiceCycle" module unit | none
    return certificate.isSome

end

/-! ### Compiled controls -/

-- The edit applies, and the parser reads the appended body left-grouped.
#guard ServiceCycleCertified.text.replace strongLine "" != ServiceCycleCertified.text
#guard match Surface.Parser.parseModule (ServiceCycleCertified.text.replace strongLine
    (strongLine ++ appended "safe /\\ WF_phase(step) /\\ SF_phase(service)")) with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText
      { tree with units := tree.units ++ [defn "both" (bin "/\\" (bin "/\\" (ref "safe")
        (.fairness .weak (ref "phase") (ref "step"))) (.fairness .strong (ref "phase") (ref "service")))] }
  | .error _ => false

-- Two and three clauses are certified; explicit left parentheses are the same tree.
#guard clausesStatus (some "safe /\\ WF_phase(step) /\\ SF_phase(service)") == some true
#guard clausesStatus (some "safe /\\ WF_phase(step) /\\ SF_phase(service) /\\ WF_phase(service)") == some true
#guard clausesStatus (some "(safe /\\ WF_phase(step)) /\\ SF_phase(service)") == some true
-- Other groupings are outside the shape: right-nested, and a bulleted `/\` list
-- (`Expr.junction`, lowered to `Form.junction`).
#guard clausesStatus (some "safe /\\ (WF_phase(step) /\\ SF_phase(service))") == some false
#guard clausesStatus (some "\n  /\\ safe\n  /\\ WF_phase(step)\n  /\\ SF_phase(service)") == some false
-- `Safe` must be the leftmost conjunct, and a certified safety definition.
#guard clausesStatus (some "WF_phase(step) /\\ safe /\\ SF_phase(service)") == some false
#guard clausesStatus (some "atStart /\\ WF_phase(step) /\\ SF_phase(service)") == some false
-- A bad nested clause rejects the whole chain: an inline action, a state
-- conjunct between the clauses, a disjunction as the last conjunct.
#guard clausesStatus (some "safe /\\ WF_phase(phase = 0 /\\ phase' := 1) /\\ SF_phase(service)") == some false
#guard clausesStatus (some "safe /\\ atStart /\\ SF_phase(service)") == some false
#guard clausesStatus (some "safe /\\ WF_phase(step) /\\ (SF_phase(service) \\/ WF_phase(service))") == some false
-- No fairness clause: `safe` itself gets no fairness-clause certificate.
#guard clausesStatus none 6 == some false
-- Singletons: the pinned `weak` and `strong` are certified by both APIs, and the
-- one-clause API still rejects two clauses.
#guard clausesStatus none 8 == some true
#guard clausesStatus none 9 == some true
#guard clausesStatus none 8 (clauses := false) == some true
#guard clausesStatus none 9 (clauses := false) == some true
#guard clausesStatus (some "safe /\\ WF_phase(step) /\\ SF_phase(service)") (clauses := false) == some false

/-! ### Quoted compiled outputs -/

private noncomputable def bothInput : FairClausesInput := by_elab emitClausesInput "both" 10
private noncomputable def bothForm : DataElab.Temporal.Form noPrimitives := by_elab emitClausesForm "both" 10 2
private noncomputable def subscriptsInput : FairClausesInput := by_elab emitClausesInput "bothSubscripts" 10
private noncomputable def subscriptsForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitClausesForm "bothSubscripts" 10 2
private noncomputable def weakClausesInput : FairClausesInput := by_elab emitClausesInput "none" 8
private noncomputable def weakClausesForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitClausesForm "none" 8 1

private def root : ModuleId := "ServiceCycle"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩

theorem both_certified : bothInput.certifies bothForm = true := by certDecide

/-- The kernel reads the parts from the quoted body: `Safe` is `safe` (unit 6),
the clauses in source order are `WF` of `step` (unit 4) and `SF` of `service`
(unit 2), each with the single subscript component `phase`. -/
theorem both_parts :
    bothInput.safe = unit 6 ∧ bothInput.clauses.map (·.action) = [unit 4, unit 2] ∧
    (bothInput.clauses.map fun clause => clause.subscript.length) = [1, 1] ∧
    (bothInput.clauses.zipWith (fun clause kind => sameFairness clause.kind kind) [.weak, .strong]) =
      [true, true] ∧
    bothInput.safety.init = unit 3 ∧ bothInput.safety.next = unit 4 ∧
    ((FairClausesInput.parts bothInput.spec).map fun (safe, clauses) =>
      (safe, clauses.map fun clause => (clause.action, clause.subscript))) =
      some (bothInput.safe, bothInput.clauses.map fun clause => (clause.action, clause.subscript)) := by
  certDecide

/-- The selected body is the appended unit, grouped to the left. -/
theorem both_body : bothInput.spec.home = ⟨root, [.unit 10]⟩ ∧
    bothInput.spec.body = bin "/\\" (bin "/\\" (ref "safe") (.fairness .weak (ref "phase") (ref "step")))
      (.fairness .strong (ref "phase") (ref "service")) :=
  ⟨rfl, rfl⟩

/-! ### Meaning, derived from the general theorems -/

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

/-- The two clause meanings, in source order. -/
private noncomputable def bothClauses (ops : DataOperations V) (B : Booleans V) : List (FairMeaning V) :=
  [⟨.weak, nextMeaning ops B, [read]⟩, ⟨.strong, serviceMeaning ops B, [read]⟩]

theorem both_formula : bothForm.toFormula I rigid =
    fairClausesSpec I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      (bothClauses I.data I.booleans) := by
  obtain ⟨_, _, _, _, parts, equal⟩ := FairClausesInput.certifies_toFormula I rigid both_certified
  have : bothInput.denoteParts I.data I.booleans rigid =
      some (initMeaning I.data I.booleans, nextMeaning I.data I.booleans, [read], bothClauses I.data I.booleans) :=
    rfl
  rw [this] at parts
  cases parts
  exact equal

/-- `⟨step⟩_phase` between encoded states is a reference step that changes the phase. -/
private theorem step_fairStep (distinct : Function.Injective I.data.numeral) (p q : Phase) :
    fairStep I.booleans (nextMeaning I.data I.booleans) [read] (encode I p) (encode I q) ↔
      Action.angle Next id p q := by
  rw [fairStep, holds_next]
  simp only [NextStep, subscriptValue, ServiceCycleCertified.read, encode, List.map_cons, List.map_nil, ne_eq,
    List.cons.injEq, and_true, distinct.eq_iff, Action.angle, Action.unchanged, Action.prime,
    Action.current, id]
  rw [ServiceCycleBehaviors.next_iff]
  cases p <;> cases q <;> simp [Phase.index, Phase.code, edge]

/-- Every phase has a reference successor that changes it. -/
private theorem next_enabled (p : Phase) : (Action.angle Next id).enabled p := by
  cases p
  exacts [⟨.ready, .begin, by simp [Action.unchanged, Action.prime, Action.current]⟩,
    ⟨.bypass, .skip, by simp [Action.unchanged, Action.prime, Action.current]⟩,
    ⟨.ready, .rejoin, by simp [Action.unchanged, Action.prime, Action.current]⟩,
    ⟨.ready, .finish, by simp [Action.unchanged, Action.prime, Action.current]⟩]

/-- `ENABLED ⟨step⟩_phase` holds at every encoded state. -/
private theorem step_fairEnabled (distinct : Function.Injective I.data.numeral) (p : Phase) :
    fairEnabled I.booleans (nextMeaning I.data I.booleans) [read] (encode I p) :=
  let ⟨q, step⟩ := next_enabled p
  ⟨encode I q, (step_fairStep I distinct p q).mpr step⟩

/-- Reference `WF_id(Next)` on `Phase` behaviors: `Next` is always enabled, so
changing `Next` steps recur. -/
def StepFair (τ : Behavior Phase) : Prop := ∀ i, ∃ j, i ≤ j ∧ Action.angle Next id (τ j) (τ (j + 1))

/-- Reference `SF_id(Serve)` on `Phase` behaviors. -/
def ServeFair (τ : Behavior Phase) : Prop :=
  (∀ i, ∃ j, i ≤ j ∧ τ j = .ready) → ∀ i, ∃ j, i ≤ j ∧ τ j = .ready ∧ τ (j + 1) = .served

theorem step_clause_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    ((FairMeaning.mk .weak (nextMeaning I.data I.booleans) [read]).formula I.booleans).Sat (τ.map (encode I)) ↔
      StepFair τ := by
  rw [FairMeaning.formula, fairClause_sat_iff]
  simp only [fairPremise, Behavior.map, step_fairStep I distinct, StepFair]
  exact ⟨fun h => h ⟨0, fun j _ => step_fairEnabled I distinct _⟩, fun h _ => h⟩

theorem serve_clause_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    ((FairMeaning.mk .strong (serviceMeaning I.data I.booleans) [read]).formula I.booleans).Sat
      (τ.map (encode I)) ↔ ServeFair τ := by
  rw [FairMeaning.formula, fair_map_iff I distinct]
  have enabled : ∀ p : Phase, (Action.angle Serve id).enabled p ↔ p = .ready := fun p => by
    constructor
    · rintro ⟨_, ⟨h, _⟩, _⟩; exact h
    · rintro rfl
      exact ⟨.served, ⟨rfl, rfl⟩, by simp [Action.unchanged, Action.prime, Action.current]⟩
  have step : ∀ p q : Phase, Action.angle Serve id p q ↔ p = .ready ∧ q = .served := fun p q => by
    simp only [Action.angle, Serve, Action.unchanged, Action.prime, Action.current, id]
    constructor
    · exact And.left
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, by simp⟩
  simp only [fairPremise, enabled, step, ServeFair]

/-- The certified `both` holds on an encoded behavior exactly when the safety
part, `WF_id(Next)` and `SF_id(Serve)` all hold, by the all-clauses theorem. -/
theorem both_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (bothForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧ StepFair τ ∧ ServeFair τ := by
  have safe := safe_map_iff I rigid distinct τ
  rw [safe_formula] at safe
  rw [both_formula, fairClausesSpec, fairClausesConj_sat_iff, safe]
  simp only [bothClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    step_clause_iff I distinct, serve_clause_iff I distinct]

/-- `start` forever. -/
def startRun : Behavior Phase := fun _ => .start

/-- `start`, then `ready`, `served`, `ready`, `served`, … forever. -/
def serviceRun : Behavior Phase
  | 0 => .start
  | n + 1 => if n % 2 = 0 then .ready else .served

private theorem start_safe : (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat startRun :=
  (reference_sat_iff _).mpr ⟨rfl, fun _ => .inr rfl⟩

private theorem bypass_safe (distinct : Function.Injective I.data.numeral) :
    (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat bypassRun :=
  ((weak_map_iff I (encode I .start) distinct bypassRun).mp
    (bypass_weak_not_strong I (encode I .start) distinct).1).1

private theorem bypassRun_step (n : Nat) : Action.angle Next id (bypassRun n) (bypassRun (n + 1)) := by
  cases n with
  | zero => exact ⟨.begin, by simp [bypassRun, Action.unchanged, Action.prime, Action.current]⟩
  | succ n =>
    by_cases h : n % 2 = 0
    · have : (n + 1) % 2 ≠ 0 := by omega
      simp only [bypassRun, h, this, ↓reduceIte]
      exact ⟨.skip, by simp [Action.unchanged, Action.prime, Action.current]⟩
    · have : (n + 1) % 2 = 0 := by omega
      simp only [bypassRun, h, this, ↓reduceIte]
      exact ⟨.rejoin, by simp [Action.unchanged, Action.prime, Action.current]⟩

private theorem serviceRun_step (n : Nat) : Action.angle Next id (serviceRun n) (serviceRun (n + 1)) := by
  cases n with
  | zero => exact ⟨.begin, by simp [serviceRun, Action.unchanged, Action.prime, Action.current]⟩
  | succ n =>
    by_cases h : n % 2 = 0
    · have : (n + 1) % 2 ≠ 0 := by omega
      simp only [serviceRun, h, this, ↓reduceIte]
      exact ⟨.serve, by simp [Action.unchanged, Action.prime, Action.current]⟩
    · have : (n + 1) % 2 = 0 := by omega
      simp only [serviceRun, h, this, ↓reduceIte]
      exact ⟨.finish, by simp [Action.unchanged, Action.prime, Action.current]⟩

private theorem serviceRun_pair (i : Nat) : serviceRun (2 * i + 1) = .ready ∧ serviceRun (2 * i + 2) = .served := by
  simp [serviceRun, show 2 * i % 2 = 0 by omega]

/-- Each clause rejects a behavior the other accepts, both behaviors are safe,
and the conjunction rejects both: `WF_phase(step)` rejects staying at `start`
(where `service` is never enabled), and `SF_phase(service)` rejects the bypass
cycle (where `step` keeps moving). The service cycle satisfies everything. -/
theorem both_each_clause (distinct : Function.Injective I.data.numeral) :
    (¬ StepFair startRun ∧ ServeFair startRun ∧
      ¬ (bothForm.toFormula I rigid).Sat (startRun.map (encode I))) ∧
    (StepFair bypassRun ∧ ¬ ServeFair bypassRun ∧
      ¬ (bothForm.toFormula I rigid).Sat (bypassRun.map (encode I))) ∧
    (bothForm.toFormula I rigid).Sat (serviceRun.map (encode I)) := by
  have stepStart : ¬ StepFair startRun := fun h => by
    obtain ⟨j, -, -, same⟩ := h 0
    exact same rfl
  have serveStart : ServeFair startRun := fun h => absurd (h 0) (by simp [startRun])
  have stepBypass : StepFair bypassRun := fun i => ⟨i, le_rfl, bypassRun_step i⟩
  have serveBypass : ¬ ServeFair bypassRun := fun h => by
    obtain ⟨j, -, -, served⟩ := h (fun i => ⟨2 * i + 1, by omega, by
      simp [bypassRun, show 2 * i % 2 = 0 by omega]⟩) 0
    simp only [bypassRun] at served
    split at served <;> cases served
  refine ⟨⟨stepStart, serveStart, fun h => stepStart ((both_map_iff I rigid distinct _).mp h).2.1⟩,
    ⟨stepBypass, serveBypass, fun h => serveBypass ((both_map_iff I rigid distinct _).mp h).2.2⟩, ?_⟩
  rw [both_map_iff I rigid distinct]
  refine ⟨(reference_sat_iff _).mpr ⟨rfl, fun j => .inl (serviceRun_step j).1⟩,
    fun i => ⟨i, le_rfl, serviceRun_step i⟩, fun _ i => ⟨2 * i + 1, by omega, serviceRun_pair i⟩⟩

/-- The pinned one-clause `strong` (only `SF_phase(service)`) accepts staying
at `start`, which `both` rejects: the added `WF_phase(step)` is load-bearing. -/
theorem strong_accepts_start (distinct : Function.Injective I.data.numeral) :
    (strongForm.toFormula I rigid).Sat (startRun.map (encode I)) ∧
      ¬ (bothForm.toFormula I rigid).Sat (startRun.map (encode I)) := by
  refine ⟨?_, ((both_each_clause I rigid distinct).1.2.2)⟩
  rw [strong_formula, fairSpec_sat_iff, ← safe_formula I rigid, safe_map_iff I rigid distinct]
  refine ⟨start_safe, ?_⟩
  rw [← fairClause_sat_iff]
  exact (serve_clause_iff I distinct startRun).mpr (fun h => absurd (h 0) (by simp [startRun]))

end Meaning

/-! ### Kernel controls: the certificate is bound to the clause list -/

/-- The input with its clause list replaced. -/
private def withClauses (input : FairClausesInput) (clauses : List FairClause) : FairClausesInput :=
  { input with clauses := clauses }

/-- Omission and order: dropping either clause, duplicating one, or reversing
the list is rejected; so is an empty list. -/
example : (withClauses bothInput (bothInput.clauses.take 1)).certifies bothForm = false ∧
    (withClauses bothInput (bothInput.clauses.drop 1)).certifies bothForm = false ∧
    (withClauses bothInput (bothInput.clauses ++ bothInput.clauses.drop 1)).certifies bothForm = false ∧
    (withClauses bothInput bothInput.clauses.reverse).certifies bothForm = false ∧
    (withClauses bothInput []).certifies bothForm = false := by certDecide

/-- Swapped kinds, and swapped actions, between the two clauses. -/
example : (withClauses bothInput (bothInput.clauses.zipWith (fun clause kind => { clause with kind := kind })
      [.strong, .weak])).certifies bothForm = false ∧
    (withClauses bothInput (bothInput.clauses.zipWith (fun clause action => { clause with action := action })
      [unit 2, unit 4])).certifies bothForm = false := by certDecide

/-- Swapped subscripts: with `SF_<<phase, phase>>(service)` the clauses carry
different subscripts; exchanging them is rejected, and the two certificates do
not cross. -/
example : (subscriptsInput.clauses.map fun clause => clause.subscript.length) = [1, 2] ∧
    subscriptsInput.certifies subscriptsForm = true ∧
    (withClauses subscriptsInput (subscriptsInput.clauses.zipWith
      (fun clause subscript => { clause with subscript := subscript })
      (subscriptsInput.clauses.reverse.map (·.subscript)))).certifies subscriptsForm = false ∧
    subscriptsInput.certifies bothForm = false ∧ bothInput.certifies subscriptsForm = false := by certDecide

/-- A bad nested clause: the inner (first) clause retargeted to `service`, or
its kind flipped, rejects the whole chain, as does a changed `Safe`. -/
example : (withClauses bothInput
      (bothInput.clauses.modifyHead fun clause => { clause with action := unit 2 })).certifies bothForm = false ∧
    (withClauses bothInput (bothInput.clauses.modifyHead fun clause => { clause with kind := .strong })).certifies
      bothForm = false ∧
    { bothInput with safe := unit 3 }.certifies bothForm = false := by certDecide

/-- Singleton: the one-clause `weak` read through the fairness-clause API is
`ofFair` of the `Fairness` input, with the same compiled form. -/
example : weakClausesInput.certifies weakClausesForm = true ∧ weakClausesInput.certifies weakForm = true ∧
    (FairClausesInput.ofFair weakInput).certifies weakForm = true ∧
    weakClausesInput.certifies bothForm = false ∧ bothInput.certifies weakForm = false := by certDecide

theorem weak_clauses_ofFair : weakClausesInput.safe = weakInput.safe ∧ weakClausesInput.safety = weakInput.safety ∧
    weakClausesInput.spec.body = weakInput.spec.body ∧ weakClausesForm = weakForm :=
  ⟨rfl, rfl, rfl, rfl⟩

end ServiceCycleFairClauses

/-! ## An authored bulleted conjunction, certified against its resolved input

**Provenance.** This is an authored regression, not Quint output; Quint did not
generate the bullets. The pinned `ServiceCycle.tla` bytes get one appended
definition (unit 10), the idiomatic TLA+ layout of the infix `both` above:

```
both ==
  /\ safe
  /\ WF_phase(step)
  /\ SF_phase(service)
```

The parser reads it as one conjunction list `[safe, WF_phase(step),
SF_phase(service)]` (`bullets_body`), and `lowerFormula` compiles it to a
`Form.junction .conjunction` of three items, whose meaning is
`safe ∧ (WF ∧ (SF ∧ TRUE))`. The bulleted certificate
(`PassReference.Quint.lowerFairBulletsCertified`) reuses the safety certificate
of `safe` and the per-clause check of the infix certificate.

* **Compiled**: the parser, `resolveWith .levelSyntax`, `lowerFormula` and the
  check run on the edited bytes; `by_elab` quotes the input and the form.
* **Kernel**: `decide` on the quoted terms; the general
  `FairClausesInput.certifiesBullets_toFormula` gives the exact bulleted
  meaning with its trailing `TRUE`, which is not the infix chain's term
  (`bullets_formula_ne`) but holds on exactly the same behaviors as the
  certified infix `both` (`bullets_sat_iff_both`). Each clause rejects a
  behavior the other accepts (`bullets_each_clause`). -/

namespace ServiceCycleFairBullets

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open ServiceCycleBehaviors (Phase Next Serve)
open ServiceCycleCertified ServiceCycleFair ServiceCycleFairClauses

meta section

open Lean Elab Term

/-- The authored bulleted bodies, each on its own lines after `both ==`. -/
private def bulleted (items : List String) : String :=
  String.join (items.map fun item => "\n  /\\ " ++ item)

/-- The exact export bytes with `both == body` appended after the pinned `strong`. -/
private def withBoth (body : String) : String :=
  ServiceCycleCertified.text.replace strongLine (strongLine ++ appended body)

/-- Parse, resolve and run the certified compiled bulleted lowering of unit 10. -/
private def certifiedBullets (body : String) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedFairBullets checked signature (.declared ⟨"ServiceCycle", [.unit 10]⟩)) := do
  let .ok module := Surface.Parser.parseModule (withBoth body) | throwError "parse failed"
  match Quint.lowerFairBulletsCertified signature "ServiceCycle" module 10 with
  | .error _ => throwError "resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitBulletsInput (items : List String) : TermElabM Lean.Expr := do
  quoteFairClausesInput (← certifiedBullets (bulleted items)).2.input

private def emitBulletsForm (items : List String) : TermElabM Lean.Expr := do
  quoteFairBulletsForm (items.length - 1) (← certifiedBullets (bulleted items)).2.formula.form

/-- Lower unit `unit` of the export, with `both == body` appended when `body`
is given, through the bulleted certificate (`bullets := true`) or the infix
fairness-clause certificate: `some true` with a certificate, `some false`
without, `none` if parsing, resolution or lowering fails. -/
private def bulletsStatus (body : Option String) (unit : Nat := 10) (bullets : Bool := true) : Option Bool := do
  let text := match body with
    | some body => withBoth body
    | none => ServiceCycleCertified.text
  let .ok module := Surface.Parser.parseModule text | none
  if bullets then
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairBulletsCertified signature "ServiceCycle" module unit | none
    return certificate.isSome
  else
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairClausesCertified signature "ServiceCycle" module unit | none
    return certificate.isSome

end

/-! ### Compiled controls -/

-- The edit applies, and the parser reads the appended body as one conjunction list.
#guard withBoth (bulleted ["safe"]) != ServiceCycleCertified.text
#guard match Surface.Parser.parseModule (withBoth (bulleted ["safe", "WF_phase(step)", "SF_phase(service)"])) with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText
      { tree with units := tree.units ++ [defn "both" (.junction .conjunction [ref "safe",
        .fairness .weak (ref "phase") (ref "step"), .fairness .strong (ref "phase") (ref "service")])] }
  | .error _ => false

-- One, two and three clauses, in either order, are certified.
#guard bulletsStatus (some (bulleted ["safe", "WF_phase(step)"])) == some true
#guard bulletsStatus (some (bulleted ["safe", "WF_phase(step)", "SF_phase(service)"])) == some true
#guard bulletsStatus (some (bulleted ["safe", "SF_phase(service)", "WF_phase(step)"])) == some true
#guard bulletsStatus (some (bulleted ["safe", "WF_phase(step)", "SF_phase(service)", "WF_phase(service)"])) ==
  some true
-- The two APIs do not cross: the infix API rejects the bullets, the bulleted API the infix chain.
#guard bulletsStatus (some (bulleted ["safe", "WF_phase(step)", "SF_phase(service)"])) (bullets := false) ==
  some false
#guard bulletsStatus (some "safe /\\ WF_phase(step) /\\ SF_phase(service)") == some false
#guard bulletsStatus (some "safe /\\ WF_phase(step) /\\ SF_phase(service)") (bullets := false) == some true
-- No clause: `/\ safe` alone, and the pinned `safe`, `weak` and `strong`, get no bulleted certificate.
#guard bulletsStatus (some (bulleted ["safe"])) == some false
#guard bulletsStatus none 6 == some false
#guard bulletsStatus none 8 == some false
#guard bulletsStatus none 9 == some false
-- `Safe` must be the first item, and a certified safety definition.
#guard bulletsStatus (some (bulleted ["WF_phase(step)", "safe", "SF_phase(service)"])) == some false
#guard bulletsStatus (some (bulleted ["WF_phase(step)", "SF_phase(service)", "safe"])) == some false
#guard bulletsStatus (some (bulleted ["atStart", "WF_phase(step)", "SF_phase(service)"])) == some false
-- A nested list, or an infix conjunction as an item, is outside the shape.
#guard bulletsStatus (some (bulleted ["safe", "/\\ WF_phase(step)\n     /\\ SF_phase(service)"])) == some false
#guard bulletsStatus (some (bulleted ["safe /\\ WF_phase(step)", "SF_phase(service)"])) == some false
#guard bulletsStatus (some (bulleted ["safe", "WF_phase(step) /\\ SF_phase(service)"])) == some false
-- A bad item rejects the whole list: an inline action, a state item, a repeated `safe`, a disjunction.
#guard bulletsStatus (some (bulleted ["safe", "WF_phase(phase = 0 /\\ phase' := 1)", "SF_phase(service)"])) ==
  some false
#guard bulletsStatus (some (bulleted ["safe", "atStart", "SF_phase(service)"])) == some false
#guard bulletsStatus (some (bulleted ["safe", "WF_phase(step)", "safe"])) == some false
#guard bulletsStatus (some (bulleted ["safe", "WF_phase(step) \\/ SF_phase(service)"])) == some false

/-! ### Quoted compiled outputs -/

private noncomputable def bulletsInput : FairClausesInput :=
  by_elab emitBulletsInput ["safe", "WF_phase(step)", "SF_phase(service)"]
private noncomputable def bulletsForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitBulletsForm ["safe", "WF_phase(step)", "SF_phase(service)"]
private noncomputable def reorderedInput : FairClausesInput :=
  by_elab emitBulletsInput ["safe", "SF_phase(service)", "WF_phase(step)"]
private noncomputable def reorderedForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitBulletsForm ["safe", "SF_phase(service)", "WF_phase(step)"]

private def root : ModuleId := "ServiceCycle"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩
private def bodySite : Site := ⟨root, [.unit 10, .body]⟩

theorem bullets_certified : bulletsInput.certifiesBullets bulletsForm = true := by certDecide

/-- The kernel reads the parts from the quoted body: `Safe` is `safe` (unit 6),
the clauses in source order are `WF` of `step` (unit 4) and `SF` of `service`
(unit 2), each with the single subscript component `phase` at its own item
(`.operand 1` and `.operand 2` of the list). The safety part is the one the
infix `both` reads. -/
theorem bullets_parts :
    bulletsInput.safe = unit 6 ∧ bulletsInput.clauses.map (·.action) = [unit 4, unit 2] ∧
    (bulletsInput.clauses.zipWith (fun clause kind => sameFairness clause.kind kind) [.weak, .strong]) =
      [true, true] ∧
    (bulletsInput.clauses.map fun clause => clause.subscript.map (·.1)) =
      [[(bodySite.child (.operand 1)).child (.operand 0)], [(bodySite.child (.operand 2)).child (.operand 0)]] ∧
    bulletsInput.safety.init = unit 3 ∧ bulletsInput.safety.next = unit 4 ∧
    bulletsInput.safe = bothInput.safe ∧
    bulletsInput.clauses.map (·.action) = bothInput.clauses.map (·.action) ∧
    ((FairClausesInput.bulletParts bulletsInput.spec).map fun (safe, clauses) =>
      (safe, clauses.map fun clause => (clause.action, clause.subscript))) =
      some (bulletsInput.safe, bulletsInput.clauses.map fun clause => (clause.action, clause.subscript)) ∧
    FairClausesInput.parts bulletsInput.spec = none ∧ FairClausesInput.bulletParts bothInput.spec = none := by
  certDecide

/-- The selected body is the appended unit, one conjunction list. -/
theorem bullets_body : bulletsInput.spec.home = ⟨root, [.unit 10]⟩ ∧
    bulletsInput.spec.body = .junction .conjunction [ref "safe",
      .fairness .weak (ref "phase") (ref "step"), .fairness .strong (ref "phase") (ref "service")] ∧
    bulletsInput.safety.init = bothInput.safety.init ∧ bulletsInput.safety.next = bothInput.safety.next ∧
    bulletsInput.safety.subscript = bothInput.safety.subscript ∧
    bulletsInput.safety.definitions.dropLast = bothInput.safety.definitions.dropLast :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Meaning, derived from the general theorems -/

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

/-- The bulleted reference meaning: the same parts as the infix `both`,
right-nested and closed by `TRUE`. -/
theorem bullets_formula : bulletsForm.toFormula I rigid =
    fairBulletsSpec I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      (bothClauses I.data I.booleans) := by
  obtain ⟨_, _, _, _, parts, equal⟩ := FairClausesInput.certifiesBullets_toFormula I rigid bullets_certified
  have : bulletsInput.denoteParts I.data I.booleans rigid =
      some (initMeaning I.data I.booleans, nextMeaning I.data I.booleans, [read], bothClauses I.data I.booleans) :=
    rfl
  rw [this] at parts
  cases parts
  exact equal

/-- The two compiled formulas are different terms: the grouping differs. -/
theorem bullets_formula_ne : bulletsForm.toFormula I rigid ≠ bothForm.toFormula I rigid := by
  rw [bullets_formula, both_formula]
  intro h
  simp only [fairBulletsSpec, fairBulletsConj, fairClausesSpec, fairClausesConj, safety, bothClauses,
    List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil, Formula.conj.injEq] at h
  exact nomatch h.1.1

/-- The bulleted list and the infix `both` hold on the same behaviors, by the
general agreement theorem. -/
theorem bullets_sat_iff_both (σ : Behavior (BindingId → V)) :
    (bulletsForm.toFormula I rigid).Sat σ ↔ (bothForm.toFormula I rigid).Sat σ := by
  rw [bullets_formula, both_formula, fairBulletsSpec_sat_iff_fairClausesSpec]

/-- The certified bulleted `both` holds on an encoded behavior exactly when
the safety part, `WF_id(Next)` and `SF_id(Serve)` all hold, by the bulleted
all-clauses theorem (not through the infix chain). -/
theorem bullets_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (bulletsForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧ StepFair τ ∧ ServeFair τ := by
  have safe := safe_map_iff I rigid distinct τ
  rw [safe_formula] at safe
  rw [bullets_formula, fairBulletsSpec, fairBulletsConj_sat_iff, safe]
  simp only [bothClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    step_clause_iff I distinct, serve_clause_iff I distinct]

/-- Each clause rejects a behavior the other accepts, and the list rejects
both: staying at `start` fails `WF_phase(step)` only, the bypass cycle fails
`SF_phase(service)` only. The service cycle satisfies the list. -/
theorem bullets_each_clause (distinct : Function.Injective I.data.numeral) :
    (¬ StepFair startRun ∧ ServeFair startRun ∧
      ¬ (bulletsForm.toFormula I rigid).Sat (startRun.map (encode I))) ∧
    (StepFair bypassRun ∧ ¬ ServeFair bypassRun ∧
      ¬ (bulletsForm.toFormula I rigid).Sat (bypassRun.map (encode I))) ∧
    (bulletsForm.toFormula I rigid).Sat (serviceRun.map (encode I)) := by
  obtain ⟨⟨stepStart, serveStart, -⟩, ⟨stepBypass, serveBypass, -⟩, -⟩ := both_each_clause I rigid distinct
  refine ⟨⟨stepStart, serveStart, fun h => stepStart ((bullets_map_iff I rigid distinct _).mp h).2.1⟩,
    ⟨stepBypass, serveBypass, fun h => serveBypass ((bullets_map_iff I rigid distinct _).mp h).2.2⟩, ?_⟩
  exact (bullets_sat_iff_both I rigid _).mpr (both_each_clause I rigid distinct).2.2

end Meaning

/-! ### Kernel controls: the certificate is bound to the list, its order and its items -/

/-- The input with its clause list replaced. -/
private def withClauses (input : FairClausesInput) (clauses : List FairClause) : FairClausesInput :=
  { input with clauses := clauses }

/-- Rebuild a compiled conjunction list from its items. -/
private def relist (edit : List (DataElab.Temporal.Form noPrimitives) → DataElab.Temporal.Form noPrimitives) :
    DataElab.Temporal.Form noPrimitives → DataElab.Temporal.Form noPrimitives
  | .junction _ items => edit items
  | form => form

/-- Missing, extra, duplicated and reordered clauses are rejected. -/
example : (withClauses bulletsInput (bulletsInput.clauses.take 1)).certifiesBullets bulletsForm = false ∧
    (withClauses bulletsInput (bulletsInput.clauses.drop 1)).certifiesBullets bulletsForm = false ∧
    (withClauses bulletsInput (bulletsInput.clauses ++ bulletsInput.clauses.drop 1)).certifiesBullets
      bulletsForm = false ∧
    (withClauses bulletsInput bulletsInput.clauses.reverse).certifiesBullets bulletsForm = false ∧
    (withClauses bulletsInput []).certifiesBullets bulletsForm = false := by certDecide

/-- Order is part of the certificate: the reordered list certifies with its
own clauses only, and the two lists do not cross. -/
example : reorderedInput.certifiesBullets reorderedForm = true ∧
    reorderedInput.clauses.map (·.action) = [unit 2, unit 4] ∧
    reorderedInput.certifiesBullets bulletsForm = false ∧ bulletsInput.certifiesBullets reorderedForm = false := by
  certDecide

/-- Swapped kinds, a retargeted action, a changed `Safe`, and the infix
chain's subscript sites (which are not the list's items) are rejected. -/
example : (withClauses bulletsInput (bulletsInput.clauses.zipWith (fun clause kind => { clause with kind := kind })
      [.strong, .weak])).certifiesBullets bulletsForm = false ∧
    (withClauses bulletsInput
      (bulletsInput.clauses.modifyHead fun clause => { clause with action := unit 2 })).certifiesBullets
      bulletsForm = false ∧
    { bulletsInput with safe := unit 3 }.certifiesBullets bulletsForm = false ∧
    (withClauses bulletsInput bothInput.clauses).certifiesBullets bulletsForm = false := by certDecide

/-- The compiled list itself: `Safe` moved last, a clause missing, a clause
repeated, the clauses nested in an inner list, a disjunction list, the infix
grouping, and a list read by the infix check are all rejected. The infix
input's clauses check the list's items (the check reads the form against the
input), but that input is never selected for a list: `ofRegistryBullets`
reads it with `bulletParts`, which rejects the infix body (`bullets_parts`). -/
example : bulletsInput.certifiesBullets (relist (fun items => .junction .conjunction (items.rotateLeft 1))
      bulletsForm) = false ∧
    bulletsInput.certifiesBullets (relist (fun items => .junction .conjunction (items.take 2)) bulletsForm) = false ∧
    bulletsInput.certifiesBullets (relist (fun items => .junction .conjunction (items ++ items.drop 2))
      bulletsForm) = false ∧
    bulletsInput.certifiesBullets (relist (fun items => .junction .conjunction
      (items.take 1 ++ [.junction .conjunction (items.drop 1)])) bulletsForm) = false ∧
    bulletsInput.certifiesBullets (relist (fun items => .junction .disjunction items) bulletsForm) = false ∧
    bulletsInput.certifiesBullets bothForm = false ∧ bothInput.certifiesBullets bulletsForm = true ∧
    bulletsInput.certifies bulletsForm = false ∧ bothInput.certifies bulletsForm = false := by certDecide

end ServiceCycleFairBullets

/-! ## Fairness of a unary action call: `WF_phase(serveAt(k))`

**Provenance.** This is an **authored regression, not Quint output**. The pinned
`ServiceCycle.tla` bytes are left as they are; the test appends, after the
pinned `strong`, a unary definition (unit 10) and a temporal definition (unit 11),
typed the way the exporter types definitions:

```
serveAt(p) == phase = p /\ phase' := 3
both == safe /\ WF_phase(serveAt(1))
```

* **Compiled.** The parser, `resolveWith .levelSyntax`, the unchanged
  `lowerFormula` and the `FairCall` check run on the bytes. The `FairClauses`
  API rejects every call. `by_elab` quotes the certificate's input and form.
* **Kernel.** The kernel decides `certifies`, reads the call's callee, actual
  site and actual from the quoted body, and derives each formula from the
  general theorem. Changing the literal actual from `1` to `2` changes which
  behavior is fair; the state actual `phase` exercises the nonstuttering test.
-/

namespace ServiceCycleFairCall

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open ServiceCycleBehaviors (Phase Next)
open ServiceCycleCertified ServiceCycleFair ServiceCycleFairClauses

meta section

open Lean Elab Term

/-- The authored unary callee (unit 10). -/
private def serveAtLine : String := "serveAt(p) == phase = p /\\ phase' := 3"

/-- The exact export bytes with an authored definition `callee` of type `type`
(unit 10) and `both == body` (unit 11) appended after the pinned `strong`. -/
private def withCall (callee body : String) (type : String := "((Int) => Bool)") : String :=
  ServiceCycleCertified.text.replace strongLine
    (strongLine ++ "\n(*\n  @type: " ++ type ++ ";\n*)\n" ++ callee ++ "\n" ++ appended body)

/-- Parse, resolve and run the certified compiled infix lowering of unit 11. -/
private def certifiedCalls (body : String) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedFairCalls checked signature (.declared ⟨"ServiceCycle", [.unit 11]⟩)) := do
  let .ok module := Surface.Parser.parseModule (withCall serveAtLine body) | throwError "parse failed"
  match Quint.lowerFairCallsCertified signature "ServiceCycle" module 11 with
  | .error _ => throwError "resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

/-- Parse, resolve and run the certified compiled bulleted lowering of unit 11. -/
private def certifiedCallBullets (body : String) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedFairCallBullets checked signature (.declared ⟨"ServiceCycle", [.unit 11]⟩)) := do
  let .ok module := Surface.Parser.parseModule (withCall serveAtLine body) | throwError "parse failed"
  match Quint.lowerFairCallBulletsCertified signature "ServiceCycle" module 11 with
  | .error _ => throwError "resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitCallInput (body : String) : TermElabM Lean.Expr := do
  quoteFairCallsInput (← certifiedCalls body).2.input

private def emitCallForm (clauses : Nat) (body : String) : TermElabM Lean.Expr := do
  quoteFairClausesForm clauses (← certifiedCalls body).2.formula.form

private def emitCallBulletsInput (items : List String) : TermElabM Lean.Expr := do
  quoteFairCallsInput (← certifiedCallBullets (ServiceCycleFairBullets.bulleted items)).2.input

private def emitCallBulletsForm (items : List String) : TermElabM Lean.Expr := do
  let certificate ← certifiedCallBullets (ServiceCycleFairBullets.bulleted items)
  quoteFairBulletsForm (items.length - 1) certificate.2.formula.form

/-- The certificate APIs a status check runs. -/
private inductive Api where
  | calls | callBullets | clauses | bullets

/-- Lower unit `unit` through `api`, with `callee` (unit 10) and `both == body`
(unit 11) appended when given: `some true` with a certificate, `some false`
without, `none` if parsing, resolution or lowering fails. -/
private def callStatus (callee body : Option String) (unit : Nat := 11) (api : Api := .calls)
    (type : String := "((Int) => Bool)") : Option Bool := do
  let text := match callee, body with
    | some callee, some body => withCall callee body type
    | _, _ => ServiceCycleCertified.text
  let .ok module := Surface.Parser.parseModule text | none
  match api with
  | .calls =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairCallsCertified signature "ServiceCycle" module unit | none
    return certificate.isSome
  | .callBullets =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairCallBulletsCertified signature "ServiceCycle" module unit | none
    return certificate.isSome
  | .clauses =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairClausesCertified signature "ServiceCycle" module unit | none
    return certificate.isSome
  | .bullets =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairBulletsCertified signature "ServiceCycle" module unit | none
    return certificate.isSome

end

/-! ### Compiled controls -/

/-- The parsed call `name(actual)`. -/
private def call (name : String) (actual : Expr) : Expr := .ref (.operator (.ident name)) [.expr actual] []
private def lit (n : Nat) : Expr := .literal (.natural n)

-- The edit applies, and the parser reads the appended units as the authored tree.
#guard match Surface.Parser.parseModule (withCall serveAtLine "safe /\\ WF_phase(serveAt(1))") with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText
      { tree with units := tree.units ++ [
        .definition (.operator .ordinary (.ident "serveAt" [.ident "p" 0])
          (bin "/\\" (bin "=" (ref "phase") (ref "p")) (bin ":=" (.postfix .prime (ref "phase")) (lit 3)))),
        defn "both" (bin "/\\" (ref "safe") (.fairness .weak (ref "phase") (call "serveAt" (lit 1))))] }
  | .error _ => false

-- Literal and state actuals, `WF` and `SF`, a mixed chain and a subscripted clause are certified.
#guard callStatus serveAtLine "safe /\\ WF_phase(serveAt(1))" == some true
#guard callStatus serveAtLine "safe /\\ WF_phase(serveAt(2))" == some true
#guard callStatus serveAtLine "safe /\\ WF_phase(serveAt(phase))" == some true
#guard callStatus serveAtLine "safe /\\ SF_phase(serveAt(1))" == some true
#guard callStatus serveAtLine "safe /\\ WF_phase(step) /\\ SF_phase(serveAt(2))" == some true
#guard callStatus serveAtLine "safe /\\ WF_<<phase, phase>>(serveAt(1))" == some true
-- Bulleted, through the same clause checker; the two layouts do not cross.
#guard callStatus serveAtLine (ServiceCycleFairBullets.bulleted ["safe", "WF_phase(serveAt(1))", "SF_phase(service)"])
  (api := .callBullets) == some true
#guard callStatus serveAtLine
  (ServiceCycleFairBullets.bulleted ["safe", "WF_phase(serveAt(1))", "SF_phase(service)"]) == some false
#guard callStatus serveAtLine "safe /\\ WF_phase(serveAt(1))" (api := .callBullets) == some false
-- The named-action APIs reject every call: before this slice the call was outside every certificate.
#guard callStatus serveAtLine "safe /\\ WF_phase(serveAt(1))" (api := .clauses) == some false
#guard callStatus serveAtLine (ServiceCycleFairBullets.bulleted ["safe", "WF_phase(serveAt(1))"]) (api := .bullets) ==
  some false
-- Unchanged fixtures: the pinned `weak` and `strong`, the infix and bulleted `both`, through the new API.
#guard callStatus none none 8 == some true
#guard callStatus none none 9 == some true
#guard callStatus none none 6 == some false
#guard callStatus serveAtLine "safe /\\ WF_phase(step) /\\ SF_phase(service)" == some true
#guard callStatus serveAtLine (ServiceCycleFairBullets.bulleted ["safe", "WF_phase(step)", "SF_phase(service)"])
  (api := .callBullets) == some true
-- Arity: a binary callee lowers, and gets no certificate; a call with the wrong arity does not resolve.
#guard callStatus "serveAt(p, q) == phase = p /\\ phase' := q" "safe /\\ WF_phase(serveAt(1, 3))"
  (type := "((Int, Int) => Bool)") == some false
#guard callStatus serveAtLine "safe /\\ WF_phase(serveAt(1, 3))" == none
-- The callee's body may call no other definition, so it is not recursive.
#guard callStatus "serveAt(p) == phase = p /\\ service" "safe /\\ WF_phase(serveAt(1))" == some false
-- Actuals outside a name or a literal get no certificate.
#guard callStatus serveAtLine "safe /\\ WF_phase(serveAt(phase'))" == some false
#guard callStatus serveAtLine "safe /\\ WF_phase(serveAt(1 = 1))" == some false
-- `Safe` must be leftmost and a certified safety definition.
#guard callStatus serveAtLine "atStart /\\ WF_phase(serveAt(1))" == some false
#guard callStatus serveAtLine "WF_phase(serveAt(1)) /\\ safe" == some false

/-! ### Quoted compiled outputs -/

private noncomputable def oneInput : FairCallsInput := by_elab emitCallInput "safe /\\ WF_phase(serveAt(1))"
private noncomputable def oneForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitCallForm 1 "safe /\\ WF_phase(serveAt(1))"
private noncomputable def twoInput : FairCallsInput := by_elab emitCallInput "safe /\\ WF_phase(serveAt(2))"
private noncomputable def twoForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitCallForm 1 "safe /\\ WF_phase(serveAt(2))"
private noncomputable def phaseInput : FairCallsInput := by_elab emitCallInput "safe /\\ WF_phase(serveAt(phase))"
private noncomputable def phaseForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitCallForm 1 "safe /\\ WF_phase(serveAt(phase))"
private noncomputable def pairInput : FairCallsInput :=
  by_elab emitCallInput "safe /\\ WF_<<phase, phase>>(serveAt(1))"
private noncomputable def pairForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitCallForm 1 "safe /\\ WF_<<phase, phase>>(serveAt(1))"
private noncomputable def mixedInput : FairCallsInput :=
  by_elab emitCallBulletsInput ["safe", "WF_phase(serveAt(1))", "SF_phase(service)"]
private noncomputable def mixedForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitCallBulletsForm ["safe", "WF_phase(serveAt(1))", "SF_phase(service)"]

private def root : ModuleId := "ServiceCycle"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩
/-- The call's site in `both == safe /\ WF_phase(serveAt(t))`, and its actual's. -/
private def callSite : Site := ⟨root, [.unit 11, .body, .operand 1, .operand 1]⟩
private def argumentSite : Site := callSite.child (.argument 0)

theorem one_certified : oneInput.certifies oneForm = true := by certDecide
theorem two_certified : twoInput.certifies twoForm = true := by certDecide
theorem phase_certified : phaseInput.certifies phaseForm = true := by certDecide
theorem mixed_certified : mixedInput.certifiesBullets mixedForm = true := by certDecide

/-- The kernel reads the call from the quoted body: `Safe` is `safe` (unit 6),
the one clause is `WF` of a call of `serveAt` (unit 10) whose actual is the
literal `1`, `2` or the name `phase` at `.argument 0` of the call, and
`serveAt` is the module's one recorded unary definition. The named-action
reader rejects the call. In the bulleted list the call is item 1 and the named
`service` (unit 2) item 2. -/
theorem call_parts :
    oneInput.safe = unit 6 ∧ oneInput.callees.map (·.1) = [unit 10] ∧
    oneInput.clauses.map (·.action) = [.call (unit 10) argumentSite (.numeral 1)] ∧
    twoInput.clauses.map (·.action) = [.call (unit 10) argumentSite (.numeral 2)] ∧
    phaseInput.clauses.map (·.action) = [.call (unit 10) argumentSite .name] ∧
    phaseInput.spec.target argumentSite.path = some phaseId ∧
    (oneInput.clauses.map fun clause => sameFairness clause.kind .weak) = [true] ∧
    ((FairCallsInput.parts oneInput.spec).map fun (safe, clauses) => (safe, clauses.map (·.action))) =
      some (oneInput.safe, oneInput.clauses.map (·.action)) ∧
    (FairClausesInput.parts oneInput.spec).isNone ∧
    mixedInput.clauses.map (·.action) =
      [.call (unit 10) ⟨root, [.unit 11, .body, .operand 1, .operand 1, .argument 0]⟩ (.numeral 1),
        .named (unit 2)] ∧
    (FairClausesInput.bulletParts mixedInput.spec).isNone ∧
    oneInput.safety.init = unit 3 ∧ oneInput.safety.next = unit 4 := by
  certDecide

/-- The recorded callee is the appended unit 10 and its parameter is `p`. -/
theorem callee_tree : oneInput.callees.map (·.2.1) = [⟨root, [.unit 10]⟩] ∧
    oneInput.callees.map (·.2.2) = [bin "/\\" (bin "=" (ref "phase") (ref "p"))
      (bin ":=" (.postfix .prime (ref "phase")) (lit 3))] ∧
    oneInput.spec.target [.unit 10, .body, .operand 0, .operand 1] = some (callParameter ⟨root, [.unit 10]⟩) :=
  ⟨rfl, rfl, by decide⟩

/-! ### Meaning, derived from the general theorems -/

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

/-- `serveAt`'s body with its parameter read as `actual`. -/
private noncomputable def serveAtWith (ops : DataOperations V) (B : Booleans V) (actual : Meaning V) : Meaning V :=
  fun current next => Logic.and.eval B (B.ofProp (current phaseId = actual current next)) (isPhase ops B next 3)

/-- A literal actual. -/
private noncomputable def numeralActual (ops : DataOperations V) (n : Nat) : Meaning V := fun _ _ => ops.numeral n

/-- The call's meaning is `serveAt`'s body with the actual's meaning bound to
the parameter: the general `denoteCall`, computed by `rfl`. -/
theorem call_meanings :
    oneInput.denoteAction I.data I.booleans rigid (.call (unit 10) argumentSite (.numeral 1)) =
      some (serveAtWith I.data I.booleans (numeralActual I.data 1)) ∧
    twoInput.denoteAction I.data I.booleans rigid (.call (unit 10) argumentSite (.numeral 2)) =
      some (serveAtWith I.data I.booleans (numeralActual I.data 2)) ∧
    phaseInput.denoteAction I.data I.booleans rigid (.call (unit 10) argumentSite .name) =
      some (serveAtWith I.data I.booleans read) :=
  ⟨rfl, rfl, rfl⟩

/-- The state actual `phase` is the state function `phaseId`, by the general
`denoteCall_state`: the parameter reads `phase` now and its prime `phase'`. -/
theorem phase_call_state : ∃ value : (BindingId → V) → V,
    phaseInput.spec.denote I.data I.booleans rigid [] argumentSite .name = some (fun current _ => value current) ∧
    phaseInput.denoteCallWith I.data I.booleans rigid (unit 10) (fun current _ => value current) =
      some (serveAtWith I.data I.booleans read) :=
  FairCallsInput.denoteCall_state rigid (input := phaseInput) (argument := argumentSite) (actual := .name) rfl

private theorem formula_of_certified {input : FairCallsInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next : Meaning V} {observation : List (Meaning V)}
    {clauses : List (FairMeaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses)) :
    form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨_, _, _, _, parts', equal⟩ := FairCallsInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

/-- `safe /\ WF_phase(serveAt(t))` with the actual's meaning `actual`. -/
private noncomputable def callSpec (actual : Meaning V) : Formula (BindingId → V) :=
  fairSpec I.booleans .weak (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
    (serveAtWith I.data I.booleans actual) [read]

theorem one_formula : oneForm.toFormula I rigid = callSpec I (numeralActual I.data 1) :=
  formula_of_certified I rigid one_certified rfl
theorem two_formula : twoForm.toFormula I rigid = callSpec I (numeralActual I.data 2) :=
  formula_of_certified I rigid two_certified rfl
theorem phase_formula : phaseForm.toFormula I rigid = callSpec I read :=
  formula_of_certified I rigid phase_certified rfl

/-- `serveAt(1)` instantiates to the pinned `service`: the certified call and
the certified named `weak` are the same Core formula, although their compiled
forms differ (a data term against split predicates) and do not cross. -/
theorem one_eq_weak : oneForm.toFormula I rigid = weakForm.toFormula I rigid := by
  rw [one_formula, weak_formula]
  rfl

/-- The bulleted mixed list is `fairBulletsSpec` of the call clause and the named clause. -/
theorem mixed_formula : mixedForm.toFormula I rigid =
    fairBulletsSpec I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      [⟨.weak, serveAtWith I.data I.booleans (numeralActual I.data 1), [read]⟩,
        ⟨.strong, serviceMeaning I.data I.booleans, [read]⟩] := by
  obtain ⟨_, _, _, _, parts, equal⟩ := FairCallsInput.certifiesBullets_toFormula I rigid mixed_certified
  have : mixedInput.denoteParts I.data I.booleans rigid = some (initMeaning I.data I.booleans,
      nextMeaning I.data I.booleans, [read],
      [⟨.weak, serveAtWith I.data I.booleans (numeralActual I.data 1), [read]⟩,
        ⟨.strong, serviceMeaning I.data I.booleans, [read]⟩]) := rfl
  rw [this] at parts
  cases parts
  exact equal

private theorem holds_serveAt (actual : Meaning V) (s t : BindingId → V) :
    I.booleans.holds (serveAtWith I.data I.booleans actual s t) ↔
      s phaseId = actual s t ∧ t phaseId = I.data.numeral 3 := by
  simp only [serveAtWith, isPhase, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

private theorem encode_phase (p : Phase) : encode I p phaseId = I.data.numeral p.index := rfl

/-- A safe behavior: `Init` first, then `Next` steps or stutters. -/
private theorem safe_of (distinct : Function.Injective I.data.numeral) {τ : Behavior Phase}
    (start : τ 0 = .start) (steps : ∀ j, Next (τ j) (τ (j + 1)) ∨ τ (j + 1) = τ j) :
    (safety I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]).Sat
      (τ.map (encode I)) :=
  safe_formula I (encode I .start) ▸
    (safe_map_iff I (encode I .start) distinct τ).mpr ((reference_sat_iff τ).mpr ⟨start, steps⟩)

/-- `WF_phase(serveAt(t))` holds when the behavior eventually stays at a phase
where the instantiated action is never enabled. -/
private theorem clause_vacuous {actual : Meaning V} {τ : Behavior Phase} {n : Nat} {p : Phase}
    (stay : ∀ j, n ≤ j → τ j = p)
    (never : ¬ fairEnabled I.booleans (serveAtWith I.data I.booleans actual) [read] (encode I p)) :
    (fairClause I.booleans .weak (serveAtWith I.data I.booleans actual) [read]).Sat (τ.map (encode I)) := by
  rw [fairClause_sat_iff]
  rintro ⟨i, h⟩
  have := h (max i n) (le_max_left _ _)
  simp only [Behavior.map, stay _ (le_max_right _ _)] at this
  exact absurd this never

/-- `WF_phase(serveAt(t))` fails when the behavior eventually stays at a phase
where the instantiated action is enabled and never steps. -/
private theorem clause_rejects {actual : Meaning V} {τ : Behavior Phase} {n : Nat} {p : Phase}
    (stay : ∀ j, n ≤ j → τ j = p) (enabled : fairEnabled I.booleans (serveAtWith I.data I.booleans actual) [read]
      (encode I p)) :
    ¬ (fairClause I.booleans .weak (serveAtWith I.data I.booleans actual) [read]).Sat (τ.map (encode I)) := by
  rw [fairClause_sat_iff]
  intro fair
  obtain ⟨j, hj, -, ne⟩ := fair ⟨n, fun j hj => by simp only [Behavior.map, stay j hj]; exact enabled⟩ n
  simp only [Behavior.map, stay j hj, stay (j + 1) (by omega)] at ne
  exact ne rfl

/-- At an encoded phase `p`, `serveAt(k)` is enabled exactly when `p` has index `k ≠ 3`. -/
private theorem literal_enabled (distinct : Function.Injective I.data.numeral) (k : Nat) (p : Phase) :
    fairEnabled I.booleans (serveAtWith I.data I.booleans (numeralActual I.data k)) [read] (encode I p) ↔
      p.index = k ∧ k ≠ 3 := by
  constructor
  · rintro ⟨t, step, ne⟩
    rw [holds_serveAt] at step
    have index : p.index = k := distinct step.1
    refine ⟨index, fun h3 => ne ?_⟩
    simp only [subscriptValue, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    show t phaseId = encode I p phaseId
    rw [step.2, encode_phase, index, h3]
  · rintro ⟨rfl, h3⟩
    refine ⟨encode I .served, (holds_serveAt I _ _ _).mpr ⟨rfl, rfl⟩, fun h => ?_⟩
    simp only [subscriptValue, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    change I.data.numeral 3 = I.data.numeral p.index at h
    exact h3 (distinct h).symm

/-- `start`, `ready`, `bypass`, then `bypass` forever. -/
def bypassStuck : Behavior Phase := fun j => if j = 0 then .start else if j = 1 then .ready else .bypass

/-- `start`, `ready`, `served`, then `served` forever. -/
def servedStuck : Behavior Phase := fun j => if j = 0 then .start else if j = 1 then .ready else .served

/-- **Changing the actual changes which behavior is fair.** Both behaviors are
safe. Staying `ready` (index 1) violates `WF_phase(serveAt(1))` and satisfies
`WF_phase(serveAt(2))`; staying `bypass` (index 2) does the opposite. -/
theorem actual_changes_fairness (distinct : Function.Injective I.data.numeral) :
    (¬ (oneForm.toFormula I rigid).Sat (stuckRun.map (encode I)) ∧
      (twoForm.toFormula I rigid).Sat (stuckRun.map (encode I))) ∧
    ((oneForm.toFormula I rigid).Sat (bypassStuck.map (encode I)) ∧
      ¬ (twoForm.toFormula I rigid).Sat (bypassStuck.map (encode I))) := by
  have stuckSafe := safe_of I distinct (τ := stuckRun) rfl fun j => by
    rcases j with _ | j
    · exact .inl .begin
    · exact .inr (by simp [stuckRun])
  have bypassSafe := safe_of I distinct (τ := bypassStuck) rfl fun j => by
    rcases j with _ | _ | j
    · exact .inl .begin
    · exact .inl .skip
    · exact .inr (by simp [bypassStuck])
  have stuckStay : ∀ j, 1 ≤ j → stuckRun j = .ready := fun j hj => by simp [stuckRun, show j ≠ 0 by omega]
  have bypassStay : ∀ j, 2 ≤ j → bypassStuck j = .bypass := fun j hj => by
    simp [bypassStuck, show j ≠ 0 by omega, show j ≠ 1 by omega]
  have sat : ∀ actual (τ : Behavior Phase), (callSpec I actual).Sat (τ.map (encode I)) ↔
      (safety I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]).Sat
        (τ.map (encode I)) ∧
      (fairClause I.booleans .weak (serveAtWith I.data I.booleans actual) [read]).Sat (τ.map (encode I)) :=
    fun _ _ => by rw [callSpec, fairSpec_sat_iff, fairClause_sat_iff]
  rw [one_formula, two_formula, sat, sat, sat, sat]
  refine ⟨⟨fun h => clause_rejects I stuckStay ((literal_enabled I distinct 1 _).mpr ⟨rfl, by decide⟩) h.2,
      stuckSafe, clause_vacuous I stuckStay fun h => ?_⟩,
    ⟨bypassSafe, clause_vacuous I bypassStay fun h => ?_⟩,
    fun h => clause_rejects I bypassStay ((literal_enabled I distinct 2 _).mpr ⟨rfl, by decide⟩) h.2⟩
  · exact absurd ((literal_enabled I distinct 2 _).mp h).1 (by decide)
  · exact absurd ((literal_enabled I distinct 1 _).mp h).1 (by decide)

/-- **Nonstuttering enabledness of the state actual.** `serveAt(phase)` is
`phase = phase /\ phase' := 3`. At `served` its raw `ENABLED` holds (the step
to `served` itself), but `ENABLED ⟨serveAt(phase)⟩_phase` does not, so the
certified formula accepts staying `served`; the same clause with the raw test
rejects it. Staying `ready`, where a `phase`-changing step exists, is rejected. -/
theorem phase_nonstuttering (distinct : Function.Injective I.data.numeral) :
    (phaseForm.toFormula I rigid).Sat (servedStuck.map (encode I)) ∧
    (∃ t, I.booleans.holds (serveAtWith I.data I.booleans read (encode I .served) t)) ∧
    ¬ fairEnabled I.booleans (serveAtWith I.data I.booleans read) [read] (encode I .served) ∧
    ¬ (Formula.weakFairWhen (fun s t => I.booleans.holds (serveAtWith I.data I.booleans read s t))
        (subscriptValue [read])
        (Action.enabled fun s t => I.booleans.holds (serveAtWith I.data I.booleans read s t))).Sat
      (servedStuck.map (encode I)) ∧
    ¬ (phaseForm.toFormula I rigid).Sat (stuckRun.map (encode I)) := by
  have never : ¬ fairEnabled I.booleans (serveAtWith I.data I.booleans read) [read] (encode I .served) := by
    rintro ⟨t, step, ne⟩
    rw [holds_serveAt] at step
    apply ne
    simp only [subscriptValue, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact step.2
  have servedStay : ∀ j, 2 ≤ j → servedStuck j = .served := fun j hj => by
    simp [servedStuck, show j ≠ 0 by omega, show j ≠ 1 by omega]
  have stuckStay : ∀ j, 1 ≤ j → stuckRun j = .ready := fun j hj => by simp [stuckRun, show j ≠ 0 by omega]
  have raw : ∃ t, I.booleans.holds (serveAtWith I.data I.booleans read (encode I .served) t) :=
    ⟨encode I .served, (holds_serveAt I _ _ _).mpr ⟨rfl, rfl⟩⟩
  refine ⟨?_, raw, never, ?_, ?_⟩
  · rw [phase_formula, callSpec, fairSpec_sat_iff, ← fairClause_sat_iff]
    refine ⟨safe_of I distinct rfl fun j => ?_, clause_vacuous I servedStay never⟩
    rcases j with _ | _ | j
    · exact .inl .begin
    · exact .inl .serve
    · exact .inr (by simp [servedStuck])
  · rw [Formula.Sat, Formula.holds_weakFairWhen]
    intro fair
    obtain ⟨j, hj, -, same⟩ := fair ⟨2, Nat.zero_le _, fun j _ =>
      ⟨encode I .served, (holds_serveAt I _ _ _).mpr ⟨rfl, rfl⟩⟩⟩ 2 (Nat.zero_le _)
    simp only [Behavior.map, servedStay j hj, servedStay (j + 1) (by omega)] at same
    exact same rfl
  · rw [phase_formula, callSpec, fairSpec_sat_iff, ← fairClause_sat_iff]
    refine fun h => clause_rejects I stuckStay ?_ h.2
    refine ⟨encode I .served, (holds_serveAt I _ _ _).mpr ⟨rfl, rfl⟩, fun h => ?_⟩
    simp only [subscriptValue, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    change I.data.numeral 3 = I.data.numeral 1 at h
    exact absurd (distinct h) (by decide)

end Meaning

/-! ### Kernel controls: the call is bound to its callee, parameter, actual, arity and subscript -/

/-- The input with one reference retargeted. -/
private def retargetRef (path : Path) (id : BindingId) (input : FairCallsInput) : FairCallsInput :=
  { input with spec := { input.spec with references := input.spec.references.map fun (p, reference) =>
      if p = path then (p, { reference with target := id }) else (p, reference) } }

/-- The input with each clause edited. -/
private def withClauses (input : FairCallsInput) (edit : FairActionClause → FairActionClause) : FairCallsInput :=
  { input with clauses := input.clauses.map edit }

/-- The input with its clauses' actions replaced. -/
private def withAction (input : FairCallsInput) (action : FairAction) : FairCallsInput :=
  { input with clauses := input.clauses.map fun clause => { clause with action } }

/-- Changing the actual: the three certificates do not cross, and the literal
`1` recorded as `2`, or as the name at the call site, is rejected. -/
example : oneInput.certifies twoForm = false ∧ twoInput.certifies oneForm = false ∧
    oneInput.certifies phaseForm = false ∧ phaseInput.certifies oneForm = false ∧
    (withAction oneInput (.call (unit 10) argumentSite (.numeral 2))).certifies oneForm = false ∧
    (withAction oneInput (.call (unit 10) argumentSite .name)).certifies oneForm = false := by certDecide

/-- The named `service` and the call `serveAt(1)` mean the same (`one_eq_weak`),
but neither certificate checks the other's compiled form, and the named action
does not check the call's term (the primes sit at different sites). -/
example : oneInput.certifies weakForm = false ∧ weakInput.certifies oneForm = false ∧
    (withAction oneInput (.named (unit 2))).certifies oneForm = false := by certDecide

/-- Retargeting: the callee read as `service` (unit 2, nullary, not recorded) or
recorded at another home, the parameter's use in the body retargeted to
`phase` or to a second parameter, and the state actual moved off its site,
are each rejected. -/
example : (withAction oneInput (.call (unit 2) argumentSite (.numeral 1))).certifies oneForm = false ∧
    { oneInput with callees := oneInput.callees.map fun ((id, _, body) : BindingId × Site × Surface.Expr) =>
      (id, ⟨root, [.unit 2]⟩, body) }.certifies oneForm = false ∧
    (retargetRef [.unit 10, .body, .operand 0, .operand 1] phaseId oneInput).certifies oneForm = false ∧
    (retargetRef [.unit 10, .body, .operand 0, .operand 1] (.declared ⟨root, [.unit 10, .parameter 1]⟩)
      oneInput).certifies oneForm = false ∧
    (withAction phaseInput (.call (unit 10) (callSite.child (.argument 1)) .name)).certifies phaseForm = false := by
  certDecide

/-- Arity and actuals: the reader admits exactly one argument, and a name or a
literal; the check rejects any other actual shape. -/
example : FairCallsInput.actionAt oneInput.spec callSite
      (.ref (.operator (.ident "serveAt")) [.expr (lit 1), .expr (lit 3)] []) = none ∧
    FairCallsInput.actionAt oneInput.spec callSite (.ref (.operator (.ident "serveAt")) [] [.arguments []]) = none ∧
    FairCallsInput.actionAt oneInput.spec callSite (call "serveAt" (.postfix .prime (ref "phase"))) = none ∧
    (withAction oneInput (.call (unit 10) argumentSite (.postfix (.numeral 1)))).certifies oneForm = false := by
  certDecide

/-- Kind and subscript: a flipped kind, an emptied subscript, and the two
subscripts crossed are rejected. -/
example : (withClauses oneInput fun clause => { clause with kind := .strong }).certifies oneForm = false ∧
    (withClauses oneInput fun clause => { clause with subscript := [] }).certifies oneForm = false ∧
    pairInput.certifies pairForm = true ∧ pairInput.certifies oneForm = false ∧
    oneInput.certifies pairForm = false := by certDecide

/-- The bulleted list and the infix chain do not cross. -/
example : mixedInput.certifies mixedForm = false ∧ oneInput.certifiesBullets oneForm = false := by certDecide

end ServiceCycleFairCall

-- Transitive axiom audit of the behavior results.
open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``ServiceCycleBehaviors.agreement, ``ServiceCycleBehaviors.closed,
      ``ServiceCycleBehaviors.safe_behaviors, ``ServiceCycleBehaviors.serve_agreement,
      ``ServiceCycleBehaviors.weak_behaviors, ``ServiceCycleBehaviors.strong_behaviors,
      ``ServiceCycleBehaviors.safe_unique, ``ServiceCycleCertified.safe_certified,
      ``ServiceCycleCertified.safe_parts, ``ServiceCycleCertified.safe_input_tree,
      ``ServiceCycleCertified.safe_formula, ``ServiceCycleCertified.safe_invariant,
      ``ServiceCycleCertified.safe_map_iff, ``ServiceCycleCertified.safe_agrees_native,
      ``ServiceCycleCertified.safe_stutter, ``ServiceCycleCertified.safe_rejects_jump,
      ``ServiceCycleFair.weak_certified, ``ServiceCycleFair.strong_certified, ``ServiceCycleFair.fair_parts,
      ``ServiceCycleFair.fair_input_tree, ``ServiceCycleFair.weak_formula, ``ServiceCycleFair.strong_formula,
      ``ServiceCycleFair.weak_map_iff, ``ServiceCycleFair.strong_map_iff,
      ``ServiceCycleFair.weak_agrees_native, ``ServiceCycleFair.strong_agrees_native,
      ``ServiceCycleFair.bypass_weak_not_strong, ``ServiceCycleFair.weak_rejects_stuck,
      ``ServiceCycleFair.unobserved_accepts_stuck, ``ServiceCycleFair.stutter_certified,
      ``ServiceCycleFair.stutter_formula, ``ServiceCycleFair.stutter_raw_differs,
      ``PassReference.FairInput.certifies_toFormula, ``PassReference.CertifiedFair.toFormula_eq,
      ``PassReference.fairSpec_sat_iff, ``PassReference.CertifiedFair.sat_iff,
      ``PassReference.fairSpec_strong_weak, ``PassReference.lowerFairCertified_fst,
      ``PassReference.Input.checkObservation_denote,
      ``ServiceCycleFairClauses.both_certified, ``ServiceCycleFairClauses.both_parts,
      ``ServiceCycleFairClauses.both_body, ``ServiceCycleFairClauses.both_formula,
      ``ServiceCycleFairClauses.step_clause_iff, ``ServiceCycleFairClauses.serve_clause_iff,
      ``ServiceCycleFairClauses.both_map_iff, ``ServiceCycleFairClauses.both_each_clause,
      ``ServiceCycleFairClauses.strong_accepts_start, ``ServiceCycleFairClauses.weak_clauses_ofFair,
      ``PassReference.FairClausesInput.certifies_toFormula, ``PassReference.CertifiedFairClauses.toFormula_eq,
      ``PassReference.fairClausesConj_sat_iff, ``PassReference.fairClausesSpec_sat_iff,
      ``PassReference.CertifiedFairClauses.sat_iff, ``PassReference.CertifiedFairClauses.sat_stutterInvariant,
      ``PassReference.fairClausesSpec_singleton, ``PassReference.FairClausesInput.certifies_ofFair,
      ``PassReference.FairClausesInput.parts_ofFair, ``PassReference.FairClausesInput.ofRegistry_ofFair,
      ``PassReference.CertifiedFair.toFairClauses, ``PassReference.lowerFairClausesCertified_fst,
      ``ServiceCycleFairBullets.bullets_certified, ``ServiceCycleFairBullets.bullets_parts,
      ``ServiceCycleFairBullets.bullets_body, ``ServiceCycleFairBullets.bullets_formula,
      ``ServiceCycleFairBullets.bullets_formula_ne, ``ServiceCycleFairBullets.bullets_sat_iff_both,
      ``ServiceCycleFairBullets.bullets_map_iff, ``ServiceCycleFairBullets.bullets_each_clause,
      ``PassReference.FairClausesInput.certifiesBullets_toFormula, ``PassReference.CertifiedFairBullets.toFormula_eq,
      ``PassReference.fairBulletsConj_sat_iff, ``PassReference.fairBulletsConj_sat_iff_fairClausesConj,
      ``PassReference.fairBulletsSpec_sat_iff_fairClausesSpec, ``PassReference.CertifiedFairBullets.sat_iff,
      ``PassReference.CertifiedFairBullets.sat_iff_clauses, ``PassReference.CertifiedFairBullets.sat_stutterInvariant,
      ``PassReference.lowerFairBulletsCertified_fst,
      ``ServiceCycleFairCall.one_certified, ``ServiceCycleFairCall.two_certified,
      ``ServiceCycleFairCall.phase_certified, ``ServiceCycleFairCall.mixed_certified,
      ``ServiceCycleFairCall.call_parts, ``ServiceCycleFairCall.callee_tree,
      ``ServiceCycleFairCall.call_meanings, ``ServiceCycleFairCall.phase_call_state,
      ``ServiceCycleFairCall.one_formula, ``ServiceCycleFairCall.two_formula,
      ``ServiceCycleFairCall.phase_formula, ``ServiceCycleFairCall.one_eq_weak,
      ``ServiceCycleFairCall.mixed_formula, ``ServiceCycleFairCall.actual_changes_fairness,
      ``ServiceCycleFairCall.phase_nonstuttering,
      ``PassReference.FairCallsInput.lowerCall_denote, ``PassReference.FairCallsInput.checkAction_denote,
      ``PassReference.FairCallsInput.denoteCall_eq_some, ``PassReference.FairCallsInput.denoteCall_congr,
      ``PassReference.denote_actual_state, ``PassReference.FairCallsInput.denoteCall_state,
      ``PassReference.FairCallsInput.denoteCall_fairEnabled, ``PassReference.FairCallsInput.certifies_toFormula,
      ``PassReference.CertifiedFairCalls.toFormula_eq, ``PassReference.CertifiedFairCalls.sat_iff,
      ``PassReference.CertifiedFairCalls.sat_stutterInvariant, ``PassReference.lowerFairCallsCertified_fst,
      ``PassReference.FairCallsInput.certifiesBullets_toFormula,
      ``PassReference.CertifiedFairCallBullets.toFormula_eq, ``PassReference.CertifiedFairCallBullets.sat_iff,
      ``PassReference.CertifiedFairCallBullets.sat_stutterInvariant,
      ``PassReference.lowerFairCallBulletsCertified_fst] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
