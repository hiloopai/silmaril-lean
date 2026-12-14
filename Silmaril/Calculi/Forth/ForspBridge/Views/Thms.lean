module

public import Silmaril.Calculi.Forth.ForspBridge.Views.Defs
public import Silmaril.Calculi.Forth.ForspBridge.Institution.Thms
public import Silmaril.Calculi.Forth.Institution.Languages.Thms
public import Silmaril.Calculi.Forth.Institution.Observed.Thms
import Silmaril.Proofs.Calculi.Forth.ForspBridge.Views

/-! # Satisfaction at a shared observation interface -/

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Model
open CategoryTheory
open Institution (System finite stackOnly)

variable {X Y : Vocabulary} (M : Model X) {I O : Type} {Z : System → Type*}
variable (v : ∀ t : System, finite.Result t → Z t → Prop) (pack : Z M.guest.target → I × O)

/-- Exact image even when the view drops outcomes or relates one outcome
to several labels. No injectivity is needed for this set equality. -/
theorem projected_behavior (ws : List X.alphabet.Word) :
    (M.projectHost (v M.guest.target) pack).behavior (program ws) =
      pack '' M.guest.behavior (finite.project v) ws :=
  Proofs.projected M v pack ws

/-- Only the representation of the chosen labels must be injective.
The original full outcomes need not be recoverable from those labels. -/
theorem projected_sat_iff (hi : Function.Injective pack) (φ : Institution.Sentence X.alphabet) :
    (M.projectHost (v M.guest.target) pack).Sat (sentence φ) ↔
      M.guest.Sat (finite.project v) φ :=
  M.guest.sat_map_iff _ program _ pack hi (M.projected_behavior v pack) φ

theorem projectHost_reduct (σ : Y ⟶ X) :
    (M.reduct σ).projectHost (v M.guest.target) pack =
      (M.projectHost (v M.guest.target) pack).reduct (signatures.map σ) :=
  Proofs.projectedReduct M v pack σ

theorem stack_sat_iff (φ : Institution.Sentence X.alphabet) :
    M.stackHost.Sat (sentence φ) ↔ M.guest.Sat stackOnly φ :=
  M.projected_sat_iff (Z := fun t => List t.sig.Atom × Outcome t.sig.Atom)
    (fun _ io e => (io.1.stack, io.2.outcome) = e) id Function.injective_id φ

variable (L : Institution.Model X.alphabet Presentation.sig)
    (hi : Function.Injective L.names.name) [DecidableEq L.target.sig.Name]
    (es : Embedding.Entries L.target.sig.Atom L.target.sig.Name L.target.sig.Op)
    (hd : ∀ n, lookup n es = L.target.machine.dict n)

/-- The original ground interpreter runs on the original target handler. -/
theorem ofLegacy_spec :
    (ofLegacy L hi es hd).stackHost.spec = Forsp.graph (Embedding.Target.lift es L.target.machine).handler :=
  (liftSpec_graph (Embedding.Target.lift es L.target.machine) (Effects.pureHandler L.target.machine)).trans
    (congrArg Forsp.graph (forward_pure es L.target.machine))

/-- Equations and refinements in the original Forth evaluation institution
are exactly those of the projected Forsp model. -/
theorem legacy_sat_iff (φ : Institution.Sentence X.alphabet) :
    (ofLegacy L hi es hd).stackHost.Sat (sentence φ) ↔ L.Sat Institution.legacy φ :=
  ((ofLegacy L hi es hd).stack_sat_iff φ).trans (L.sat_lift_iff φ)

end Silmaril.Calculi.Forth.ForspBridge.Model
