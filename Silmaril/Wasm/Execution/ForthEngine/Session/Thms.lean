module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Laws
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Call

/-! # Composing exact representations and Core invocation proofs -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session

section Conversations

variable {S T U Q A : Type} {f : Transition S Q A} {g : Transition T Q A}
  {k : Transition U Q A} {R : S → T → Prop} {R' : T → U → Prop}

theorem Run.append_iff {s t : S} {qs qs' : List Q} {as : List A} :
    Run f s (qs ++ qs') t as ↔
      ∃ u xs ys, Run f s qs u xs ∧ Run f u qs' t ys ∧ as = xs ++ ys :=
  Proofs.run_append

/-- Also useful when a nondeterministic target only admits a forward simulation. -/
theorem Run.forward
    (h : ∀ {s t q s' a}, R s t → f s q s' a → ∃ t', g t q t' a ∧ R s' t')
    {s t qs s' as} (hr : R s t) (run : Run f s qs s' as) :
    ∃ t', Run g t qs t' as ∧ R s' t' :=
  Proofs.run_forward h hr run

theorem Run.mono {f' : Transition S Q A} {s t qs as}
    (h : ∀ {s q t a}, f s q t a → f' s q t a) (run : Run f s qs t as) : Run f' s qs t as := by
  induction run with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (h step) ih

theorem Run.invariant {I : S → Prop} {s t qs as}
    (h : ∀ {s q t a}, I s → f s q t a → I t) (run : Run f s qs t as) (hs : I s) : I t := by
  induction run with
  | nil => exact hs
  | cons step _ ih => exact ih (h hs step)

theorem Run.unique (single : ∀ {s q t u a b}, f s q t a → f s q u b → t = u ∧ a = b)
    {s t u qs as bs} (l : Run f s qs t as) (r : Run f s qs u bs) : t = u ∧ as = bs :=
  Proofs.run_unique (f := f) single l r

theorem Run.map_iff {B : Type} (encode : B → Q) {s t : S} {qs : List B} {as : List A} :
    Run (fun s q => f s (encode q)) s qs t as ↔ Run f s (qs.map encode) t as :=
  Proofs.run_map encode

/-- Compose the representation of an abstract machine by an image with the
representation of the image by a resident store. -/
theorem Exact.comp (h : Exact f g R) (h' : Exact g k R') :
    Exact f k (fun s u => ∃ t, R s t ∧ R' t u) :=
  Proofs.comp h h'

/-- All finite lists of requests, with the same list of answers and related
final states in both directions. The relation can be used again at that point. -/
theorem Exact.runs (h : Exact f g R) : Exact (Run f) (Run g) R :=
  ⟨Run.forward h.forward, Run.forward (f := g) (g := f) (R := fun t s => R s t) h.backward⟩

/-- Apply to `h.runs` to compare reply lists and final-state observations. -/
theorem Exact.observes_iff (h : Exact f g R) {s t q a} (hr : R s t)
    {L : S → Prop} {M : T → Prop} (matchPost : ∀ {x y}, R x y → (L x ↔ M y)) :
    (∃ x, f s q x a ∧ L x) ↔ (∃ y, g t q y a ∧ M y) :=
  Proofs.observes_iff h hr matchPost

/-- Totality on related states and target uniqueness discharge the reverse
direction. Partial commands need a separate argument for that direction. -/
theorem Exact.of_forward
    (total : ∀ {s t}, R s t → ∀ q, ∃ s' a, f s q s' a)
    (forth : ∀ {s t q s' a}, R s t → f s q s' a → ∃ t', g t q t' a ∧ R s' t')
    (unique : ∀ {t q u v a b}, g t q u a → g t q v b → u = v ∧ a = b) :
    Exact f g R :=
  Proofs.of_forward total forth unique

end Conversations

open Core Numerics SingleThreaded SingleThreaded.Det
variable {H Q A : Type} {P : Profile} {host : HostSemantics H} {mi : ModuleInst}
  {s t u : Store H} {q : Request} {a : Nat} {o : GrowOracle} {r r' : Reply}

theorem Call.rejected_iff :
    Call P host mi s q t .rejected ↔ (¬ ∃ a, Admitted mi s q a) ∧ t = s := by
  constructor
  · intro h; cases h with | reject bad => exact ⟨bad, rfl⟩
  · rintro ⟨bad, rfl⟩; exact .reject bad

theorem Call.admitted_iff (ok : Admitted mi s q a) :
    Call P host mi s q t r ↔ ∃ final res,
      Entry.Finishes P host (Core.invoke s a q.args) final res ∧ t = final.store ∧ r = .done res :=
  Proofs.admitted_iff ok

/-- Plug in the operational proof of the exported function, including the
invoke wrapper. No model-specific evaluator occurs in the conclusion. -/
theorem Call.of_steps {res : Result} {frame : Frame} (ok : Admitted mi s q a)
    (h : Steps P host (Core.invoke s a q.args) ⟨t, frame, res.toAdmin⟩) :
    Call P host mi s q t (.done res) :=
  .invoke ok ⟨h, rfl⟩

theorem Call.unique (h : Call (profile o) noHost mi s q t r)
    (h' : Call (profile o) noHost mi s q u r') : t = u ∧ r = r' :=
  Proofs.unique h h'

theorem view_unique {encode : Q → Request} {observe : Q → Store H → Reply → A}
    {x : Q} {b c : A} (h : view (Call (profile o) noHost mi) encode observe s x t b)
    (h' : view (Call (profile o) noHost mi) encode observe s x u c) : t = u ∧ b = c :=
  Proofs.view_unique h h'

/-- One witnessed answer rules out an infinite reduction of that invocation. -/
theorem Call.not_diverges (ok : Admitted mi s q a) (h : Call (profile o) noHost mi s q t r) :
    ¬ Diverges (profile o) noHost (Core.invoke s a q.args) :=
  Proofs.not_diverges ok h

/-- Inclusion in Core's permitted outcomes, also for a failing grow oracle. -/
theorem Call.permitted (nd : Bool) (h : Call (profile o) host mi s q t r) :
    Call (Profile.spec nd {}) host mi s q t r :=
  Proofs.permitted nd h

theorem Run.permitted {qs : List Request} {rs : List Reply} (nd : Bool)
    (run : Run (Call (profile o) host mi) s qs t rs) :
    Run (Call (Profile.spec nd {}) host mi) s qs t rs :=
  Run.mono (Call.permitted nd) run

theorem Loaded.permitted {input : Entry.ModuleInput H} {ready : Entry.Ready H}
    (nd : Bool) (h : Loaded (profile o) host input ready) :
    Loaded (Profile.spec nd {}) host input ready :=
  Proofs.loaded_permitted nd h

/-- An alternative to totality for partial commands such as an unbounded
drive loop. A divergent case requires a proof of actual Core divergence. -/
theorem Exact.of_runs_or_diverges {S : Type} {f : Transition S Q A} {R : S → Store H → Prop}
    {encode : Q → Request} {observe : Q → Store H → Reply → A}
    (complete : ∀ {x s}, R x s → ∀ q, (∃ y b, f x q y b) ∨
      ∃ a, Admitted mi s (encode q) a ∧ Diverges (profile o) noHost (Core.invoke s a (encode q).args))
    (forth : ∀ {x s q y b}, R x s → f x q y b →
      ∃ t, view (Call (profile o) noHost mi) encode observe s q t b ∧ R y t) :
    Exact f (view (Call (profile o) noHost mi) encode observe) R :=
  Proofs.of_runs_or_diverges complete forth

end Silmaril.Wasm.Execution.ForthEngine.Session
