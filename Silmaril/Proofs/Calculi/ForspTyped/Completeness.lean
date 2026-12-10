module

public import Silmaril.Calculi.ForspTyped.Partial.Defs
import Silmaril.Proofs.Calculi.ForspTyped.FixedPoint

/-! # Every finite execution is included in the partial denotation -/

namespace Silmaril.Calculi.ForspTyped.Partial.Proofs

open Forsp

variable {S D P W : Type} [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)

/-- Interpret saved frames for the backwards induction on executions. -/
private def frames : List (Obj S D P × Forsp.Env S D P) → Transformer S D P W
  | [] => pureT
  | (rest, env) :: k => fun st => seq (denote rules spec rest) (frames k) { st with env }

private def meaning : ListResult S D P W → Outcome S D P W → Prop
  | .done st => pureT st
  | .error e st => fault e st
  | .more ⟨.code body, st, k⟩ => seq (denote rules spec body) (frames rules spec k) st
  | .more ⟨.force v rest, st, k⟩ =>
    seq (calls rules spec v) (seq (denote rules spec rest) (frames rules spec k)) st

variable {rules spec} {body tail v : Obj S D P} {st : ListStore S D P W}
variable {r : Outcome S D P W} {c : ListConfig S D P W} {out : ListResult S D P W}

public theorem symbol {x : S} (hx : x ≠ rules.quote) (i : Nat) :
    denote rules spec (.pair (.sym x) tail i) =
      seq (resolve (calls rules spec) x) (denote rules spec tail) := by
  unfold denote
  rw [interpret.eq_def]
  simp only [hx, ↓reduceIte]

public theorem thunk (h : body.isSpine = true) (i : Nat) :
    denote rules spec (.pair body tail i) =
      seq (capture rules body) (denote rules spec tail) := by
  cases body <;> first | rfl | cases h

public theorem literal (h : v.isLiteral = true) (i : Nat) :
    denote rules spec (.pair v tail i) =
      seq (push v) (denote rules spec tail) := by
  cases v <;> first | rfl | cases h

public theorem passive (h : v.isPassive = true) : calls rules spec v = push v := by
  rw [calls_fixed]
  cases v <;> first | rfl | cases h

private theorem return_scope {env : Forsp.Env S D P} {k}
    (h : seq (denote rules spec body) (frames rules spec ((tail, st.env) :: k))
      { st with env } r) :
    seq (scope env (denote rules spec body))
      (seq (denote rules spec tail) (frames rules spec k)) st r := by
  obtain ⟨mid, hb, hk⟩ := h
  cases mid with
  | ok out => exact ⟨.ok { out with env := st.env }, ⟨_, hb, rfl⟩, hk⟩
  | error e => exact ⟨.error e, ⟨_, hb, rfl⟩, hk⟩

private theorem backwards (step : Step rules spec c out) (h : meaning rules spec out r) :
    meaning rules spec (.more c) r := by
  cases step <;> simp only [meaning] at h ⊢
  case done => exact ⟨_, rfl, h⟩
  case ret => exact ⟨_, rfl, h⟩
  case improper body st k hs =>
    cases body <;> first | exact ⟨_, rfl, h⟩ | cases hs
  case quote =>
    simp only [denote, interpret, ↓reduceIte, seq_assoc]
    exact ⟨_, rfl, h⟩
  case missingQuote =>
    simp only [denote, interpret, ↓reduceIte]
    exact ⟨_, rfl, h⟩
  case improperQuote tail i st k hs =>
    cases tail <;> simp only [denote, interpret, ↓reduceIte] <;>
      first | exact ⟨_, rfl, h⟩ | cases hs
  case resolve hx hv =>
    rw [symbol hx, seq_assoc]
    obtain ⟨mid, ha, hk⟩ := h
    exact ⟨mid, by simpa [resolve, hv] using ha, hk⟩
  case unbound x rest i st k hx hv =>
    rw [symbol hx, seq_assoc]
    exact ⟨.error (.unbound x, st), by simp [resolve, hv, fault], h⟩
  case thunk hs =>
    rw [thunk hs, seq_assoc]
    exact ⟨_, rfl, h⟩
  case literal hl =>
    rw [literal hl, seq_assoc]
    exact ⟨_, rfl, h⟩
  case call =>
    rw [calls_fixed]
    exact return_scope h
  case passive hp =>
    rw [passive hp]
    exact ⟨_, rfl, h⟩
  case next reply =>
    rw [calls_fixed]
    exact ⟨_, ⟨_, _, reply, rfl⟩, h⟩
  case force reply =>
    rw [calls_fixed]
    obtain ⟨mid, ha, hk⟩ := h
    exact ⟨mid, ⟨_, _, reply, ha⟩, hk⟩
  case compute p body rest st st' k reply =>
    rw [calls_fixed]
    obtain ⟨mid, hb, hk⟩ := return_scope (st := st') (env := st'.env) h
    exact ⟨mid, ⟨_, _, reply, hb⟩, hk⟩
  case fail reply =>
    rw [calls_fixed]
    exact ⟨_, ⟨_, _, reply, rfl⟩, h⟩

private theorem runs_backwards {n} (run : Runs rules spec n c out)
    (h : meaning rules spec out r) : meaning rules spec (.more c) r := by
  induction run with
  | zero => exact h
  | done step | error step => exact backwards step h
  | step step _ ih => exact backwards step (ih h)

public theorem complete {n} (run : Runs rules spec n ⟨.code body, st, []⟩ (result r)) :
    denote rules spec body st r := by
  have h := runs_backwards (r := r) run (by cases r <;> rfl)
  simpa only [meaning, frames, seq_pure] using h

end Silmaril.Calculi.ForspTyped.Partial.Proofs
