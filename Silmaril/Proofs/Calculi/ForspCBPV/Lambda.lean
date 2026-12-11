module

public import Silmaril.Calculi.ForspCBPV.Lambda

public section
namespace Silmaril.Calculi.ForspCBPV.Proofs

variable {D : Type} {δ : Ops D}

private theorem findCBV {ρ : CBV.Context D} {σ : Env D} {x : String} {v}
    (matchEnv : CBV.Matches ρ σ) (found : ρ.find x = some v) :
    ∃ w, σ.find (.user x) = some w ∧ CBV.Represents v w := by
  match matchEnv with
  | .nil => cases found
  | .fn w h => simpa [Env.find] using findCBV h found
  | .bind y hv h =>
    by_cases e : x = y
    · simp [CBV.Context.find, e] at found
      subst v
      exact ⟨_, by simp [Env.find, e], hv⟩
    · simp [CBV.Context.find, e] at found
      simpa [Env.find, e] using findCBV h found
termination_by structural matchEnv

theorem cbv {ρ : CBV.Context D} {m v} (h : CBV.Eval ρ m v) {σ}
    (he : CBV.Matches ρ σ) :
    ∃ w, CBV.Represents v w ∧ Eval δ σ (CBV.translate m) (.ret w) := by
  induction h generalizing σ with
  | var hv =>
    obtain ⟨w, hw, hr⟩ := findCBV he hv
    exact ⟨w, hr, .ret hw⟩
  | lit => exact ⟨_, .lit _, .ret rfl⟩
  | lam => exact ⟨_, .lam _ _ he, .ret rfl⟩
  | app _ _ _ ihf iha ihm =>
    obtain ⟨f, hf, ef⟩ := ihf he
    obtain ⟨a, ha, ea⟩ := iha (.fn f he)
    cases hf with
    | lam x m hc =>
      obtain ⟨w, hw, em⟩ := ihm (.bind _ ha hc)
      exact ⟨w, hw, .bind ef (.bind ea (.app rfl (.force rfl .lam) em))⟩

theorem findCBN {ρ : CBN.Context D} {x a σ} (h : ρ.find x = some (a, σ)) :
    ρ.embed.find (.user x) = some (.thunk (CBN.translate a) σ.embed) := by
  induction ρ with
  | nil => cases h
  | bind y b caller tail _ ih =>
    by_cases e : x = y
    · simp [CBN.Context.find, e] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [CBN.Context.embed, Env.find, e]
    · simp [CBN.Context.find, e] at h
      simpa [CBN.Context.embed, Env.find, e] using ih h

theorem cbn {ρ : CBN.Context D} {m v} (h : CBN.Eval ρ m v) :
    Eval δ ρ.embed (CBN.translate m) v.embed := by
  induction h with
  | var h _ ih => exact .force (findCBN h) ih
  | lit => exact .ret rfl
  | lam => exact .lam
  | app _ _ ihf ihm => exact .app rfl ihf ihm

end Silmaril.Calculi.ForspCBPV.Proofs
