module

public import Silmaril.Calculi.ForspTyped.Partial.Defs

/-! # Composition and the least solution of the Forsp application equations -/

public section
namespace Silmaril.Calculi.ForspTyped.Partial.Proofs

open Forsp

variable {S D P W : Type}
variable {f f' g g' : Transformer S D P W}

theorem seq_assoc (f g h : Transformer S D P W) :
    seq (seq f g) h = seq f (seq g h) := by
  funext st out
  apply propext
  constructor
  · rintro ⟨y, ⟨x, hf, hg⟩, hh⟩
    cases x with
    | ok _ => exact ⟨_, hf, y, hg, hh⟩
    | error e => subst y; exact ⟨_, hf, hh⟩
  · rintro ⟨x, hf, hgh⟩
    cases x with
    | ok _ =>
      obtain ⟨y, hg, hh⟩ := hgh
      exact ⟨y, ⟨_, hf, hg⟩, hh⟩
    | error e => exact ⟨.error e, ⟨_, hf, rfl⟩, hgh⟩

theorem seq_pure (f : Transformer S D P W) : seq f pureT = f := by
  funext st r
  apply propext
  constructor
  · rintro ⟨mid, hf, hr⟩
    cases mid <;> subst r <;> exact hf
  · intro hf
    exact ⟨r, hf, by cases r <;> rfl⟩

theorem pure_seq (f : Transformer S D P W) : seq pureT f = f := by
  funext st r
  simp [seq, pureT, after]

private def Le (f g : Transformer S D P W) : Prop := ∀ st r, f st r → g st r

private theorem le_refl : Le f f := fun _ _ h => h

private theorem seq_mono (hf : Le f f') (hg : Le g g') : Le (seq f g) (seq f' g') := by
  rintro st r ⟨mid, h, k⟩
  refine ⟨mid, hf _ _ h, ?_⟩
  cases mid with
  | ok _ => exact hg _ _ k
  | error _ => exact k

private theorem scope_mono (env : Forsp.Env S D P) (h : Le f g) :
    Le (scope env f) (scope env g) :=
  fun _ _ k => seq_mono h le_refl _ _ k

variable [DecidableEq S] {rules : Rules S W} {spec : PrimSpec S D P W}
variable {app app' : Calls S D P W}

theorem interpret_mono (h : Below app app') :
    Below (interpret rules app) (interpret rules app') := by
  intro body
  change Le _ _
  induction body using interpret.induct rules with
  | case1 => exact le_refl
  | case2 _ _ _ _ ih =>
    simp only [interpret, ↓reduceIte]
    exact seq_mono le_refl ih
  | case3 => simp only [interpret, ↓reduceIte]; exact le_refl
  | case4 tail i hp hn =>
    simp only [interpret, ↓reduceIte]
    exact le_refl
  | case5 tail i x hx ih =>
    rw [interpret.eq_def, interpret.eq_def]
    simp only [hx, ↓reduceIte]
    refine seq_mono ?_ ih
    intro st r
    unfold resolve
    cases lookup x st.env with
    | none => exact id
    | some v => exact h v st r
  | case6 cmd tail i hn ih =>
    simp only [interpret]
    exact seq_mono le_refl ih
  | case7 body hn hp => simp only [interpret]; exact le_refl

theorem unfold_mono (h : Below app app') :
    Below (unfoldCalls rules spec app) (unfoldCalls rules spec app') := by
  intro v
  cases v with
  | closure body env _ => exact scope_mono env (interpret_mono h body)
  | prim p =>
    rintro st r ⟨act, out, reply, k⟩
    refine ⟨act, out, reply, ?_⟩
    cases act with
    | force v => exact h v _ _ k
    | compute body => exact scope_mono _ (interpret_mono h body) _ _ k
    | next | fail => exact k
  | nil | sym | data | pair => exact fun _ _ k => k

theorem calls_fixed (rules : Rules S W) (spec : PrimSpec S D P W) :
    calls rules spec = unfoldCalls rules spec (calls rules spec) := by
  have pre : Below (unfoldCalls rules spec (calls rules spec)) (calls rules spec) := by
    intro v st r hv f hf
    apply hf
    exact unfold_mono (fun _ _ _ h => h f hf) v st r hv
  funext v st r
  exact propext ⟨fun h => h _ (unfold_mono pre), pre v st r⟩

end Silmaril.Calculi.ForspTyped.Partial.Proofs
