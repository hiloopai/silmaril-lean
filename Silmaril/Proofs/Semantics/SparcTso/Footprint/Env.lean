module

public import Silmaril.Proofs.Semantics.SparcTso.Footprint.Basic

/-!
# Proofs: environment footprints `⟦L⟧*` (Prop. 3.9)

`⟦L⟧*` consists exactly of the footsteps `(σ, τ)` without buffer locations whose
initial state is defined at exactly the locations written in `L` (with arbitrary
values) and whose final state maps each location to its last write in `L`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Footprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso BState Footstep

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-- The shape of the footsteps of `⟦L⟧*`. -/
def EnvShape (L : List (Loc × Val)) (s : Footstep Loc Val) : Prop :=
  (∀ x, s.1 (.buf x) = none) ∧ (∀ x, s.2 (.buf x) = none) ∧
    (∀ x, (s.1 (.glob x)).isSome ↔ x ∈ L.map Prod.fst) ∧
    (∀ x, s.2 (.glob x) = lastWrite L x)

theorem lastWrite_isSome (L : List (Loc × Val)) (x : Loc) :
    (lastWrite L x).isSome ↔ x ∈ L.map Prod.fst := by
  induction L with
  | nil => simp [lastWrite]
  | cons p L ih =>
    obtain ⟨y, w⟩ := p
    simp only [lastWrite, List.map_cons, List.mem_cons]
    by_cases hy : y = x
    · subst hy; cases lastWrite L y <;> simp
    · simp [hy, Ne.symm hy, ← ih]

theorem lastWrite_append_of_not_mem (L₁ L₂ : List (Loc × Val)) (x : Loc) (v : Val)
    (h : x ∉ L₂.map Prod.fst) : lastWrite (L₁ ++ (x, v) :: L₂) x = some v := by
  induction L₁ with
  | nil =>
    have : lastWrite L₂ x = none := by
      cases h' : lastWrite L₂ x with
      | none => rfl
      | some _ => exact absurd ((lastWrite_isSome L₂ x).1 (by simp [h'])) h
    simp [lastWrite, this]
  | cons p L ih =>
    obtain ⟨y, w⟩ := p
    simp [lastWrite, ih]

theorem gl_glob (x y : Loc) (v : Val) :
    (gl x v : BState Loc Val) (.glob y) = if y = x then some v else none := rfl

theorem gl_buf (x y : Loc) (v : Val) : (gl x v : BState Loc Val) (.buf y) = none := rfl

theorem mem_envFp_iff (L : List (Loc × Val)) (s : Footstep Loc Val) :
    s ∈ envFp L ↔ EnvShape L s := by
  induction L generalizing s with
  | nil =>
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ => by simp, fun _ => rfl⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      obtain ⟨σ, τ⟩ := s
      have e₁ : σ = empty := by
        funext l; cases l with
        | glob x => simpa using h₃ x
        | buf x => exact h₁ x
      have e₂ : τ = empty := by
        funext l; cases l with
        | glob x => exact h₄ x
        | buf x => exact h₂ x
      subst e₁ e₂; rfl
  | cons p L ih =>
    obtain ⟨y, w⟩ := p
    constructor
    · rintro ⟨_, ⟨v', rfl⟩, s₂, hs₂, -, rfl⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := (ih s₂).1 hs₂
      refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
      · simp [Footstep.seq, gl_buf, h₁]
      · simp [Footstep.seq, gl_buf, h₂]
      · by_cases hx : x = y
        · subst hx; simp [Footstep.seq, gl_glob]
        · simp [Footstep.seq, gl_glob, hx, h₃]
      · by_cases hx : x = y
        · subst hx; simp [Footstep.seq, gl_glob, h₄, lastWrite]
        · simp [Footstep.seq, gl_glob, hx, h₄, lastWrite, Ne.symm hx]
    · obtain ⟨σ, τ⟩ := s
      rintro ⟨h₁, h₂, h₃, h₄⟩
      simp only at h₁ h₂ h₃ h₄
      have hy : (σ (.glob y)).isSome := (h₃ y).2 (by simp)
      let σ₂ : BState Loc Val := fun
        | .glob x => if x = y then (if y ∈ L.map Prod.fst then some w else none) else σ (.glob x)
        | .buf _ => none
      let τ₂ : BState Loc Val := fun
        | .glob x => lastWrite L x
        | .buf _ => none
      refine ⟨(gl y ((σ (.glob y)).get hy), gl y w), ⟨_, rfl⟩, (σ₂, τ₂), ?_, ?_, ?_⟩
      · refine (ih _).2 ⟨fun _ => rfl, fun _ => rfl, fun x => ?_, fun _ => rfl⟩
        by_cases hx : x = y
        · subst hx; by_cases hm : x ∈ L.map Prod.fst <;> simp [σ₂, hm]
        · have := h₃ x
          simp only [List.map_cons, List.mem_cons, hx, false_or] at this
          simpa [σ₂, hx] using this
      · intro l a b ha hb
        cases l with
        | glob x =>
          by_cases hx : x = y
          · subst hx
            simp only [upd_apply, gl_glob, ite_true, Option.some_or] at ha
            by_cases hm : x ∈ L.map Prod.fst <;> simp_all [σ₂]
          · simp [gl_glob, hx] at ha
        | buf x => simp [gl_buf] at ha
      · refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
        · cases l with
          | glob x =>
            by_cases hx : x = y
            · subst hx; simp [Footstep.seq, gl_glob]
            · simp [Footstep.seq, gl_glob, hx, σ₂]
          | buf x => simp [Footstep.seq, gl_buf, h₁, σ₂]
        · cases l with
          | glob x =>
            by_cases hx : x = y
            · subst hx; simp [Footstep.seq, gl_glob, h₄, lastWrite, τ₂]
            · simp [Footstep.seq, gl_glob, hx, h₄, lastWrite, Ne.symm hx, τ₂]
          | buf x => simp [Footstep.seq, gl_buf, h₂, τ₂]

theorem envFp_dom_eq {L : List (Loc × Val)} {s : Footstep Loc Val} (h : s ∈ envFp L) :
    s.1.dom = s.2.dom := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_envFp_iff L s).1 h
  ext l
  cases l with
  | glob x => simp only [dom, Set.mem_ofPred_eq, h₃ x, h₄ x, lastWrite_isSome]
  | buf x => simp [dom, h₁ x, h₂ x]

theorem envFp_upd {L : List (Loc × Val)} {s : Footstep Loc Val} (h : s ∈ envFp L)
    {x : Loc} (hx : (s.1 (.glob x)).isSome) (v : Val) : (upd s.1 (gl x v), s.2) ∈ envFp L := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_envFp_iff L s).1 h
  refine (mem_envFp_iff L _).2 ⟨fun y => ?_, h₂, fun y => ?_, h₄⟩
  · simp [gl_buf, h₁ y]
  · by_cases hy : y = x
    · subst hy; simp [gl_glob, ← h₃ y, hx]
    · simp [gl_glob, hy, h₃ y]

end Silmaril.Proofs.Semantics.SparcTso.Footprint
