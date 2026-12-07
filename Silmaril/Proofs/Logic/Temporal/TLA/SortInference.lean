module

public import Silmaril.Logic.Temporal.TLA.SortInference.Defs
public import Silmaril.Logic.Temporal.TLA.SortConstraints.Thms

/-! Proofs that `generate` reflects and preserves `HasSort`. -/

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.SortInference

open Silmaril.Logic.Temporal.TLA.SortInference
open Silmaril.Logic.Temporal.TLA.SortConstraints
  (Constraint admissible assignments mem_assignments solve_sound solve_complete)

variable {α : Type}

/-! ## The generation monad -/

theorem run_bind_ok {β γ : Type} {x : Gen α β} {f : β → Gen α γ} {s s' : List (Constraint α)} {c : γ} :
    (x >>= f).run s = .ok (c, s') ↔ ∃ b s₁, x.run s = .ok (b, s₁) ∧ (f b).run s₁ = .ok (c, s') := by
  rw [StateT.run_bind]
  generalize x.run s = r
  rcases r with _ | ⟨b, s₁⟩
  · simp [bind, Except.bind]
  · simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨hb, hs⟩, h⟩ => hb ▸ hs ▸ h⟩

theorem run_bind_error {β γ : Type} {x : Gen α β} {f : β → Gen α γ} {s : List (Constraint α)} {r : Stop} :
    (x >>= f).run s = .error r ↔
      x.run s = .error r ∨ ∃ b s₁, x.run s = .ok (b, s₁) ∧ (f b).run s₁ = .error r := by
  rw [StateT.run_bind]
  generalize x.run s = r
  rcases r with _ | ⟨b, s₁⟩
  · simp [bind, Except.bind]
  · simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_or]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨hb, hs⟩, h⟩ => hb ▸ hs ▸ h⟩

theorem run_pure {β : Type} {b c : β} {s s' : List (Constraint α)} :
    (pure b : Gen α β).run s = .ok (c, s') ↔ b = c ∧ s = s' := by
  change Except.ok (b, s) = _ ↔ _
  simp [Prod.ext_iff]

theorem run_pure_error {β : Type} {b : β} {s : List (Constraint α)} {r : Stop} :
    (pure b : Gen α β).run s ≠ .error r := by
  change Except.ok (b, s) ≠ _
  simp

/-- The constraints in a list all hold. -/
@[expose] def Holds (new : List (Constraint α)) (assignment : List α) : Prop := ∀ c ∈ new, c.Holds assignment

theorem holds_append {new new' : List (Constraint α)} {assignment : List α} :
    Holds (new ++ new') assignment ↔ Holds new assignment ∧ Holds new' assignment := by
  simp [Holds, or_imp, forall_and]

theorem holds_nil {assignment : List α} : Holds ([] : List (Constraint α)) assignment := by
  simp [Holds]

/-! ## Unification -/

section

variable [DecidableEq α]

theorem unify_ok {a b : SortTerm α} {s s' : List (Constraint α)} {u : Unit}
    (h : (a.unify b).run s = .ok (u, s')) :
    ∃ new, s' = new ++ s ∧ ∀ assignment,
      Holds new assignment ↔ ∃ x, a.eval assignment = some x ∧ b.eval assignment = some x := by
  cases a <;> cases b
  case known.known a b =>
    simp only [SortTerm.unify] at h
    split at h
    · rename_i hab
      subst hab
      obtain ⟨-, rfl⟩ := run_pure.mp h
      exact ⟨[], rfl, fun _ => by simp [holds_nil, SortTerm.eval]⟩
    · cases h
  all_goals
    simp only [SortTerm.unify] at h
    change Except.ok _ = _ at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨[_], rfl, fun assignment => ?_⟩
    simp only [Holds, List.mem_singleton, forall_eq, Constraint.Holds, SortTerm.eval]
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hx, h⟩ => Option.some.inj hx ▸ h⟩
  · exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, hx⟩ => Option.some.inj hx ▸ h⟩
  · constructor
    · rintro ⟨hs, he⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨x, hx, he ▸ hx⟩
    · rintro ⟨x, hi, hj⟩
      exact ⟨by simp [hi], hi.trans hj.symm⟩

theorem unify_error {a b : SortTerm α} {s : List (Constraint α)} {r : Stop}
    (h : (a.unify b).run s = .error r) (assignment : List α) :
    ¬ ∃ x, a.eval assignment = some x ∧ b.eval assignment = some x := by
  cases a <;> cases b
  case known.known a b =>
    simp only [SortTerm.unify] at h
    split at h
    · cases h
    · rename_i hab
      simp only [SortTerm.eval, Option.some.injEq]
      rintro ⟨x, rfl, rfl⟩
      exact hab rfl
  all_goals
    simp only [SortTerm.unify] at h
    cases h

end

/-! ## Generation -/

/-- What generation establishes about `e`, its sort term `t` and its new constraints. -/
@[expose] def Spec (e : Expr α) (t : SortTerm α) (new : List (Constraint α)) : Prop :=
  ∀ assignment,
    (∀ x, HasSort assignment e x → Holds new assignment ∧ t.eval assignment = some x) ∧
    (e.Scoped assignment.length → Holds new assignment →
      ∃ x, t.eval assignment = some x ∧ HasSort assignment e x)

theorem hasSort_unique {assignment : List α} :
    ∀ {e : Expr α} {x y : α}, HasSort assignment e x → HasSort assignment e y → x = y
  | _, _, _, .param hx, .param hy => Option.some.inj (hx.symm.trans hy)
  | _, _, _, .known, .known => rfl
  | _, _, _, .unary _, .unary _ => rfl
  | _, _, _, .binary _ _, .binary _ _ => rfl
  | _, _, _, .eq _ _, .eq _ _ => rfl
  | _, _, _, .ite _ hx _, .ite _ hy _ => hasSort_unique hx hy
  | _, _, _, .after _ hx, .after _ hy => hasSort_unique hx hy

theorem expect_spec {e : Expr α} {t : SortTerm α} {new new' : List (Constraint α)} {sort : α}
    (spec : Spec e t new)
    (hu : ∀ assignment, Holds new' assignment ↔
      ∃ x, t.eval assignment = some x ∧ (SortTerm.known sort).eval assignment = some x)
    (assignment : List α) (hscoped : e.Scoped assignment.length) (hnew : Holds new assignment)
    (hnew' : Holds new' assignment) : HasSort assignment e sort := by
  obtain ⟨x, hx, hex⟩ := (spec assignment).2 hscoped hnew
  obtain ⟨y, hy, hk⟩ := (hu assignment).mp hnew'
  simp only [SortTerm.eval, Option.some.injEq] at hk
  rw [hx, Option.some.injEq] at hy
  subst hy hk
  exact hex

variable [DecidableEq α]

theorem generate_ok : ∀ {e : Expr α} {s s' : List (Constraint α)} {t : SortTerm α},
    (generate e).run s = .ok (t, s') → ∃ new, s' = new ++ s ∧ Spec e t new
  | .param index, s, s', t, h => by
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    refine ⟨[], rfl, fun assignment => ⟨fun x hx => ?_, fun hscoped _ => ?_⟩⟩
    · cases hx with
      | param hx => exact ⟨holds_nil, hx⟩
    · exact ⟨_, List.getElem?_eq_getElem hscoped, .param (List.getElem?_eq_getElem hscoped)⟩
  | .known sort, s, s', t, h => by
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    refine ⟨[], rfl, fun assignment => ⟨fun x hx => ?_, fun _ _ => ⟨_, rfl, .known⟩⟩⟩
    cases hx
    exact ⟨holds_nil, rfl⟩
  | .stop reason, s, s', t, h => by cases h
  | .unary operand result arg, s, s', t, h => by
    obtain ⟨ta, s₁, ha, h⟩ := run_bind_ok.mp h
    obtain ⟨u, s₂, hu, h⟩ := run_bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨na, rfl, sa⟩ := generate_ok ha
    obtain ⟨nu, rfl, su⟩ := unify_ok hu
    refine ⟨nu ++ na, by simp, fun assignment => ⟨fun x hx => ?_, fun hscoped hnew => ?_⟩⟩
    · cases hx with
      | unary harg =>
        obtain ⟨hna, hta⟩ := (sa assignment).1 _ harg
        exact ⟨holds_append.mpr ⟨(su assignment).mpr ⟨_, hta, rfl⟩, hna⟩, rfl⟩
    · obtain ⟨hnu, hna⟩ := holds_append.mp hnew
      exact ⟨_, rfl, .unary (expect_spec sa su assignment hscoped hna hnu)⟩
  | .binary operand result left right, s, s', t, h => by
    obtain ⟨tl, s₁, hl, h⟩ := run_bind_ok.mp h
    obtain ⟨tr, s₂, hr, h⟩ := run_bind_ok.mp h
    obtain ⟨u, s₃, hul, h⟩ := run_bind_ok.mp h
    obtain ⟨u, s₄, hur, h⟩ := run_bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨nl, rfl, sl⟩ := generate_ok hl
    obtain ⟨nr, rfl, sr⟩ := generate_ok hr
    obtain ⟨nul, rfl, sul⟩ := unify_ok hul
    obtain ⟨nur, rfl, sur⟩ := unify_ok hur
    refine ⟨nur ++ nul ++ nr ++ nl, by simp, fun assignment => ⟨fun x hx => ?_, fun hscoped hnew => ?_⟩⟩
    · cases hx with
      | binary hl hr =>
        obtain ⟨hnl, htl⟩ := (sl assignment).1 _ hl
        obtain ⟨hnr, htr⟩ := (sr assignment).1 _ hr
        refine ⟨?_, rfl⟩
        simp only [holds_append]
        exact ⟨⟨⟨(sur assignment).mpr ⟨_, htr, rfl⟩, (sul assignment).mpr ⟨_, htl, rfl⟩⟩, hnr⟩, hnl⟩
    · simp only [holds_append] at hnew
      obtain ⟨⟨⟨hnur, hnul⟩, hnr⟩, hnl⟩ := hnew
      exact ⟨_, rfl, .binary (expect_spec sl sul assignment hscoped.1 hnl hnul)
        (expect_spec sr sur assignment hscoped.2 hnr hnur)⟩
  | .eq result left right, s, s', t, h => by
    obtain ⟨tl, s₁, hl, h⟩ := run_bind_ok.mp h
    obtain ⟨tr, s₂, hr, h⟩ := run_bind_ok.mp h
    obtain ⟨u, s₃, hu, h⟩ := run_bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨nl, rfl, sl⟩ := generate_ok hl
    obtain ⟨nr, rfl, sr⟩ := generate_ok hr
    obtain ⟨nu, rfl, su⟩ := unify_ok hu
    refine ⟨nu ++ nr ++ nl, by simp, fun assignment => ⟨fun x hx => ?_, fun hscoped hnew => ?_⟩⟩
    · cases hx with
      | eq hl hr =>
        obtain ⟨hnl, htl⟩ := (sl assignment).1 _ hl
        obtain ⟨hnr, htr⟩ := (sr assignment).1 _ hr
        refine ⟨?_, rfl⟩
        simp only [holds_append]
        exact ⟨⟨(su assignment).mpr ⟨_, htl, htr⟩, hnr⟩, hnl⟩
    · simp only [holds_append] at hnew
      obtain ⟨⟨hnu, hnr⟩, hnl⟩ := hnew
      obtain ⟨x, hx, hl⟩ := (sl assignment).2 hscoped.1 hnl
      obtain ⟨y, hy, hr⟩ := (sr assignment).2 hscoped.2 hnr
      obtain ⟨z, hxz, hyz⟩ := (su assignment).mp hnu
      rw [hx, Option.some.injEq] at hxz
      rw [hy, Option.some.injEq] at hyz
      subst hxz hyz
      exact ⟨_, rfl, .eq hl hr⟩
  | .ite test condition yes no, s, s', t, h => by
    obtain ⟨tc, s₁, hc, h⟩ := run_bind_ok.mp h
    obtain ⟨u, s₂, huc, h⟩ := run_bind_ok.mp h
    obtain ⟨ty, s₃, hy, h⟩ := run_bind_ok.mp h
    obtain ⟨tn, s₄, hn, h⟩ := run_bind_ok.mp h
    obtain ⟨u, s₅, hu, h⟩ := run_bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨nc, rfl, sc⟩ := generate_ok hc
    obtain ⟨nuc, rfl, suc⟩ := unify_ok huc
    obtain ⟨ny, rfl, sy⟩ := generate_ok hy
    obtain ⟨nn, rfl, sn⟩ := generate_ok hn
    obtain ⟨nu, rfl, su⟩ := unify_ok hu
    refine ⟨nu ++ nn ++ ny ++ nuc ++ nc, by simp,
      fun assignment => ⟨fun x hx => ?_, fun hscoped hnew => ?_⟩⟩
    · cases hx with
      | ite hc hy hn =>
        obtain ⟨hnc, htc⟩ := (sc assignment).1 _ hc
        obtain ⟨hny, hty⟩ := (sy assignment).1 _ hy
        obtain ⟨hnn, htn⟩ := (sn assignment).1 _ hn
        refine ⟨?_, hty⟩
        simp only [holds_append]
        exact ⟨⟨⟨⟨(su assignment).mpr ⟨_, hty, htn⟩, hnn⟩, hny⟩, (suc assignment).mpr ⟨_, htc, rfl⟩⟩, hnc⟩
    · simp only [holds_append] at hnew
      obtain ⟨⟨⟨⟨hnu, hnn⟩, hny⟩, hnuc⟩, hnc⟩ := hnew
      obtain ⟨x, hx, hyes⟩ := (sy assignment).2 hscoped.2.1 hny
      obtain ⟨y, hy, hno⟩ := (sn assignment).2 hscoped.2.2 hnn
      obtain ⟨z, hxz, hyz⟩ := (su assignment).mp hnu
      rw [hx, Option.some.injEq] at hxz
      rw [hy, Option.some.injEq] at hyz
      subst hxz hyz
      exact ⟨_, hx, .ite (expect_spec sc suc assignment hscoped.1 hnc hnuc) hyes hno⟩
  | .after first rest, s, s', t, h => by
    obtain ⟨tf, s₁, hf, h⟩ := run_bind_ok.mp h
    obtain ⟨nf, rfl, sf⟩ := generate_ok hf
    obtain ⟨nr, rfl, sr⟩ := generate_ok h
    refine ⟨nr ++ nf, by simp, fun assignment => ⟨fun x hx => ?_, fun hscoped hnew => ?_⟩⟩
    · cases hx with
      | after hf hr =>
        obtain ⟨hnf, -⟩ := (sf assignment).1 _ hf
        obtain ⟨hnr, htr⟩ := (sr assignment).1 _ hr
        exact ⟨holds_append.mpr ⟨hnr, hnf⟩, htr⟩
    · obtain ⟨hnr, hnf⟩ := holds_append.mp hnew
      obtain ⟨_, -, hf⟩ := (sf assignment).2 hscoped.1 hnf
      obtain ⟨x, hx, hr⟩ := (sr assignment).2 hscoped.2 hnr
      exact ⟨x, hx, .after hf hr⟩

theorem generate_error : ∀ {e : Expr α} {s : List (Constraint α)} {r : Stop},
    (generate e).run s = .error r → ∀ assignment x, ¬ HasSort assignment e x
  | .param _, _, _, h => absurd h run_pure_error
  | .known _, _, _, h => absurd h run_pure_error
  | .stop _, _, _, _ => fun _ _ hx => nomatch hx
  | .unary operand result arg, s, r, h => by
    intro assignment x hx
    cases hx with
    | unary harg =>
    rcases run_bind_error.mp h with ha | ⟨ta, s₁, ha, h⟩
    · exact generate_error ha assignment _ harg
    obtain ⟨_, rfl, sa⟩ := generate_ok ha
    rcases run_bind_error.mp h with hu | ⟨_, _, _, h⟩
    · exact unify_error hu assignment ⟨_, ((sa assignment).1 _ harg).2, rfl⟩
    · exact run_pure_error h
  | .binary operand result left right, s, r, h => by
    intro assignment x hx
    cases hx with
    | binary hl hr =>
    rcases run_bind_error.mp h with hl' | ⟨tl, s₁, hl', h⟩
    · exact generate_error hl' assignment _ hl
    obtain ⟨_, rfl, sl⟩ := generate_ok hl'
    rcases run_bind_error.mp h with hr' | ⟨tr, s₂, hr', h⟩
    · exact generate_error hr' assignment _ hr
    obtain ⟨_, rfl, sr⟩ := generate_ok hr'
    rcases run_bind_error.mp h with hu | ⟨_, _, _, h⟩
    · exact unify_error hu assignment ⟨_, ((sl assignment).1 _ hl).2, rfl⟩
    rcases run_bind_error.mp h with hu | ⟨_, _, _, h⟩
    · exact unify_error hu assignment ⟨_, ((sr assignment).1 _ hr).2, rfl⟩
    · exact run_pure_error h
  | .eq result left right, s, r, h => by
    intro assignment x hx
    cases hx with
    | eq hl hr =>
    rcases run_bind_error.mp h with hl' | ⟨tl, s₁, hl', h⟩
    · exact generate_error hl' assignment _ hl
    obtain ⟨_, rfl, sl⟩ := generate_ok hl'
    rcases run_bind_error.mp h with hr' | ⟨tr, s₂, hr', h⟩
    · exact generate_error hr' assignment _ hr
    obtain ⟨_, rfl, sr⟩ := generate_ok hr'
    rcases run_bind_error.mp h with hu | ⟨_, _, _, h⟩
    · exact unify_error hu assignment ⟨_, ((sl assignment).1 _ hl).2, ((sr assignment).1 _ hr).2⟩
    · exact run_pure_error h
  | .ite test condition yes no, s, r, h => by
    intro assignment x hx
    cases hx with
    | ite hc hy hn =>
    rcases run_bind_error.mp h with hc' | ⟨tc, s₁, hc', h⟩
    · exact generate_error hc' assignment _ hc
    obtain ⟨_, rfl, sc⟩ := generate_ok hc'
    rcases run_bind_error.mp h with hu | ⟨_, _, _, h⟩
    · exact unify_error hu assignment ⟨_, ((sc assignment).1 _ hc).2, rfl⟩
    rcases run_bind_error.mp h with hy' | ⟨ty, s₂, hy', h⟩
    · exact generate_error hy' assignment _ hy
    obtain ⟨_, rfl, sy⟩ := generate_ok hy'
    rcases run_bind_error.mp h with hn' | ⟨tn, s₃, hn', h⟩
    · exact generate_error hn' assignment _ hn
    obtain ⟨_, rfl, sn⟩ := generate_ok hn'
    rcases run_bind_error.mp h with hu | ⟨_, _, _, h⟩
    · exact unify_error hu assignment ⟨_, ((sy assignment).1 _ hy).2, ((sn assignment).1 _ hn).2⟩
    · exact run_pure_error h
  | .after first rest, s, r, h => by
    intro assignment x hx
    cases hx with
    | after hf hr =>
    rcases run_bind_error.mp h with hf' | ⟨_, _, _, h⟩
    · exact generate_error hf' assignment _ hf
    · exact generate_error h assignment _ hr

/-! ## From an empty constraint list -/

variable {e : Expr α} {t : SortTerm α} {cs : List (Constraint α)} {assignment : List α}

theorem constraints_preserve (h : constraints e = .ok (t, cs)) {x : α}
    (hx : HasSort assignment e x) : (∀ c ∈ cs, c.Holds assignment) ∧ t.eval assignment = some x := by
  obtain ⟨new, rfl, spec⟩ := generate_ok h
  simpa [Holds] using (spec assignment).1 x hx

theorem constraints_reflect (h : constraints e = .ok (t, cs)) (hscoped : e.Scoped assignment.length)
    (hcs : ∀ c ∈ cs, c.Holds assignment) : ∃ x, t.eval assignment = some x ∧ HasSort assignment e x := by
  obtain ⟨new, rfl, spec⟩ := generate_ok h
  exact (spec assignment).2 hscoped (by simpa [Holds] using hcs)

theorem constraints_error {r : Stop} (h : constraints e = .error r) {x : α} :
    ¬ HasSort assignment e x :=
  generate_error h assignment x

theorem mem_admissible_constraints {all : List α} {n : Nat} (h : constraints e = .ok (t, cs))
    (hscoped : e.Scoped n) :
    assignment ∈ admissible all n cs ↔
      assignment ∈ assignments all n ∧ ∃ x, HasSort assignment e x := by
  simp only [admissible, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hmem, hcs⟩
    have hlen := (mem_assignments.mp hmem).1
    obtain ⟨x, -, hx⟩ := constraints_reflect h (hlen ▸ hscoped) hcs
    exact ⟨hmem, x, hx⟩
  · rintro ⟨hmem, x, hx⟩
    exact ⟨hmem, (constraints_preserve h hx).1⟩

theorem solveExpr_sound {all : List α} {n : Nat} (h : solveExpr all n e = some assignment)
    (hscoped : e.Scoped n) :
    assignment ∈ assignments all n ∧ ∃ x, HasSort assignment e x := by
  unfold solveExpr at h
  split at h
  · rename_i hc
    exact (mem_admissible_constraints hc hscoped).mp (solve_sound h)
  · cases h

theorem solveExpr_complete {all : List α} {n : Nat} {x : α}
    (hmem : assignment ∈ assignments all n) (hx : HasSort assignment e x) :
    (solveExpr all n e).isSome := by
  unfold solveExpr
  split
  · rename_i hc
    exact solve_complete
      (List.mem_filter.mpr ⟨hmem, decide_eq_true (constraints_preserve hc hx).1⟩)
  · rename_i r hc
    exact absurd hx (constraints_error hc)

end Silmaril.Proofs.Logic.Temporal.TLA.SortInference
