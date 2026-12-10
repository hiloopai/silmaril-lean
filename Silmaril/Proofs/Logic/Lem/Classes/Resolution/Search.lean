module

public import Silmaril.Proofs.Logic.Lem.Classes.Resolution.Match

/-! # Earlier candidates are skipped only when no finite derivation can use them -/

public section
namespace Silmaril.Logic.Lem.Classes.Proofs
open Core

variable {F : Fragment} {n k : Nat} {rs : List (Entry F)} {g : Goal n}

theorem selected_derivable {p : Evidence F g} (h : Selected rs p) : Derivable rs g := by
  induction h with
  | need q => exact .need q
  | use r σ eq xs hn first _ ih =>
    obtain ⟨left, right, hr, _⟩ := first
    exact .use r σ (by simp [hr]) eq hn ih

section
variable {G : Fragment} (f : Hom F G)

theorem derivable_map : Derivable (rs.map (Entry.map f)) g ↔ Derivable rs g := by
  constructor
  · intro h
    induction h with
    | need q => exact .need q
    | use r σ hr eq hp _ ih =>
      obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hr
      exact .use r σ hm eq hp ih
  · intro h
    induction h with
    | need q => exact .need q
    | use r σ hr eq hp _ ih =>
      exact .use (r.map f) σ (List.mem_map_of_mem hr) eq hp ih

theorem selected_map {p : Evidence F g} (h : Selected rs p) :
    Selected (rs.map (Entry.map f)) (p.map f) := by
  induction h with
  | need q => exact .need q
  | use r σ eq xs hp hfirst _ ih =>
    obtain ⟨l, b, he, hl⟩ := hfirst
    refine .use (r.map f) σ eq _ hp ⟨l.map (Entry.map f), b.map (Entry.map f), by simp [he], ?_⟩ ih
    intro t ht hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨τ, eq, kids⟩ := hv
    exact hl s hs ⟨τ, eq, fun i => (derivable_map f).mp (kids i)⟩

end

private def Spec {α : Type} (hit : α → Prop) (miss : Prop) : Search α → Prop
  | .found x => hit x
  | .missing => miss
  | .exhausted => True

private theorem all_spec {β : Fin k → Type} (f : ∀ i, Search (β i))
    (hit : ∀ i, β i → Prop) (miss : Fin k → Prop)
    (h : ∀ i, Spec (hit i) (miss i) (f i)) :
    Spec (fun xs => ∀ i, hit i (xs i)) (∃ i, miss i) (Search.all f) := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    have hh := h 0
    rw [Search.all]
    cases e : f 0 <;> rw [e] at hh
    case missing => exact ⟨0, hh⟩
    case exhausted => trivial
    case found x =>
      have hs := ih (fun i => f i.succ) (fun i => hit i.succ) (fun i => miss i.succ)
        (fun i => h i.succ)
      dsimp only
      cases es : Search.all (fun i => f i.succ) <;> rw [es] at hs
      case missing => obtain ⟨i, hi⟩ := hs; exact ⟨i.succ, hi⟩
      case exhausted => trivial
      case found xs => exact Fin.cases hh hs

private def Correct (rs : List (Entry F)) (g : Goal n) :=
  Spec (Selected rs (g := g)) (¬Derivable rs g)

private theorem no_rule (h : isParam g.arg = false) (hn : ∀ r ∈ rs, ¬Viable rs g r) :
    ¬Derivable rs g := by
  intro ht
  cases ht with
  | need => cases h
  | use r σ hr he _ hs => exact hn r hr ⟨σ, he, hs⟩

private theorem first_spec (sub : (g : Goal n) → Search (Evidence F g))
    (hsub : ∀ g, Correct rs g (sub g)) (hn : isParam g.arg = false) (rest left : List (Entry F))
    (order : rs = left ++ rest) (skipped : ∀ r ∈ left, ¬Viable rs g r) :
    Correct rs g (Search.first sub g rest) := by
  induction rest generalizing left with
  | nil =>
    apply no_rule hn
    intro r hr
    exact skipped r (by simpa [order] using hr)
  | cons r rest ih =>
    have skip (h : ¬Viable rs g r) : Correct rs g (Search.first sub g rest) := by
      apply ih (left ++ [r]) (by simp [order])
      simpa only [List.forall_mem_append, List.forall_mem_singleton] using And.intro skipped h
    rw [Search.first]
    cases em : r.match? g with
    | none =>
      apply skip
      rintro ⟨σ, eq, _⟩
      rw [match_complete r eq] at em
      cases em
    | some inst =>
      obtain ⟨σ, eq⟩ := inst
      have ha := all_spec (fun i => sub (r.premise σ i))
        (fun _ => Selected rs) (fun i => ¬Derivable rs (r.premise σ i)) (fun i => hsub _)
      dsimp only
      cases ec : Search.all (fun i => sub (r.premise σ i)) <;> rw [ec] at ha
      case exhausted => trivial
      case found xs => exact .use r σ eq xs hn ⟨left, rest, order, skipped⟩ ha
      case missing =>
        apply skip
        rintro ⟨τ, he, kids⟩
        have same := unique_args r.valid.2.2.2 (congrArg Goal.arg (he.trans eq.symm))
        subst τ
        obtain ⟨i, hi⟩ := ha
        exact hi (kids i)

private theorem resolve_spec (depth : Nat) (g : Goal n) : Correct rs g (resolve rs depth g) := by
  induction depth generalizing g with
  | zero =>
    obtain ⟨c, a⟩ := g
    cases a <;> first | exact Selected.need _ | trivial
  | succ k ih =>
    obtain ⟨c, a⟩ := g
    cases a <;> first
      | exact Selected.need _
      | exact first_spec (resolve rs k) ih rfl rs [] rfl (by simp)

theorem selected {p : Evidence F g} (h : resolve rs k g = .found p) : Selected rs p := by
  simpa only [h, Correct, Spec] using resolve_spec (rs := rs) k g

theorem missing (h : resolve rs k g = .missing) : ¬Derivable rs g := by
  simpa only [h, Correct, Spec] using resolve_spec (rs := rs) k g

private theorem first_unique {α : Type} {viable : α → Prop} {a b : α}
    (ha : viable a) (hb : viable b) {l r l' r' : List α}
    (h : l ++ a :: r = l' ++ b :: r') (hl : ∀ x ∈ l, ¬viable x) (hl' : ∀ x ∈ l', ¬viable x) :
    a = b := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact (List.cons.inj h).1
    | cons y ys => exact False.elim (hl' _ (by simp [(List.cons.inj h).1]) ha)
  | cons x xs ih =>
    cases l' with
    | nil => exact False.elim (hl _ (by simp [(List.cons.inj h).1]) hb)
    | cons y ys =>
      exact ih (List.cons.inj h).2 (fun z hz => hl z (by simp [hz]))
        (fun z hz => hl' z (by simp [hz]))

private theorem selected_heq {p : Evidence F g} (h : Selected rs p) {g' : Goal n}
    {q : Evidence F g'} (hq : Selected rs q) (he : g = g') : HEq p q := by
  induction h generalizing g' with
  | need a =>
    cases hq with
    | need b =>
      have same : a = b := by cases a; cases b; simpa [Requirement.goal, Requirement.at] using he
      subst b
      rfl
    | use _ _ _ _ hn => rw [← he] at hn; cases hn
  | @use g r σ eq xs hn hf hx ih =>
    cases hq with
    | need _ => rw [he] at hn; cases hn
    | use s τ eq' ys _ hf' hy =>
      subst g'
      obtain ⟨l, u, e, hl⟩ := hf
      obtain ⟨l', u', e', hl'⟩ := hf'
      have vr : Viable rs g r := ⟨σ, eq, fun i => selected_derivable (hx i)⟩
      have vs : Viable rs g s := ⟨τ, eq', fun i => selected_derivable (hy i)⟩
      have same := first_unique vr vs (e.symm.trans e') hl hl'
      subst s
      have args := unique_args r.valid.2.2.2 (congrArg Goal.arg (eq'.trans eq.symm))
      subst τ
      have kids : xs = ys := funext fun i => eq_of_heq (ih i (hy i) rfl)
      rw [kids]

theorem selected_unique {p q : Evidence F g} (hp : Selected rs p) (hq : Selected rs q) : p = q :=
  eq_of_heq (selected_heq hp hq rfl)

end Silmaril.Logic.Lem.Classes.Proofs
