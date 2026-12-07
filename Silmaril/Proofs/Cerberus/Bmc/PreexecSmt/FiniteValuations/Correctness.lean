module

public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Proofs

open Preexec Silmaril.Logic.Smt

private abbrev Eval (Γ : List (String × Ty)) (ρ : Model) (t : Term) (b : Bool) : Prop :=
  t.eval Γ ρ = some (.bool b)

private theorem eval_and {Γ : List (String × Ty)} {ρ : Model} {t u : Term} {a b : Bool}
    (ht : Eval Γ ρ t a) (hu : Eval Γ ρ u b) : Eval Γ ρ (FiniteGuarded.and t u) (a && b) := by
  simp [Eval, FiniteGuarded.and, Term.eval, Args.eval, Op.apply, bools, ht, hu]

private theorem eval_or {Γ : List (String × Ty)} {ρ : Model} {t u : Term} {a b : Bool}
    (ht : Eval Γ ρ t a) (hu : Eval Γ ρ u b) : Eval Γ ρ (FiniteGuarded.or t u) (a || b) := by
  simp [Eval, FiniteGuarded.or, Term.eval, Args.eval, Op.apply, bools, ht, hu]

private theorem eval_all {Γ : List (String × Ty)} {ρ : Model} (ts : List Term)
    (h : ∀ t ∈ ts, ∃ b, Eval Γ ρ t b) :
    ∃ b, Eval Γ ρ (CatSmt.allTerms ts) b ∧ (b = true ↔ ∀ t ∈ ts, Eval Γ ρ t true) := by
  induction ts with
  | nil => exact ⟨true, rfl, by simp⟩
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, hb, hiff⟩ := ih h.2
    refine ⟨a && b, eval_and ha hb, ?_⟩
    simp only [List.forall_mem_cons, Bool.and_eq_true, Eval, ha, Option.some.injEq, Val.bool.injEq, hiff]

private theorem eval_any {Γ : List (String × Ty)} {ρ : Model} {α : Type} (vs : List α)
    (f : α → Term) (h : ∀ v ∈ vs, ∃ b, Eval Γ ρ (f v) b) :
    ∃ b, Eval Γ ρ (CatSmt.anyTerms (vs.map f)) b ∧ (b = true ↔ ∃ v ∈ vs, Eval Γ ρ (f v) true) := by
  induction vs with
  | nil => exact ⟨false, rfl, by simp⟩
  | cons v vs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, hb, hiff⟩ := ih h.2
    refine ⟨a || b, eval_or ha hb, ?_⟩
    rw [Bool.or_eq_true, hiff]
    have head : Eval Γ ρ (f v) true ↔ a = true := by
      unfold Eval at ha ⊢
      rw [ha, Option.some.injEq, Val.bool.injEq]
    rw [← head]
    constructor
    · rintro (hv | ⟨u, hu, htrue⟩)
      · exact ⟨v, List.mem_cons_self, hv⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, htrue⟩
    · rintro ⟨u, hu, htrue⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inl htrue
      · exact .inr ⟨u, hu, htrue⟩

private theorem disj_iff {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ)
    {ρ : Model} {w : WitnessSmt.Choices (ids p).length} (h : WitnessSmt.Represents ρ w) :
    let Γ := WitnessSmt.declarations (ids p).length
    Eval Γ ρ (CatSmt.anyTerms (domain.map fun v => CatSmt.allTerms (WitnessSmt.bodyTerms (m.fixed v)))) true ↔
      ∃ v ∈ domain, ∀ t ∈ WitnessSmt.bodyTerms (m.fixed v), Eval Γ ρ t true := by
  intro Γ
  let f := fun v => CatSmt.allTerms (WitnessSmt.bodyTerms (m.fixed v))
  have branch (v : σ) := eval_all (Γ := Γ) (ρ := ρ) (WitnessSmt.bodyTerms (m.fixed v))
    (WitnessSmt.body_eval_bool h (m.fixed v))
  obtain ⟨b, he, hiff⟩ := eval_any domain f (fun v _ => by
    obtain ⟨c, hc, _⟩ := branch v
    exact ⟨c, hc⟩)
  change Eval Γ ρ (CatSmt.anyTerms (domain.map f)) true ↔ _
  unfold Eval at he ⊢
  rw [he, Option.some.injEq, Val.bool.injEq, hiff]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  obtain ⟨c, hc, hci⟩ := branch v
  change Eval Γ ρ (f v) c at hc
  unfold Eval at hc ⊢
  rw [hc, Option.some.injEq, Val.bool.injEq]
  exact hci

theorem holds_iff {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ) (ρ : Model) :
    (script m domain).Holds ρ ↔ ∃ v ∈ domain, (m.script v).Holds ρ := by
  have splitAssertions (v : σ) : WitnessSmt.assertions (m.fixed v) =
      WitnessSmt.ranges (ids p).length ++ WitnessSmt.bodyTerms (m.fixed v) :=
    List.append_assoc _ _ _
  simp only [script, Metadata.script, WitnessSmt.script, splitAssertions,
    WitnessSmt.script_holds_terms, List.forall_mem_append, List.forall_mem_singleton]
  constructor
  · rintro ⟨hs, hr, hd⟩
    have hw := WitnessSmt.decode_represents hs ((WitnessSmt.eval_ranges_iff hs).mp hr)
    obtain ⟨v, hv, hb⟩ := (disj_iff m domain hw).mp hd
    exact ⟨v, hv, hs, hr, hb⟩
  · rintro ⟨v, hv, hs, hr, hb⟩
    have hw := WitnessSmt.decode_represents hs ((WitnessSmt.eval_ranges_iff hs).mp hr)
    exact ⟨hs, hr, (disj_iff m domain hw).mpr ⟨v, hv, hb⟩⟩

theorem sat_iff {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ) :
    (script m domain).Sat ↔ ∃ v ∈ domain, ∃ w : WitnessSmt.Choices (ids p).length,
      WitnessSmt.Passes (m.fixed v) w := by
  constructor
  · rintro ⟨ρ, hm⟩
    obtain ⟨v, hv, hm⟩ := (holds_iff m domain ρ).mp hm
    exact ⟨v, hv, (WitnessSmt.script_sat_iff (m.fixed v)).mp ⟨ρ, hm⟩⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨ρ, hm⟩ := (WitnessSmt.script_sat_iff (m.fixed v)).mpr hw
    exact ⟨ρ, (holds_iff m domain ρ).mpr ⟨v, hv, hm⟩⟩

theorem sat_iff_checked {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ)
    (hp : m.checkPartition = true) (display : Bool) : (script m domain).Sat ↔ ∃ v ∈ domain,
      ∃ w r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧ r.consistent = true := by
  constructor
  · rintro ⟨ρ, hm⟩
    obtain ⟨v, hv, hm⟩ := (holds_iff m domain ρ).mp hm
    exact ⟨v, hv, (PreexecSmt.script_sat_iff m v hp display).mp ⟨ρ, hm⟩⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨ρ, hm⟩ := (PreexecSmt.script_sat_iff m v hp display).mpr hw
    exact ⟨ρ, (holds_iff m domain ρ).mpr ⟨v, hv, hm⟩⟩

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Proofs
