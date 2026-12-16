module

public import Silmaril.SSA.SSAOrdinary.Defs

/-! A path witness for the finite liveness query, in both directions. -/

public section

namespace SSA.Ord.Flow.DomProofs

variable {B X Y : Type} {F : Flow B X Y} {n t : Option B} {q : Option (Option B)}

private theorem extend (h : (F.pathQuery t).Live q n) {l : List (Option B)}
    (hl : F.Path none n l) (ha : ∀ p ∈ l, q ≠ some p) :
    ∃ l', F.Path none t l' ∧ ∀ p ∈ l', q ≠ some p := by
  induction h generalizing l with
  | here he _ => exact he ▸ ⟨l, hl, ha⟩
  | back he h _ ih =>
    apply ih (hl.snoc he)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · cases h <;> assumption
    · exact ha p hp

private theorem propagate {l : List (Option B)} (hl : F.Path none n l)
    (ha : ∀ p ∈ l, q ≠ some p) (h : (F.pathQuery t).Live q n) :
    (F.pathQuery t).Live q none := by
  induction hl with
  | nil => exact h
  | snoc hp he ih =>
    obtain ⟨_, e⟩ := hp.eq_cons
    exact ih (fun p g => ha p (.tail _ g)) (.back he h (ha _ (.tail _ (e ▸ .head _))))

variable [Fintype B] [DecidableEq B] [∀ n y, Decidable (y ∈ F.jump n)]

theorem canReach_spec (t : Option B) (q : Option (Option B)) :
    F.canReach t q = true ↔ ∃ l, F.Path none t l ∧ ∀ p ∈ l, q ≠ some p := by
  simp only [canReach, decide_eq_true_eq, mem_liveBlocks]
  constructor
  · intro h
    apply extend h (.nil none)
    intro p hp
    rw [List.mem_singleton.mp hp]
    cases h <;> assumption
  · rintro ⟨l, hl, ha⟩
    obtain ⟨_, e⟩ := hl.eq_cons
    exact propagate hl ha (.here rfl (ha _ (e ▸ .head _)))

theorem canReach_iff (t : Option B) : F.canReach t none = true ↔ F.Reach t := by
  simp [canReach_spec, Reach]

theorem dominates_iff (p t : Option B) : F.dominates p t = true ↔ F.Dom p t := by
  rw [dominates, Bool.not_eq_true', ← Bool.not_eq_true, canReach_spec]
  constructor
  · intro h l hl
    by_contra hn
    exact h ⟨l, hl, fun _ hm e => hn (Option.some.inj e ▸ hm)⟩
  · rintro h ⟨l, hl, ha⟩
    exact ha p (h l hl) rfl

theorem findIdom_iff (bs : List B) (all : ∀ b, b ∈ bs) (b : B) (p : Option B) :
    F.findIdom bs b = some p ↔ F.Reach (some b) ∧ F.IsIdom p b := by
  unfold findIdom
  by_cases hr : F.Reach (some b)
  · simp only [canReach_iff, hr, ↓reduceIte, true_and]
    constructor
    · intro h
      have g := List.find?_some h
      simpa only [decide_eq_true_eq, dominates_iff, IsIdom, SDom, and_assoc, and_imp] using g
    · intro hp
      have hm : p ∈ none :: bs.map some := by
        cases p with
        | none => exact List.mem_cons_self
        | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, all i, rfl⟩)
      generalize h : List.find? _ _ = ans
      cases ans with
      | none =>
        have g := List.find?_eq_none.mp h _ hm
        simp only [decide_eq_true_eq, dominates_iff] at g
        exact (g ⟨hp.1.1, hp.1.2, fun q a b => hp.2 q ⟨a, b⟩⟩).elim
      | some k =>
        have g := List.find?_some h
        simp only [decide_eq_true_eq, dominates_iff] at g
        have hk : F.IsIdom k b := ⟨⟨g.1, g.2.1⟩, fun q h => g.2.2 q h.1 h.2⟩
        exact congrArg some (IsIdom.unique hr hk hp)
  · simp only [canReach_iff, hr, ↓reduceIte, false_and, reduceCtorEq]

end SSA.Ord.Flow.DomProofs

namespace SSA.Ord.Iface.DomProofs

open scoped NestingCheck

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L}

private theorem covers (N : Ctx S) (b : Lab N) : b ∈ NestingCheck.labels N := by
  induction N with
  | nil => exact nomatch b.2
  | cons A N ih =>
    rcases b with ⟨B, x⟩
    cases x with
    | z => exact List.mem_cons_self
    | s y => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨B, y⟩, ih _, rfl⟩)

theorem findIdom_iff (b : Lab P.N) (p : P.Node) :
    P.findIdom b = some p ↔ P.flow.Reach (some b) ∧ P.flow.IsIdom p b :=
  Flow.DomProofs.findIdom_iff _ (covers P.N) b p

theorem checkDominance_iff :
    P.checkDominance = true ↔ (∀ b, P.flow.Reach (some b)) ∧ ∃ D, P.Derives (fun _ => True) D := by
  simp only [checkDominance, decide_eq_true_eq, Flow.DomProofs.canReach_iff,
    Flow.DomProofs.dominates_iff]
  apply and_congr_right
  intro hr
  exact (Flow.live_iff_use_sdom P.flow_consistent).symm.trans (derives_all_iff_live hr).symm

end SSA.Ord.Iface.DomProofs
