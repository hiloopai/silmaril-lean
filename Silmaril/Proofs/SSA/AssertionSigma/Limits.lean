module

public import Silmaril.SSA.AssertionSigma.Limits.Defs

/-! # The Boolean cases and the limits to effective completeness -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

variable {H G : Type*}

/-- The second dominance axiom is automatic over two truth values. -/
theorem bool_local_inf (S : Set Bool) (p q : Bool) (hp : p ∈ S) (hq : p = true → q ∈ S) :
    (p && q) ∈ S := by
  cases p
  · exact hp
  · exact hq rfl

theorem bool_dominance (S : Set Bool) : true ∈ S ↔ S = {true} ∨ S = Set.univ := by
  constructor
  · intro h
    by_cases b : false ∈ S
    · exact Or.inr (Set.eq_univ_of_forall (by rintro (_|_) <;> assumption))
    · left
      ext x
      cases x <;> simp [b, h]
  · rintro (rfl|rfl) <;> simp

/-- For any group action, including finite permutations of heaps,
equivariant Boolean fibres containing truth are precisely the indicated ones. -/
theorem equivariant_fibres [Group G] [MulAction G H] (S : H → Set Bool) :
    (∀ h, true ∈ S h) ∧ (∀ (g : G) h, S (g • h) = S h) ↔
      ∃! U : Set H, (∀ (g : G) h, g • h ∈ U ↔ h ∈ U) ∧ S = fibre U := by
  constructor
  · rintro ⟨t, e⟩
    refine ⟨{h | false ∈ S h}, ⟨fun g h => by simp [e], ?_⟩, ?_⟩
    · ext h b
      cases b <;> simp [fibre, t]
    · intro U u
      ext h
      simp [u.2, fibre]
  · rintro ⟨U, ⟨u, rfl⟩, _⟩
    exact ⟨fun _ => .inl rfl, fun g h => Set.ext fun b => by simp [fibre, u g h]⟩

open Nat.Partrec.Code

/-- The transition is primitive recursive jointly in the code and state. -/
theorem searchStep_primrec : Primrec (fun p : Nat.Partrec.Code × ℕ => searchStep p.1 p.2) :=
  Primrec.cond (Primrec.option_isSome.comp
    (primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0))))
    (Primrec.const _) (Primrec.sumInr.comp (Primrec.succ.comp Primrec.snd))

private theorem search_sound {c : Nat.Partrec.Code} {n : ℕ} {y : Unit} (a : y ∈ search c n) :
    (c.eval 0).Dom := by
  induction a with
  | @done n _ h =>
    cases e : evaln n c 0 with
    | none => simp [searchStep, e] at h
    | some z => exact Part.dom_iff_mem.mpr ⟨z, evaln_complete.mpr ⟨n, e⟩⟩
  | step _ _ ih => exact ih

private theorem search_complete (c : Nat.Partrec.Code) (n : ℕ) :
    ∀ m, (evaln (m + n) c 0).isSome → () ∈ search c m := by
  induction n with
  | zero =>
    intro m h
    exact SSA.TypeModel.Reach.done (by simp [searchStep, show (evaln m c 0).isSome from h])
  | succ n ih =>
    intro m h
    cases e : evaln m c 0 with
    | some z => exact SSA.TypeModel.Reach.done (by simp [searchStep, e])
    | none =>
      have k := ih (m + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)
      exact SSA.TypeModel.Reach.step (by simp [searchStep, e]) k

/-- The initial state has a finite exit exactly when the coded computation halts. -/
theorem search_iff (c : Nat.Partrec.Code) : () ∈ search c 0 ↔ (c.eval 0).Dom := by
  refine ⟨search_sound, fun h => ?_⟩
  obtain ⟨z, a⟩ := Part.dom_iff_mem.mp h
  obtain ⟨n, b⟩ := evaln_complete.mp a
  exact search_complete c n 0 (by simp [show evaln n c 0 = some z from b])

theorem search_agrees_iff {B : Tests Unit} (t : Set.univ ∈ B) (c : Nat.Partrec.Code) :
    Agrees B {0} (search c) (fun _ => ∅) ↔ ¬ (c.eval 0).Dom := by
  constructor
  · intro h a
    obtain ⟨_, e, _⟩ := (agrees_iff.mp h).1 _ t ⟨rfl, (), (search_iff c).mpr a, trivial⟩
    exact e
  · intro h
    apply agrees_iff.mpr
    refine ⟨?_, diverge_le _⟩
    rintro Q q _ ⟨rfl, y, a, _⟩
    exact (h (search_sound a)).elim

/-- Even the single top continuation rules out a computably enumerable
sound and complete list of the codes whose loop agrees with divergence. -/
theorem agreement_not_re {B : Tests Unit} (t : Set.univ ∈ B) :
    ¬ REPred (fun c => Agrees B {0} (search c) (fun _ => ∅)) :=
  fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq (search_agrees_iff t))

end Silmaril.SSA.AssertionSigma.Proofs
