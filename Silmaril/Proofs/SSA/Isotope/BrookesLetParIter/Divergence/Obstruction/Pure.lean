module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Thms
import Silmaril.Semantics.Brookes.Divergence.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

private structure Budget {A : Type} (p : Lowered A) (bound : Nat) where
  rank : p.Control → Nat
  bounded : ∀ c, rank c ≤ bound
  step : ∀ {c label next}, p.machine.Steps c label next →
    label = .silent ∧ rank next < rank c
  ready : ∀ c, (∃ a, p.machine.inspect c = .inl a) ∨
    ∃ next, p.machine.Steps c .silent next

private def Budget.weaken {A : Type} {p : Lowered A} {m n : Nat}
    (b : Budget p m) (h : m ≤ n) : Budget p n :=
  ⟨b.rank, fun c => (b.bounded c).trans h, b.step, b.ready⟩

private def Budget.returning {A : Type} (a : A) : Budget (.returning a) 0 where
  rank _ := 0
  bounded _ := Nat.le_refl _
  step h := False.elim h
  ready _ := .inl ⟨a, rfl⟩

private def Budget.identity (a : Nat) :
    Budget ⟨Option Nat, none, Machine.once (instruction .identity a)⟩ 1 where
  rank
    | none => 1
    | some _ => 0
  bounded c := by
    cases c with
    | none => exact Nat.le_refl 1
    | some _ => exact Nat.zero_le 1
  step {c label next} h := by
    cases c with
    | none =>
        obtain ⟨b, ⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨rfl, Nat.zero_lt_one⟩
    | some _ => exact False.elim h
  ready c := by
    cases c with
    | none => exact .inr ⟨some a, a, ⟨rfl, rfl⟩, rfl⟩
    | some b => exact .inl ⟨b, rfl⟩

private def Budget.bind {A B : Type} {p : Lowered A} {k : A → Lowered B} {m n : Nat}
    (bp : Budget p m) (bk : ∀ a, Budget (k a) n) : Budget (p.bind k) (m + n + 1) where
  -- The first phase sits above every possible continuation rank.
  rank
    | .inl c => bp.rank c + n + 1
    | .inr ⟨a, c⟩ => (bk a).rank c
  bounded c := by
    cases c with
    | inl c =>
        change bp.rank c + n + 1 ≤ m + n + 1
        have h := bp.bounded c
        omega
    | inr c =>
        change (bk c.1).rank c.2 ≤ m + n + 1
        have h := (bk c.1).bounded c.2
        omega
  step {c label next} h := by
    cases c with
    | inl c =>
        cases hi : p.machine.inspect c with
        | inl a =>
            simp only [Lowered.bind, Machine.Steps, Machine.bind, hi, Round.pure] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨rfl, ?_⟩
            change (bk a).rank (k a).entry < bp.rank c + n + 1
            have h := (bk a).bounded (k a).entry
            omega
        | inr r =>
            simp only [Lowered.bind, Machine.Steps, Machine.bind, hi, Round.map] at h
            obtain ⟨c', hr, rfl⟩ := h
            have hp : p.machine.Steps c label c' := by
              simpa only [Machine.Steps, hi] using hr
            obtain ⟨hl, hd⟩ := bp.step hp
            refine ⟨hl, ?_⟩
            change bp.rank c' + n + 1 < bp.rank c + n + 1
            omega
    | inr c =>
        obtain ⟨a, c⟩ := c
        cases hi : (k a).machine.inspect c with
        | inl b =>
            simp [Lowered.bind, Machine.Steps, Machine.bind, Machine.indexed, hi] at h
        | inr r =>
            simp only [Lowered.bind, Machine.Steps, Machine.bind, Machine.indexed, hi,
              Sum.map_inr, Round.map] at h
            obtain ⟨_, ⟨c', hr, rfl⟩, rfl⟩ := h
            have hk : (k a).machine.Steps c label c' := by
              simpa only [Machine.Steps, hi] using hr
            exact (bk a).step hk
  ready c := by
    cases c with
    | inl c =>
        cases hi : p.machine.inspect c with
        | inl a =>
            refine .inr ⟨.inr ⟨a, (k a).entry⟩, ?_⟩
            simp [Lowered.bind, Machine.Steps, Machine.bind, hi, Round.pure]
        | inr r =>
            rcases bp.ready c with ⟨a, ha⟩ | ⟨c', h⟩
            · simp [hi] at ha
            · refine .inr ⟨.inl c', ?_⟩
              simp only [Lowered.bind, Machine.Steps, Machine.bind, hi, Round.map]
              exact ⟨c', by simpa only [Machine.Steps, hi] using h, rfl⟩
    | inr c =>
        obtain ⟨a, c⟩ := c
        rcases (bk a).ready c with ⟨b, hi⟩ | ⟨c', h⟩
        · exact .inl ⟨b, by simp [Lowered.bind, Machine.bind, Machine.indexed, hi]⟩
        · cases hi : (k a).machine.inspect c with
          | inl b => simp [Machine.Steps, hi] at h
          | inr r =>
              refine .inr ⟨.inr ⟨a, c'⟩, ?_⟩
              simp only [Lowered.bind, Machine.Steps, Machine.bind, Machine.indexed, hi,
                Sum.map_inr, Round.map]
              exact ⟨_, ⟨c', by simpa only [Machine.Steps, hi] using h, rfl⟩, rfl⟩

private def Budget.parallel {A B : Type} {p : Lowered A} {q : Lowered B} {m n : Nat}
    (bp : Budget p m) (bq : Budget q n) :
    Budget ⟨p.Control × q.Control, (p.entry, q.entry), p.machine.parallel q.machine⟩ (m + n) where
  rank c := bp.rank c.1 + bq.rank c.2
  bounded c := Nat.add_le_add (bp.bounded c.1) (bq.bounded c.2)
  step h := by
    rcases Machine.parallel_steps_iff.mp h with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · obtain ⟨hl, hd⟩ := bp.step hp
      exact ⟨hl, by rw [hq]; omega⟩
    · obtain ⟨hl, hd⟩ := bq.step hq
      exact ⟨hl, by rw [hp]; omega⟩
  ready c := by
    rcases bp.ready c.1 with ⟨a, ha⟩ | ⟨p', hp⟩
    · rcases bq.ready c.2 with ⟨b, hb⟩ | ⟨q', hq⟩
      · exact .inl ⟨(a, b), by simp [Machine.parallel, ha, hb]⟩
      · exact .inr ⟨(c.1, q'), Machine.parallel_steps_iff.mpr (.inr ⟨hq, rfl⟩)⟩
    · exact .inr ⟨(p', c.2), Machine.parallel_steps_iff.mpr (.inl ⟨hp, rfl⟩)⟩

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {t : LetParIter.Tm ν Instr n} {A : SCType}

private theorem lower_budget (d : Parallel.Derivation Instr Γ β t A) (h : Parallel.Pure false t) :
    ∃ bound, ∀ (γ : CtxDen Γ) (ρ : BoundDen β), Nonempty (Budget (lower d γ ρ) bound) := by
  classical
  induction d with
  | fv => exact ⟨0, fun _ _ => ⟨Budget.returning _⟩⟩
  | bv => exact ⟨0, fun _ _ => ⟨Budget.returning _⟩⟩
  | unit => exact ⟨0, fun _ _ => ⟨Budget.returning _⟩⟩
  | op da ih =>
      cases h with
      | op hf ha =>
          obtain rfl := (pure_instruction_iff _).mp hf
          obtain ⟨na, ba⟩ := ih ha
          exact ⟨na + 1 + 1, fun γ ρ =>
            ⟨(ba γ ρ).some.bind Budget.identity⟩⟩
  | let₁ da db iha ihb =>
      cases h with
      | let₁ ha hb =>
          obtain ⟨na, ba⟩ := iha ha
          obtain ⟨nb, bb⟩ := ihb hb
          exact ⟨na + nb + 1, fun γ ρ =>
            ⟨(ba γ ρ).some.bind fun a => (bb γ (ρ, a)).some⟩⟩
  | pair da db iha ihb =>
      cases h with
      | pair ha hb =>
          obtain ⟨na, ba⟩ := iha ha
          obtain ⟨nb, bb⟩ := ihb hb
          exact ⟨na + (nb + 0 + 1) + 1, fun γ ρ =>
            ⟨(ba γ ρ).some.bind fun a =>
              (bb γ ρ).some.bind fun b => Budget.returning (a, b)⟩⟩
  | let₂ da db iha ihb =>
      cases h with
      | let₂ ha hb =>
          obtain ⟨na, ba⟩ := iha ha
          obtain ⟨nb, bb⟩ := ihb hb
          exact ⟨na + nb + 1, fun γ ρ =>
            ⟨(ba γ ρ).some.bind fun ab => (bb γ ((ρ, ab.1), ab.2)).some⟩⟩
  | inl da ih =>
      cases h with
      | inl ha =>
          obtain ⟨na, ba⟩ := ih ha
          exact ⟨na + 0 + 1, fun γ ρ =>
            ⟨(ba γ ρ).some.bind fun a => Budget.returning (Sum.inl a)⟩⟩
  | inr db ih =>
      cases h with
      | inr hb =>
          obtain ⟨nb, bb⟩ := ih hb
          exact ⟨nb + 0 + 1, fun γ ρ =>
            ⟨(bb γ ρ).some.bind fun b => Budget.returning (Sum.inr b)⟩⟩
  | case de dl dr ihe ihl ihr =>
      cases h with
      | case he hl hr =>
          obtain ⟨ne, be⟩ := ihe he
          obtain ⟨nl, bl⟩ := ihl hl
          obtain ⟨nr, br⟩ := ihr hr
          refine ⟨ne + max nl nr + 1, fun γ ρ => ⟨(be γ ρ).some.bind ?_⟩⟩
          exact fun
            | .inl a => (bl γ (ρ, a)).some.weaken (Nat.le_max_left _ _)
            | .inr b => (br γ (ρ, b)).some.weaken (Nat.le_max_right _ _)
  | abort da ih =>
      cases h with
      | abort ha =>
          obtain ⟨na, ba⟩ := ih ha
          exact ⟨na + 0 + 1, fun γ ρ => ⟨(ba γ ρ).some.bind (fun a => nomatch a)⟩⟩
  | iter => cases h
  | par da db iha ihb =>
      cases h with
      | par ha hb =>
          obtain ⟨na, ba⟩ := iha ha
          obtain ⟨nb, bb⟩ := ihb hb
          exact ⟨na + nb, fun γ ρ => ⟨(ba γ ρ).some.parallel (bb γ ρ).some⟩⟩

theorem pure_lower_budget (d : Parallel.Derivation Instr Γ β t A) (h : Parallel.Pure false t) :
    ∃ bound, ∀ (γ : CtxDen Γ) (ρ : BoundDen β),
      let p := lower d γ ρ
      ∃ rank : p.Control → Nat,
        (∀ c, rank c ≤ bound) ∧
        (∀ {c label next}, p.machine.Steps c label next →
          label = .silent ∧ rank next < rank c) ∧
        (∀ c, (∃ a, p.machine.inspect c = .inl a) ∨
          ∃ next, p.machine.Steps c .silent next) := by
  obtain ⟨bound, budget⟩ := lower_budget d h
  exact ⟨bound, fun γ ρ => (budget γ ρ).elim fun b => ⟨b.rank, b.bounded, b.step, b.ready⟩⟩

theorem pure_lower_no_infinite (d : Parallel.Derivation Instr Γ β t A) (h : Parallel.Pure false t)
    (γ : CtxDen Γ) (ρ : BoundDen β) (s : Store) :
    ¬ Nonempty ((lower d γ ρ).machine.InfiniteRun (lower d γ ρ).entry s) := by
  rintro ⟨run⟩
  obtain ⟨_, budget⟩ := pure_lower_budget d h
  obtain ⟨rank, _, step, _⟩ := budget γ ρ
  have decreases (i : Nat) : rank (run.control i) + i ≤ rank (run.control 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
        have h := (step (run.steps i)).2
        omega
  have h := decreases (rank (run.control 0) + 1)
  omega

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction
