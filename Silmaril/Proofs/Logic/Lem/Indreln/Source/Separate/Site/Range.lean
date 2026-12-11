module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Site.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs

open Core Generation
variable {m : Nat} {T : TypeModel} {σ : Signature 0 m} {S : Shape 0 m}
  (b : Site T σ S)

theorem least : IsLeast {X | b.Closed X} b.denotes := by
  refine ⟨⟨fun i a h xs hx X cl => cl.1 i a h xs hx, ?_⟩, fun X cl _ _ h => h X cl⟩
  intro k r hr hi ρ h X cl
  exact cl.2 k r hr hi ρ ⟨h.1, fun j => h.2.1 j X cl, fun f hf => h.2.2 f hf X cl⟩

theorem fixed {i a} (h : b.input i = some a) (xs : Args T σ Fin.elim0 i) :
    xs ∈ b.denotes i ↔ a.pred xs = true := by
  let X : Relations T σ Fin.elim0 := fun j => {ys | ∀ c, b.input j = some c → c.pred ys = true}
  have cl : b.Closed X := by
    constructor
    · intro j c hc ys hy d hd
      cases Option.some.inj (hd.symm.trans hc)
      exact hy
    · intro k r _ hi ρ _ d hd
      rw [hi] at hd
      cases hd
  exact ⟨fun hx => hx X cl a h, fun ha => (least b).1.1 i a h xs ha⟩

theorem accepts (Q : Adapter.Full T) (f : Fact T σ Fin.elim0) :
    b.accepts Q f = true ↔ f.holds b.denotes := by
  classical
  unfold Site.accepts
  rw [Q.property]
  refine decide_eq_true_iff.trans ⟨?_, ?_⟩
  · intro h X cl
    by_contra hn
    exact Bool.noConfusion (h (some ⟨X, cl, hn⟩))
  · intro h v
    cases v with
    | none => rfl
    | some x => exact (x.2.2 (h x.1 x.2.1)).elim

variable (eqs : EqualArgs T σ Fin.elim0) (test : Fact T σ Fin.elim0 → Bool)

theorem input {i a} (h : b.input i = some a) (v : S.value T Fin.elim0 i) :
    b.read eqs test v = a.read v := by
  cases v with
  | node k ρ sub => simp only [Site.read, h]

theorem node {k r} (hr : b.row k = some r) (hi : b.input (S.ctor k).head = none)
    (ρ : @Env 0 _ T Fin.elim0 (S.ctor k).locals.types)
    (sub : ∀ j, S.value T Fin.elim0 ((S.ctor k).child j)) (xs : Args T σ Fin.elim0 (S.ctor k).head) :
    b.read eqs test (.node k ρ sub) = some xs ↔
      (r ρ).guards = true ∧ (∀ j, b.read eqs test (sub j) = some ((r ρ).direct j)) ∧
      (∀ f ∈ (r ρ).mapped, test f = true) ∧ (r ρ).head = xs := by
  simp [Site.read, hi, hr, agrees, and_assoc]

theorem exactRange (ha : b.ExactInputs)
    (ht : ∀ f, test f = true ↔ f.holds b.denotes) {i} (xs : Args T σ Fin.elim0 i) :
    (∃ v, b.read eqs test v = some xs) ↔ xs ∈ b.denotes i := by
  constructor
  · rintro ⟨v, ok⟩
    induction v with
    | node k ρ sub ih =>
      cases hi : b.input (S.ctor k).head with
      | some a =>
        rw [input b eqs test hi] at ok
        exact (fixed b hi xs).mpr ((ha _ a hi xs).mp ⟨_, ok⟩)
      | none =>
        cases hr : b.row k with
        | none => simp [Site.read, hi, hr] at ok
        | some r =>
          obtain ⟨hg, hs, hm, rfl⟩ := (node b eqs test hr hi ρ sub xs).mp ok
          exact (least b).1.2 k r hr hi ρ
            ⟨hg, fun j => ih j _ (hs j), fun f h => (ht f).mp (hm f h)⟩
  · intro hx
    let X : Relations T σ Fin.elim0 := fun j =>
      {ys | ys ∈ b.denotes j ∧ ∃ v, b.read eqs test v = some ys}
    have cl : b.Closed X := by
      constructor
      · intro j a h ys hy
        obtain ⟨v, hv⟩ := (ha j a h ys).mpr hy
        exact ⟨(fixed b h ys).mpr hy, v, (input b eqs test h v).trans hv⟩
      · intro k r hr hi ρ h
        choose sub hs using fun j => (h.2.1 j).2
        have hm := fun f hf => (h.2.2 f hf).1
        exact ⟨(least b).1.2 k r hr hi ρ ⟨h.1, fun j => (h.2.1 j).1, hm⟩,
          .node k ρ sub, (node b eqs test hr hi ρ sub _).mpr ⟨h.1, hs, fun f hf => (ht f).mpr (hm f hf), rfl⟩⟩
    exact (hx X cl).2

end Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs
