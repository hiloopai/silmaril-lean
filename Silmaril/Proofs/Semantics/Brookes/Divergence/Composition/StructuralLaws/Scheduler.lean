module

public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Defs
public import Silmaril.Semantics.Brookes.Divergence.Thms
public import Mathlib.Logic.Equiv.Prod

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws

open Silmaril.Semantics.Brookes.Divergence

universe u v w x y z r

variable {Store : Type u} {A : Type v} {B : Type w} {C : Type r}
  {X : Type x} {Y : Type y} {Z : Type z}

private theorem parallel_returns {p : Machine Store X A} {q : Machine Store Y B}
    {x : X} {y : Y} {a : A} {b : B} :
    (p.parallel q).inspect (x, y) = .inl (a, b) ↔
      p.inspect x = .inl a ∧ q.inspect y = .inl b := by
  cases hp : p.inspect x <;> cases hq : q.inspect y <;>
    simp [Machine.parallel, hp, hq, Prod.mk.injEq]

theorem parallel_swap_iso (p : Machine Store X A) (q : Machine Store Y B) :
    Machine.ControlIso (p.parallel q) (q.parallel p) (Equiv.prodComm X Y) Prod.swap where
  steps := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ label
    change (p.parallel q).Steps (x, y) label (x', y') ↔
      (q.parallel p).Steps (y, x) label (y', x')
    simp only [Machine.parallel_steps_iff, Or.comm]
  returns := by
    rintro ⟨x, y⟩ ⟨b, a⟩
    change (q.parallel p).inspect (y, x) = .inl (b, a) ↔
      ∃ ab, (p.parallel q).inspect (x, y) = .inl ab ∧ ab.swap = (b, a)
    rw [parallel_returns]
    constructor
    · rintro ⟨hb, ha⟩
      exact ⟨(a, b), parallel_returns.mpr ⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨a', b'⟩, h, hval⟩
      change (b', a') = (b, a) at hval
      have ⟨hb, ha⟩ := Prod.mk.inj hval
      subst b' a'
      exact (parallel_returns.mp h).symm

theorem parallel_assoc_iso (p : Machine Store X A) (q : Machine Store Y B) (r : Machine Store Z C) :
    Machine.ControlIso ((p.parallel q).parallel r) (p.parallel (q.parallel r))
      (Equiv.prodAssoc X Y Z) (fun ab_c => (ab_c.1.1, ab_c.1.2, ab_c.2)) where
  steps := by
    rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ label
    change ((p.parallel q).parallel r).Steps ((x, y), z) label ((x', y'), z') ↔
      (p.parallel (q.parallel r)).Steps (x, y, z) label (x', y', z')
    simp only [Machine.parallel_steps_iff, Prod.mk.injEq]
    grind
  returns := by
    rintro ⟨⟨x, y⟩, z⟩ ⟨a, b, c⟩
    change (p.parallel (q.parallel r)).inspect (x, y, z) = .inl (a, b, c) ↔
      ∃ abc, ((p.parallel q).parallel r).inspect ((x, y), z) = .inl abc ∧
        (abc.1.1, abc.1.2, abc.2) = (a, b, c)
    rw [parallel_returns, parallel_returns]
    constructor
    · rintro ⟨ha, hb, hc⟩
      exact ⟨((a, b), c), parallel_returns.mpr ⟨parallel_returns.mpr ⟨ha, hb⟩, hc⟩, rfl⟩
    · rintro ⟨⟨⟨a', b'⟩, c'⟩, h, hval⟩
      change (a', b', c') = (a, b, c) at hval
      have ⟨ha, hbc⟩ := Prod.mk.inj hval
      have ⟨hb, hc⟩ := Prod.mk.inj hbc
      subst a' b' c'
      obtain ⟨hab, hc⟩ := parallel_returns.mp h
      exact ⟨(parallel_returns.mp hab).1, (parallel_returns.mp hab).2, hc⟩

theorem parallel_unit_left_iso (p : Machine Store X A) :
    Machine.ControlIso ((Machine.returning ()).parallel p) p (Equiv.punitProd X) Prod.snd where
  steps := by
    rintro ⟨u, x⟩ ⟨u', x'⟩ label
    cases u
    cases u'
    change ((Machine.returning ()).parallel p).Steps ((), x) label ((), x') ↔ p.Steps x label x'
    rw [Machine.parallel_steps_iff]
    change (False ∧ x' = x) ∨ (p.Steps x label x' ∧ () = ()) ↔ _
    simp
  returns := by
    rintro ⟨u, x⟩ a
    cases u
    change p.inspect x = .inl a ↔
      ∃ ua, ((Machine.returning ()).parallel p).inspect ((), x) = .inl ua ∧ ua.2 = a
    constructor
    · intro h
      exact ⟨((), a), parallel_returns.mpr ⟨rfl, h⟩, rfl⟩
    · rintro ⟨⟨u, b⟩, h, rfl⟩
      exact (parallel_returns.mp h).2

theorem parallel_unit_right_iso (p : Machine Store X A) :
    Machine.ControlIso (p.parallel (Machine.returning ())) p (Equiv.prodPUnit X) Prod.fst where
  steps := by
    rintro ⟨x, u⟩ ⟨x', u'⟩ label
    cases u
    cases u'
    change (p.parallel (Machine.returning ())).Steps (x, ()) label (x', ()) ↔ p.Steps x label x'
    rw [Machine.parallel_steps_iff]
    change (p.Steps x label x' ∧ () = ()) ∨ (False ∧ x' = x) ↔ _
    simp
  returns := by
    rintro ⟨x, u⟩ a
    cases u
    change p.inspect x = .inl a ↔
      ∃ au, (p.parallel (Machine.returning ())).inspect (x, ()) = .inl au ∧ au.1 = a
    constructor
    · intro h
      exact ⟨(a, ()), parallel_returns.mpr ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨b, u⟩, h, rfl⟩
      exact (parallel_returns.mp h).1

end Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws
