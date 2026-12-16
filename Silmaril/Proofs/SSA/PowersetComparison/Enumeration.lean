module

public import Silmaril.SSA.PowersetComparison.Enumeration.Defs

/-! Transfer the existing pure non-enumerability template to
Neel Krishnaswami's powerset model, including arbitrary pure interpretations. -/

public section

namespace Silmaril.SSA.PowersetComparison.Enumeration.Proofs

open _root_.SSA Nom SepAlg AssertionPowerset AssertionCompleteness.Schema
open Silmaril.Relational.UB
open Nat.Partrec (Code)

theorem numeric_valid : numeric.Valid := by
  intro f a e
  cases f with
  | read => exact HeapTheory.valid data .read a e
  | write => exact HeapTheory.valid data .write a e
  | alloc => exact HeapTheory.valid data .alloc a e
  | free => exact HeapTheory.valid data .free a e
  | ch =>
    rintro h hh g w j ⟨x, u⟩ hu
    change u = w at hu
    subst u
    exact ⟨h, hh, j⟩

private theorem standard : Pure.Preserves (C := numeric) (I := naturals.model) (fun _ => id) := by
  intro p x
  cases p with
  | start => rfl
  | next => rfl
  | view =>
    change Sum.map id id (naturalOp .view x) = naturalOp .view x
    cases naturalOp .view x <;> rfl

variable (w : Interpretation)

-- Only Val occurs in the pure signature. Make this arbitrary set discrete.
-- The other base types can map to a fixed atom. Only the scheduler is needed.
private abbrev base : S.Base → Type
  | .loc | .tid | .lck => ℕ
  | .val => w.spec.impl.base .val

private instance (b : S.Base) : Nominal ℕ (base w b) :=
  match b with
  | .loc | .tid | .lck => inferInstanceAs (Nominal ℕ ℕ)
  | .val => Nominal.discrete ℕ _

private def pop : (p : S.POp) → Ref.TyDen (base w) (S.psrc p) → Ref.TyDen (base w) (S.ptrg p)
  | .start => w.spec.impl.pop .start
  | .next => w.spec.impl.pop .next
  | .view => w.spec.impl.pop .view

private noncomputable def machine : Machine ℕ (Ref.actSigOf S (base w)) (_root_.SSA.Heap ℕ) where
  step
    | ⟨.ch, _⟩, h => some {o | o = Res.mk ∅ (Sum.inl PUnit.unit, h) ∨
        o = Res.mk ∅ (Sum.inr PUnit.unit, h)}
    | _, _ => none

private noncomputable def treeModel : Ref.Model ℕ S (_root_.SSA.Heap ℕ) where
  base := base w
  loc := .loc
  ofName := id
  ofName_smul _ _ := rfl
  pop := pop w
  pop_smul p π v := by
    cases p with
    | start => rfl
    | next => rfl
    | view =>
      conv_lhs => change pop w .view v
      cases pop w .view v <;> rfl
  mach := machine w
  sched.ch := ⟨.ch, PUnit.unit⟩
  sched.l := Sum.inl PUnit.unit
  sched.r := Sum.inr PUnit.unit
  sched.ne h := by cases h
  sched.fix_ch _ := rfl
  sched.fix_res _ b := by cases b <;> rfl
  sched.step_eq _ := rfl

private def mapBase : Pure.DataMap w.spec (treeModel w)
  | .loc | .tid | .lck => fun _ => (0 : ℕ)
  | .val => id

private theorem preserves : Pure.Preserves (mapBase w) := by
  intro p x
  cases p with
  | start => rfl
  | next => rfl
  | view =>
    change Sum.map id id (w.spec.impl.pop .view x) = w.spec.impl.pop .view x
    cases w.spec.impl.pop .view x <;> rfl

variable {H N W : Type} [SepAlg H] [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {C : Spec H S} {I : Ref.Model N S W} {f : Pure.DataMap C I}

private theorem bot_triple : Triple (Set.univ : Set H) (⊥ : Beh H Unit) (fun _ => Set.univ) :=
  fun _ _ _ _ _ => Catastrophic.wp_bot

/-- On a pure closed unit-exit program, equivalence to a silent back
edge transfers in both directions. No assertions or actions are needed. -/
theorem equivalent_spin (h : Pure.Preserves f) {r : Reg S [] (.arr .unit)}
    (hr : AssertionCompleteness.Schema.Pure r) :
    C.Equivalent r spin (fun _ _ => Set.univ) (fun _ _ => Set.univ) ↔
      AssertionCompleteness.Equivalent (AssertionCompleteness.realize I r) AssertionCompleteness.spin := by
  have k := Pure.compare h r hr .unit .unit
  have z := Pure.compare h spin ⟨trivial, trivial, trivial⟩ .unit .unit
  have p : C.run spin .unit .unit = ⊥ := by
    rcases z with ⟨e, _⟩ | ⟨u, _, e⟩
    · exact e
    · change (AssertionCompleteness.spin (I := I) (Γ := [])).den .unit = Tree.ret _ at e
      rw [AssertionCompleteness.spin_den] at e
      exact (Tree.bot_ne_ret _ e).elim
  have test : ∀ γ, (AssertionCompleteness.realize I r).den γ = Tree.ret .unit ∨
      (AssertionCompleteness.realize I r).den γ = ⊥ := by
    rintro ⟨⟩
    rcases k with ⟨_, e⟩ | ⟨⟨⟩, _, e⟩
    · exact .inr e
    · exact .inl e
  rw [AssertionCompleteness.equivalent_iff _ test
    (fun γ => .inr (AssertionCompleteness.spin_den γ))]
  rcases k with ⟨a, b⟩ | ⟨⟨⟩, a, b⟩
  · constructor
    · rintro _ ⟨⟩ _
      exact b.trans (AssertionCompleteness.spin_den _).symm
    · rintro _ ⟨⟩ ⟨⟩
      rw [a, p]
      exact ⟨bot_triple, bot_triple, fun _ _ _ _ _ => rfl⟩
  · constructor
    · intro e
      have hh := (e .unit .unit).2.2 emp trivial emp emp (join_emp _)
      rw [a, p] at hh
      have v : Catastrophic.wp (fun _ => False) (ret () (emp : H)) := by
        rw [hh]
        exact Catastrophic.wp_bot
      exact ((Catastrophic.wp_pure _).mp v).elim
    · intro e
      have hh := e .unit ⟨emp, trivial⟩
      rw [AssertionCompleteness.spin_den] at hh
      exact (Tree.bot_ne_ret _ (hh.symm.trans b)).elim

/-- C0 for any class containing the numerical finite-heap model, including
the singleton class and all interpretations of the pure instructions. -/
theorem template :
    ∃ t : Template, (∀ n, AssertionCompleteness.Schema.Pure (t.region n)) ∧
      ∀ (K : Interpretation → Prop), K witness →
        ∀ n, Valid t K n ↔ ¬ ((Denumerable.ofNat Code n).eval 0).Dom := by
  obtain ⟨t, ht, hv⟩ := universal_template
  refine ⟨t, ht, fun K ok n => ⟨?_, ?_⟩⟩
  · intro e
    apply (hv (· = naturals) rfl n).mp
    rintro _ rfl
    exact (equivalent_spin standard (ht n)).mp (e witness ok)
  · intro hn w _
    let a : World := ⟨ℕ, _root_.SSA.Heap ℕ, treeModel w⟩
    have e := (hv (fun _ => True) trivial n).mpr hn a trivial
    exact (equivalent_spin (preserves w) (ht n)).mpr e

/-- The input is just the number of repetitions of one fixed piece of syntax.
See also AssertionCompleteness.Schema.Template.computable_region. -/
theorem not_enumerable :
    ∃ t : Template, (∀ n, AssertionCompleteness.Schema.Pure (t.region n)) ∧
      ∀ (K : Interpretation → Prop), K witness → ¬ REPred (Valid t K) := by
  obtain ⟨t, ht, hv⟩ := template
  refine ⟨t, ht, fun K hK => AssertionCompleteness.not_re_of_reduction
    (ComputablePred.halting_problem_not_re 0) ?_⟩
  refine ⟨Encodable.encode, Primrec.encode.to_comp, fun c => ?_⟩
  rw [hv K hK, Denumerable.ofNat_encode]

end Silmaril.SSA.PowersetComparison.Enumeration.Proofs
