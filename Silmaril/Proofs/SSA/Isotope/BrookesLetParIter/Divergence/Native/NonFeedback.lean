module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.LocallyNameless (Pure)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

theorem mutual_refl {A : Type} (p : Lowered A) : p.MutuallySimulates p :=
  let sim := Machine.WeakSimulation.refl p.machine
  ⟨⟨sim, PUnit.unit, rfl⟩, ⟨sim, PUnit.unit, rfl⟩⟩

theorem mutual_trans {A : Type} {p q r : Lowered A}
    (h : p.MutuallySimulates q) (k : q.MutuallySimulates r) : p.MutuallySimulates r := by
  obtain ⟨⟨pq, i, hi⟩, ⟨qp, j, hj⟩⟩ := h
  obtain ⟨⟨qr, k, hk⟩, ⟨rq, l, hl⟩⟩ := k
  exact ⟨⟨pq.trans qr, (k, i), q.entry, hi, hk⟩, ⟨rq.trans qp, (j, l), q.entry, hl, hj⟩⟩

private theorem returnExtension {A : Type} (p : Lowered A)
    (tail : A → Lowered A) {n : Nat}
    (total : ∀ a, (tail a).machine.SilentReturn (tail a).entry n a) :
    (p.bind tail).MutuallySimulates p :=
  Machine.compare_return_extension (Machine.ControlIso.refl p.machine) total p.entry

private theorem returning {A : Type} (a : A) :
    (Lowered.returning a).machine.SilentReturn (Lowered.returning a).entry 0 a :=
  Machine.SilentReturn.returning a

private theorem bindSilentReturn {A B : Type} {p : Lowered A} {next : A → Lowered B}
    {a : A} {b : B} {n m : Nat}
    (h : p.machine.SilentReturn p.entry n a)
    (k : (next a).machine.SilentReturn (next a).entry m b) :
    (p.bind next).machine.SilentReturn (p.bind next).entry (m + 1 + n) b :=
  h.bind k

private def abortThen {A B : Type} (p : Lowered Empty) (k : A → Lowered B) : Lowered B :=
  (p.bind Empty.elim).bind k

private theorem abortThen_steps {A B : Type} (p : Lowered Empty) (k : A → Lowered B)
    {x : p.Control} {label : Label Store} {next : (abortThen p k).Control} :
    (abortThen p k).machine.Steps (.inl (.inl x)) label next ↔
      ∃ z, p.machine.Steps x label z ∧ Sum.inl (Sum.inl z) = next := by
  cases view : p.machine.inspect x with
  | inl e => exact e.elim
  | inr round =>
    simp only [abortThen, Lowered.bind, Machine.Steps, Machine.bind, view, Round.map]
    constructor
    · rintro ⟨_, ⟨z, hs, rfl⟩, rfl⟩
      exact ⟨z, hs, rfl⟩
    · rintro ⟨z, hs, rfl⟩
      exact ⟨.inl z, ⟨z, hs, rfl⟩, rfl⟩

private def abortThen_simulation {A B : Type} (p : Lowered Empty) (k l : A → Lowered B) :
    Machine.WeakSimulation.{0,0,0,0,0} (abortThen p k).machine (abortThen p l).machine where
  Rank := Unit
  decrease := fun _ _ => False
  wellFounded := ⟨fun a => .intro a (fun _ h => False.elim h)⟩
  relates := fun _ x y => ∃ z : p.Control, x = .inl (.inl z) ∧ y = .inl (.inl z)
  step := by
    rintro _ _ _ next label s t ⟨z, rfl, rfl⟩ step realized
    obtain ⟨z', hs, rfl⟩ := (abortThen_steps p k).mp step
    have move := (abortThen_steps p l).mpr ⟨z', hs, rfl⟩
    exact ⟨(), .inl (.inl z'), [(label, (.inl (.inl z'), t))],
      .cons move realized (.nil _), List.append_nil _, ⟨z', rfl, rfl⟩, fun h => by cases h⟩
  returns := by
    rintro _ _ _ a ⟨z, rfl, rfl⟩ returned _
    cases view : p.machine.inspect z with
    | inl e => exact e.elim
    | inr _ => simp [abortThen, Lowered.bind, Machine.bind, view] at returned

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {t : LetIter.LocallyNameless.Tm ν Instr n}
  {A : SCType} (γ : CtxDen Γ) (ρ : BoundDen β)

theorem equivalent_letEta (d : HasType Instr Γ β t A) :
    (lowerNative (.let₁ d HasType.newest) γ ρ).MutuallySimulates (lowerNative d γ ρ) := by
  change ((lowerNative d γ ρ).bind Lowered.returning).MutuallySimulates _
  exact returnExtension _ _ returning

theorem equivalent_unitEta (d : HasType Instr Γ β t Silmaril.unit) :
    (lowerNative (.let₁ d .unit) γ ρ).MutuallySimulates (lowerNative d γ ρ) := by
  let p : Lowered Unit := lowerNative d γ ρ
  change (p.bind fun _ : Unit => Lowered.returning ()).MutuallySimulates p
  apply returnExtension (n := 0)
  intro a
  cases a
  exact returning ()

theorem equivalent_pairEta {B : SCType} (d : HasType Instr Γ β t (product A B)) :
    (lowerNative (.let₂ d (.pair HasType.previous HasType.newest)) γ ρ).MutuallySimulates
      (lowerNative d γ ρ) := by
  let p : Lowered (value A × value B) := lowerNative d γ ρ
  change (p.bind fun ab => (Lowered.returning ab.1).bind fun a =>
    (Lowered.returning ab.2).bind fun b => Lowered.returning (a, b)).MutuallySimulates p
  apply returnExtension (n := 2)
  intro ab
  cases ab with
  | mk a b =>
    exact bindSilentReturn (returning a) (bindSilentReturn (returning b) (returning (a, b)))

theorem equivalent_caseEta {B : SCType} (d : HasType Instr Γ β t (coprod A B)) :
    (lowerNative (.case d (.inl HasType.newest) (.inr HasType.newest)) γ ρ).MutuallySimulates
      (lowerNative d γ ρ) := by
  simp only [lowerNative]
  apply returnExtension (n := 1)
  intro e
  cases e with
  | inl a => exact bindSilentReturn (returning a) (returning (Sum.inl (β := value B) a))
  | inr b => exact bindSilentReturn (returning b) (returning (Sum.inr (α := value A) b))

theorem equivalent_emptyInitial {b c : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    {B : SCType} (d : HasType Instr Γ β t Silmaril.empty)
    (e : HasType Instr Γ (.snoc β A) b B) (f : HasType Instr Γ (.snoc β A) c B) :
    (lowerNative (.let₁ (.abort d) e) γ ρ).MutuallySimulates (lowerNative (.let₁ (.abort d) f) γ ρ) := by
  let p : Lowered Empty := lowerNative d γ ρ
  let k (a : value A) := lowerNative e γ (ρ, a)
  let l (a : value A) := lowerNative f γ (ρ, a)
  change (abortThen p k).MutuallySimulates (abortThen p l)
  exact ⟨⟨abortThen_simulation p k l, (), p.entry, rfl, rfl⟩,
    ⟨abortThen_simulation p l k, (), p.entry, rfl, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem pure_lowerNative_silentReturn (d : HasType Instr Γ β t A) (hp : Pure (⊥ : Bool) t) :
    let p := lowerNative d γ ρ
    ∃ k a, p.machine.SilentReturn p.entry k a := by
  induction d with
  | fv h => exact ⟨0, _, returning (CtxDen.lookup γ _ h)⟩
  | bv => exact ⟨0, _, returning (BoundDen.get ρ _)⟩
  | unit => exact ⟨0, (), returning ()⟩
  | op ha ih =>
    cases hp with
    | op hf hpa =>
      have identity := (pure_instruction_iff _).mp hf
      cases identity
      obtain ⟨k, a, hs⟩ := ih ρ hpa
      let op := Machine.once (instruction Instr.identity a)
      have view : (Round.pure (Store := Store) a).map some = Round.pure (some a) := by
        apply congrArg Round.mk
        funext label next
        apply propext
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨a, ⟨rfl, rfl⟩, rfl⟩
      have ht : op.SilentReturn none 1 a := .step (congrArg Sum.inr view) (.done rfl)
      exact ⟨_, _, bindSilentReturn hs ht⟩
  | let₁ ha hb iha ihb =>
    cases hp with
    | let₁ hpa hpb =>
      obtain ⟨_, a, hs⟩ := iha ρ hpa
      obtain ⟨_, _, ht⟩ := ihb (ρ, a) hpb
      exact ⟨_, _, bindSilentReturn hs ht⟩
  | pair ha hb iha ihb =>
    cases hp with
    | pair hpa hpb =>
      obtain ⟨_, a, hs⟩ := iha ρ hpa
      obtain ⟨_, b, ht⟩ := ihb ρ hpb
      exact ⟨_, _, bindSilentReturn hs (bindSilentReturn ht (returning (a, b)))⟩
  | let₂ ha hb iha ihb =>
    cases hp with
    | let₂ hpa hpb =>
      obtain ⟨_, ab, hs⟩ := iha ρ hpa
      obtain ⟨_, _, ht⟩ := ihb ((ρ, ab.1), ab.2) hpb
      exact ⟨_, _, bindSilentReturn hs ht⟩
  | inl ha ih =>
    cases hp with
    | inl hpa =>
      obtain ⟨_, a, hs⟩ := ih ρ hpa
      exact ⟨_, _, bindSilentReturn hs (returning (Sum.inl a))⟩
  | inr hb ih =>
    cases hp with
    | inr hpb =>
      obtain ⟨_, b, hs⟩ := ih ρ hpb
      exact ⟨_, _, bindSilentReturn hs (returning (Sum.inr b))⟩
  | case he hl hr ihe ihl ihr =>
    cases hp with
    | case hpe hpl hpr =>
      obtain ⟨_, e, hs⟩ := ihe ρ hpe
      cases e with
      | inl a =>
        obtain ⟨_, _, ht⟩ := ihl (ρ, a) hpl
        exact ⟨_, _, bindSilentReturn hs ht⟩
      | inr b =>
        obtain ⟨_, _, ht⟩ := ihr (ρ, b) hpr
        exact ⟨_, _, bindSilentReturn hs ht⟩
  | abort ha ih =>
    cases hp with
    | abort hpa =>
      obtain ⟨_, e, _⟩ := ih ρ hpa
      exact e.elim
  | iter ha hb iha ihb => cases hp
  | sub ha cast ih =>
    obtain ⟨_, a, hs⟩ := ih ρ hp
    exact ⟨_, _, bindSilentReturn hs (returning (coerce cast a))⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native
