module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Thms
import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Cleanup

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Uniformity

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.LocallyNameless (Pure)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

private abbrev Bilateral {A : Type} (p q : Lowered A) :=
  Machine.Bilateral.{0,0,0,0,0} p.machine p.entry q.machine q.entry

private noncomputable def bilateralOf {A : Type} {p q : Lowered A}
    (h : p.MutuallySimulates q) : Bilateral p q :=
  ⟨h.1.choose, h.2.choose, h.1.choose_spec, h.2.choose_spec⟩

private theorem mutuallySimulates {A : Type} {p q : Lowered A} (cmp : Bilateral p q) :
    p.MutuallySimulates q :=
  ⟨⟨cmp.forward, cmp.forwardEntry⟩, ⟨cmp.backward, cmp.backwardEntry⟩⟩

private theorem silentReturnPath {A X : Type} {p : Machine Store X A} {x : X} {n : Nat} {a : A}
    (h : p.SilentReturn x n a) (s : Store) :
    ∃ y log, p.Path (x, s) log (y, s) ∧ Machine.Path.visible log = [] ∧ p.inspect y = .inl a := by
  induction h with
  | done returned => exact ⟨_, [], .nil _, rfl, returned⟩
  | step view _ ih =>
    obtain ⟨y, log, path, word, returned⟩ := ih
    refine ⟨y, _, .cons (label := .silent) ?_ rfl path, word, returned⟩
    simp [Machine.Steps, view, Round.pure]

private def silentReturning {A : Type} {p : Lowered A} {a : A} {n : Nat}
    (h : p.machine.SilentReturn p.entry n a) : Bilateral p (.returning a) where
  forward :=
    { Rank := Nat
      decrease := (· < ·)
      wellFounded := Nat.lt_wfRel.wf
      relates := fun k x _ => p.machine.SilentReturn x k a
      step := by
        intro k x _ next label s t related step realized
        cases related with
        | done ret => simp [Machine.Steps, ret] at step
        | step view tail =>
          simp only [Machine.Steps, view, Round.pure] at step
          obtain ⟨rfl, rfl⟩ := step
          change s = t at realized
          subst t
          exact ⟨_, (), [], .nil _, rfl, tail, fun _ => Nat.lt_succ_self _⟩
      returns := by
        intro k x y b related ret s
        cases related with
        | done view =>
          obtain rfl := Sum.inl.inj (view.symm.trans ret)
          exact ⟨y, [], .nil _, rfl, rfl⟩
        | step view _ => simp [ret] at view
      }
  backward :=
    { Rank := Nat
      decrease := (· < ·)
      wellFounded := Nat.lt_wfRel.wf
      relates := fun k _ x => p.machine.SilentReturn x k a
      step := by
        intro _ _ _ _ _ _ _ _ step _
        exact False.elim step
      returns := by
        intro _ _ _ b related ret s
        have eq : a = b := Sum.inl.inj ret
        subst b
        exact silentReturnPath related s
      }
  forwardEntry := ⟨n, h⟩
  backwardEntry := ⟨n, h⟩

private def mapThen {A B : Type} (p : Lowered A) (f : A → B) (next : A → Lowered B)
    (cmp : ∀ a, Bilateral (.returning (f a)) (next a)) :
    Bilateral ⟨p.Control, p.entry, p.machine.mapReturn f⟩ (p.bind next) :=
  (Machine.Bilateral.mapReturn_bindReturning p.machine p.entry f).trans
    ((Machine.Bilateral.refl p.machine p.entry).bindIndexed cmp)

private def returningRefl {A : Type} (a : A) : Bilateral (.returning a) (.returning a) :=
  Machine.Bilateral.refl (Lowered.returning a).machine (Lowered.returning a).entry

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {a : LetIter.LocallyNameless.Tm ν Instr n} {h b b' : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
  {A A' B : SCType}

set_option backward.isDefEq.respectTransparency false in
private def normalizeLeft (hh : HasType Instr Γ (.snoc β A) h A')
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A')
    (pureMap : ∀ x, Bilateral (lowerNative hh γ (ρ, x)) (.returning (f x))) (x : value A) :
    let body := lowerNative hb γ (ρ, x)
    Bilateral ⟨body.Control, body.entry, body.machine.mapReturn (Sum.map id f)⟩
      (lowerNative (.case hb (.inl HasType.newest) (.inr hh.underBinder)) γ (ρ, x)) := by
  refine mapThen (lowerNative hb γ (ρ, x)) (Sum.map id f) _ ?_
  intro result
  cases result with
  | inl y =>
    change Bilateral (.returning (.inl y : value B ⊕ value A'))
      ((Lowered.returning y).bind fun v => .returning (.inl v))
    exact Machine.Bilateral.mapReturn_bindReturning (Lowered.returning y).machine () Sum.inl
  | inr y =>
    change Bilateral (.returning (.inr (f y) : value B ⊕ value A'))
      ((lowerNative (hh.underBinder (X := A)) γ ((ρ, x), y)).bind fun v => .returning (.inr v))
    rw [Native.lowerNative_underBinder hh γ ρ x y]
    exact (Machine.Bilateral.mapReturn_bindReturning (Lowered.returning (f y)).machine ()
      (Sum.inr (α := value B))).trans ((pureMap y).symm.bindIndexed fun v =>
        returningRefl (Sum.inr (α := value B) v))

set_option backward.isDefEq.respectTransparency false in
public theorem iterUniformity_compares (ha : HasType Instr Γ β a A)
    (hh : HasType Instr Γ (.snoc β A) h A') (hp : Pure (⊥ : Bool) h)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A))
    (hb' : HasType Instr Γ (.snoc β A') b' (coprod B A'))
    (square : Deriv (⊥ : Bool) Γ (.case hb (.inl HasType.newest) (.inr hh.underBinder))
      (hb'.underBinder.instantiate hh))
    (ih : Native.Compares square) :
    Native.Compares (.iterUniformity ha hh hp hb hb' square) := by
  intro γ ρ
  choose steps f returns using fun x : value A => Native.pure_lowerNative_silentReturn hh hp γ (ρ, x)
  let pureMap (x : value A) := silentReturning (returns x)
  let seed := lowerNative ha γ ρ
  let body x := lowerNative hb γ (ρ, x)
  let body' x := lowerNative hb' γ (ρ, x)
  have rightAt (x : value A) :
      (lowerNative (hb'.underBinder.instantiate hh) γ (ρ, x)).MutuallySimulates (body' (f x)) := by
    have opened := Native.lowerNative_instantiate hh (hb'.underBinder (X := A)) γ (ρ, x) (returns x)
    change Lowered.MutuallySimulates _ (lowerNative hb' γ (ρ, f x))
    exact (Native.lowerNative_underBinder hb' γ ρ x (f x)) ▸ opened
  let squareAt (x : value A) :=
    ((normalizeLeft hh hb γ ρ f pureMap x).trans (bilateralOf (ih γ (ρ, x)))).trans
      (bilateralOf (rightAt x))
  let seedSquare := mapThen seed f (fun x => lowerNative hh γ (ρ, x)) fun x => (pureMap x).symm
  exact mutuallySimulates (Machine.Bilateral.iterateMap
    (body := fun x => (body x).machine) (body' := fun x => (body' x).machine)
    (enter := fun x => (body x).entry) (enter' := fun x => (body' x).entry)
    seedSquare squareAt)

public theorem iterUniformity_parallelEquivalent (ha : HasType Instr Γ β a A)
    (hh : HasType Instr Γ (.snoc β A) h A') (hp : Pure (⊥ : Bool) h)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A))
    (hb' : HasType Instr Γ (.snoc β A') b' (coprod B A'))
    (square : Deriv (⊥ : Bool) Γ (.case hb (.inl HasType.newest) (.inr hh.underBinder))
      (hb'.underBinder.instantiate hh))
    (ih : Native.Compares square)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    let p := lowerNative (.iter ha hb) γ ρ
    let q := lowerNative (.iter (.let₁ ha hh) hb') γ ρ
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  (bilateralOf (iterUniformity_compares ha hh hp hb hb' square ih γ ρ)).parallelEquivalent

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Uniformity
