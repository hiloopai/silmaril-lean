module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.Scheduler.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Thms
import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native.BindEffects (compare_returning_bind)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

private abbrev Simulates {A : Type} (p q : Lowered A) : Prop :=
  ∃ sim : Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine q.machine,
    ∃ rank, sim.relates rank p.entry q.entry

private theorem bind_simulates {A B : Type} {p q : Lowered A} {k l : A → Lowered B}
    (seed : Simulates p q) (tails : ∀ a, Simulates (k a) (l a)) :
    Simulates (p.bind k) (q.bind l) := by
  obtain ⟨first, rank, related⟩ := seed
  let family a := Classical.choose (tails a)
  have entries (a : A) : ∃ r, (family a).relates r (k a).entry (l a).entry :=
    Classical.choose_spec (tails a)
  let sim := first.bind (Machine.WeakSimulation.indexed family)
    (fun a => ⟨a, (k a).entry⟩) (fun a => ⟨a, (l a).entry⟩)
    (fun a => (entries a).elim fun r hr => ⟨⟨a, r⟩, .member hr⟩)
  exact ⟨sim, .inl rank, .first related⟩

private theorem bind_congr {A B : Type} {p q : Lowered A} {k l : A → Lowered B}
    (seed : p.MutuallySimulates q) (tails : ∀ a, (k a).MutuallySimulates (l a)) :
    (p.bind k).MutuallySimulates (q.bind l) :=
  ⟨bind_simulates seed.1 (fun a => (tails a).1), bind_simulates seed.2 (fun a => (tails a).2)⟩

private theorem insert_return {A B : Type} (p : Lowered A) (k : A → Lowered B) :
    (p.bind k).MutuallySimulates (p.bind fun a => (Lowered.returning a).bind k) := by
  apply bind_congr (mutual_refl p)
  intro a
  exact mutual_symm (compare_returning_bind (fun b => (k b).machine) (fun b => (k b).entry) a)

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C : SCType}

theorem compares_bindOp {f : Instr} {a : LetIter.LocallyNameless.Tm ν Instr n}
    {c : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (ha : HasType Instr Γ β a (instrSrc f))
    (hc : HasType Instr Γ (.snoc β (instrTrg f)) c C) :
    Compares (Deriv.bindOp (f := f) ha hc) := by
  intro γ ρ
  let p := lowerNative ha γ ρ
  let call (v : value (instrSrc f)) : Lowered (value (instrTrg f)) :=
    ⟨_, none, Machine.once (instruction f v)⟩
  let tail (v : value (instrTrg f)) := lowerNative hc γ (ρ, v)
  let opNewest := HasType.op (f := f) (HasType.newest (Γ := Γ) (β := β))
  have inserted :
      (lowerNative (.let₁ (.op (f := f) ha) hc) γ ρ).MutuallySimulates
        (lowerNative (.let₁ (.let₁ ha opNewest) hc) γ ρ) := by
    change ((p.bind call).bind tail).MutuallySimulates
      ((p.bind fun v => (Lowered.returning v).bind call).bind tail)
    exact bind_congr (insert_return p call) (fun v => mutual_refl (tail v))
  exact mutual_trans inserted (equivalent_bindLet ha opNewest hc γ ρ)

theorem compares_bindPair {a : LetIter.LocallyNameless.Tm ν Instr n}
    {c : LetIter.LocallyNameless.Tm ν Instr (n + 2)}
    (ha : HasType Instr Γ β a (product A B))
    (hc : HasType Instr Γ (.snoc (.snoc β A) B) c C) :
    Compares (Deriv.bindPair ha hc) := by
  intro γ ρ
  let p : Lowered (value A × value B) := lowerNative ha γ ρ
  let branch (ab : value A × value B) := lowerNative hc γ ((ρ, ab.1), ab.2)
  let shifted (ab ab' : value A × value B) :=
    lowerNative (hc.underTwoBinders (X := product A B)) γ (((ρ, ab), ab'.1), ab'.2)
  change (p.bind branch).MutuallySimulates (p.bind fun ab => (Lowered.returning ab).bind (shifted ab))
  have h : (fun ab => (Lowered.returning ab).bind (shifted ab)) =
      fun ab => (Lowered.returning ab).bind branch :=
    funext fun ab => congrArg (Lowered.returning ab).bind (funext fun ab' =>
      lowerNative_underTwoBinders (X := product A B) hc γ ρ ab ab'.1 ab'.2)
  exact (congrArg (fun k => (p.bind branch).MutuallySimulates (p.bind k)) h).mpr
    (insert_return p branch)

theorem compares_bindCase {e : LetIter.LocallyNameless.Tm ν Instr n}
    {l r : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e (coprod A B))
    (hl : HasType Instr Γ (.snoc β A) l C)
    (hr : HasType Instr Γ (.snoc β B) r C) :
    Compares (Deriv.bindCase he hl hr) := by
  intro γ ρ
  let p : Lowered (value A ⊕ value B) := lowerNative he γ ρ
  let branch : value A ⊕ value B → Lowered (value C) := fun
    | .inl a => lowerNative hl γ (ρ, a)
    | .inr b => lowerNative hr γ (ρ, b)
  let shifted (e : value A ⊕ value B) : value A ⊕ value B → Lowered (value C) := fun
    | .inl a => lowerNative (hl.underBinder (X := coprod A B)) γ ((ρ, e), a)
    | .inr b => lowerNative (hr.underBinder (X := coprod A B)) γ ((ρ, e), b)
  change (p.bind branch).MutuallySimulates (p.bind fun e => (Lowered.returning e).bind (shifted e))
  have transport (e : value A ⊕ value B) : shifted e = branch := by
    funext result
    cases result with
    | inl a => exact lowerNative_underBinder (X := coprod A B) hl γ ρ e a
    | inr b => exact lowerNative_underBinder (X := coprod A B) hr γ ρ e b
  have h : (fun e => (Lowered.returning e).bind (shifted e)) =
      fun e => (Lowered.returning e).bind branch :=
    funext fun e => congrArg (Lowered.returning e).bind (transport e)
  exact (congrArg (fun k => (p.bind branch).MutuallySimulates (p.bind k)) h).mpr
    (insert_return p branch)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects
