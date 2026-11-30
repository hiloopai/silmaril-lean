module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Defs
import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Lift

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

namespace Lowered.MutuallySimulates

variable {A : Type} {p q r : Lowered A}

theorem refl (p : Lowered A) : p.MutuallySimulates p :=
  ⟨⟨Machine.WeakSimulation.refl p.machine, PUnit.unit, rfl⟩,
    ⟨Machine.WeakSimulation.refl p.machine, PUnit.unit, rfl⟩⟩

theorem of_eq (h : p = q) : p.MutuallySimulates q :=
  h ▸ refl p

theorem symm (h : p.MutuallySimulates q) : q.MutuallySimulates p :=
  ⟨h.2, h.1⟩

theorem trans (h : p.MutuallySimulates q) (k : q.MutuallySimulates r) : p.MutuallySimulates r := by
  obtain ⟨⟨f, i, hf⟩, ⟨g, j, hg⟩⟩ := h
  obtain ⟨⟨f', i', hf'⟩, ⟨g', j', hg'⟩⟩ := k
  exact ⟨⟨f.trans f', (i', i), q.entry, hf, hf'⟩, ⟨g'.trans g, (j, j'), q.entry, hg', hg⟩⟩

/-- Both inclusions on completed open words, literal productive prefix
families, and silent divergence follow from the entry witnesses. -/
theorem observations (h : p.MutuallySimulates q) :
    (p.machine.ObservationsLE p.entry q.machine q.entry) ∧
      (q.machine.ObservationsLE q.entry p.machine p.entry) := by
  obtain ⟨⟨f, _, hf⟩, ⟨g, _, hg⟩⟩ := h
  exact ⟨f.observationsLE hf, g.observationsLE hg⟩

theorem bind {B : Type} {left right : A → Lowered B} (h : p.MutuallySimulates q)
    (entries : ∀ a, (left a).MutuallySimulates (right a)) :
    (p.bind left).MutuallySimulates (q.bind right) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.bind h entries

theorem parallel {B : Type} {left right : Lowered B} (h : p.MutuallySimulates q)
    (k : left.MutuallySimulates right) : (p.parallel left).MutuallySimulates (q.parallel right) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.parallel h k

theorem iterateMachines {B : Type} {left right : A → Lowered (B ⊕ A)}
    (h : p.MutuallySimulates q) (entries : ∀ a, (left a).MutuallySimulates (right a)) :
    (p.iterateMachines left).MutuallySimulates (q.iterateMachines right) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.iterateMachines h entries

end Lowered.MutuallySimulates

namespace LoweringCongruent

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {t t' t'' : LetParIter.Tm ν Instr n} {A : SCType}
  {d : Parallel.Derivation Instr Γ β t A} {e : Parallel.Derivation Instr Γ β t' A}
  {f : Parallel.Derivation Instr Γ β t'' A}

theorem refl (d : Parallel.Derivation Instr Γ β t A) : LoweringCongruent d d :=
  fun γ ρ => Lowered.MutuallySimulates.refl (lower d γ ρ)

theorem symm (h : LoweringCongruent d e) : LoweringCongruent e d :=
  fun γ ρ => (h γ ρ).symm

theorem trans (h : LoweringCongruent d e) (k : LoweringCongruent e f) : LoweringCongruent d f :=
  fun γ ρ => (h γ ρ).trans (k γ ρ)

theorem observations (h : LoweringCongruent d e) (γ : CtxDen Γ) (ρ : BoundDen β) :
    ((lower d γ ρ).machine.ObservationsLE (lower d γ ρ).entry
      (lower e γ ρ).machine (lower e γ ρ).entry) ∧
    ((lower e γ ρ).machine.ObservationsLE (lower e γ ρ).entry
      (lower d γ ρ).machine (lower d γ ρ).entry) :=
  (h γ ρ).observations

section Constructors

variable {B C : SCType}
  {u u' : LetParIter.Tm ν Instr n} {v v' : LetParIter.Tm ν Instr (n + 1)}
  {w w' : LetParIter.Tm ν Instr (n + 2)}

theorem op {instr : Instr}
    {a : Parallel.Derivation Instr Γ β t (instrSrc instr)}
    {a' : Parallel.Derivation Instr Γ β t' (instrSrc instr)} (h : LoweringCongruent a a') :
    LoweringCongruent (.op (f := instr) a) (.op (f := instr) a') :=
  fun γ ρ => (h γ ρ).bind fun val =>
    Lowered.MutuallySimulates.refl ⟨_, none, Machine.once (instruction instr val)⟩

theorem let₁ {body : Parallel.Derivation Instr Γ (.snoc β A) v B}
    {body' : Parallel.Derivation Instr Γ (.snoc β A) v' B}
    (h : LoweringCongruent d e) (k : LoweringCongruent body body') :
    LoweringCongruent (.let₁ d body) (.let₁ e body') :=
  fun γ ρ => (h γ ρ).bind fun a => k γ (ρ, a)

theorem pair {right : Parallel.Derivation Instr Γ β u B}
    {right' : Parallel.Derivation Instr Γ β u' B}
    (h : LoweringCongruent d e) (k : LoweringCongruent right right') :
    LoweringCongruent (.pair d right) (.pair e right') :=
  fun γ ρ => (h γ ρ).bind fun a => (k γ ρ).bind fun b =>
    Lowered.MutuallySimulates.refl (.returning (a, b))

theorem let₂ {pair : Parallel.Derivation Instr Γ β t (product A B)}
    {pair' : Parallel.Derivation Instr Γ β t' (product A B)}
    {body : Parallel.Derivation Instr Γ (.snoc (.snoc β A) B) w C}
    {body' : Parallel.Derivation Instr Γ (.snoc (.snoc β A) B) w' C}
    (h : LoweringCongruent pair pair') (k : LoweringCongruent body body') :
    LoweringCongruent (.let₂ pair body) (.let₂ pair' body') :=
  fun γ ρ => (h γ ρ).bind fun ab => k γ ((ρ, ab.1), ab.2)

theorem inl {permit : Parallel.Tier.HasCase .iter} (h : LoweringCongruent d e) :
    LoweringCongruent (.inl (h := permit) (B := B) d) (.inl (h := permit) (B := B) e) :=
  fun γ ρ => (h γ ρ).bind fun a =>
    Lowered.MutuallySimulates.refl (.returning (Sum.inl a : value A ⊕ value B))

theorem inr {permit : Parallel.Tier.HasCase .iter} (h : LoweringCongruent d e) :
    LoweringCongruent (.inr (h := permit) (A := B) d) (.inr (h := permit) (A := B) e) :=
  fun γ ρ => (h γ ρ).bind fun a =>
    Lowered.MutuallySimulates.refl (.returning (Sum.inr a : value B ⊕ value A))

theorem case {permit : Parallel.Tier.HasCase .iter}
    {scrutinee : Parallel.Derivation Instr Γ β t (Parallel.CaseTypes.sum permit A B)}
    {scrutinee' : Parallel.Derivation Instr Γ β t' (Parallel.CaseTypes.sum permit A B)}
    {left : Parallel.Derivation Instr Γ (.snoc β A) v C}
    {left' : Parallel.Derivation Instr Γ (.snoc β A) v' C}
    {s s' : LetParIter.Tm ν Instr (n + 1)}
    {right : Parallel.Derivation Instr Γ (.snoc β B) s C}
    {right' : Parallel.Derivation Instr Γ (.snoc β B) s' C}
    (h : LoweringCongruent scrutinee scrutinee')
    (l : LoweringCongruent left left') (r : LoweringCongruent right right') :
    LoweringCongruent (.case scrutinee left right) (.case scrutinee' left' right') :=
  fun γ ρ => (h γ ρ).bind fun
    | .inl a => l γ (ρ, a)
    | .inr b => r γ (ρ, b)

theorem abort {permit : Parallel.Tier.HasCase .iter}
    {a : Parallel.Derivation Instr Γ β t (Parallel.CaseTypes.zero permit)}
    {a' : Parallel.Derivation Instr Γ β t' (Parallel.CaseTypes.zero permit)}
    (h : LoweringCongruent a a') :
    LoweringCongruent (.abort (C := B) a) (.abort (C := B) a') :=
  fun γ ρ => (h γ ρ).bind fun impossible => nomatch (impossible : Empty)

theorem iter {permit : Parallel.Tier.HasIter .iter}
    {body : Parallel.Derivation Instr Γ (.snoc β A) v
      (Parallel.CaseTypes.sum (Parallel.Tier.iterHasCase permit) B A)}
    {body' : Parallel.Derivation Instr Γ (.snoc β A) v'
      (Parallel.CaseTypes.sum (Parallel.Tier.iterHasCase permit) B A)}
    (h : LoweringCongruent d e) (k : LoweringCongruent body body') :
    LoweringCongruent (.iter (h := permit) d body) (.iter (h := permit) e body') :=
  fun γ ρ => (h γ ρ).iterateMachines fun a => k γ (ρ, a)

theorem par {right : Parallel.Derivation Instr Γ β u B}
    {right' : Parallel.Derivation Instr Γ β u' B}
    (h : LoweringCongruent d e) (k : LoweringCongruent right right') :
    LoweringCongruent (.par d right) (.par e right') :=
  fun γ ρ => (h γ ρ).parallel (k γ ρ)

end Constructors

end LoweringCongruent

end Silmaril.Isotope.BrookesLetParIter.Divergence
