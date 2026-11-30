module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Defs
import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Cleanup

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity

open Silmaril.Isotope
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
open Silmaril.Semantics.Brookes.Divergence

private def bind {A B : Type} {p q : Lowered A} {l r : A → Lowered B}
    (first : Bilateral p q) (next : ∀ a, Bilateral (l a) (r a)) :
    Bilateral (p.bind l) (q.bind r) :=
  first.bindIndexed next

private def mapThen {A B : Type} (p : Lowered A) (f : A → B)
    (next : A → Lowered B) (cleanup : ∀ a, Bilateral (.returning (f a)) (next a)) :
    Bilateral (mapReturn p f) (p.bind next) :=
  (Machine.Bilateral.mapReturn_bindReturning p.machine p.entry f).trans
    (bind (Machine.Bilateral.refl p.machine p.entry) cleanup)

private def returningRefl {A : Type} (a : A) : Bilateral (.returning a) (.returning a) :=
  Machine.Bilateral.refl (Lowered.returning a).machine (Lowered.returning a).entry

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {h b b' : LetParIter.Tm ν Instr (n + 1)}
  {A A' B : SCType}

set_option backward.isDefEq.respectTransparency false in
private def normalizeLeft
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A')
    (pureMap : PureMap dh γ ρ f)
    (weaken : ∀ prior current : value A,
      lower (LetParIter.Typing.underBinder (X := A) dh) γ ((ρ, prior), current) =
        lower dh γ (ρ, current))
    (x : value A) :
    Bilateral (mapReturn (lower db γ (ρ, x)) (Sum.map id f))
      (lower (LetParIter.Typing.uniformityLeft db dh) γ (ρ, x)) := by
  simp only [LetParIter.Typing.uniformityLeft, LetParIter.Typing.newest, lower]
  apply mapThen
  intro result
  cases result with
  | inl b =>
    change Bilateral (.returning (.inl b : value B ⊕ value A'))
      ((Lowered.returning b).bind fun v => .returning (.inl v))
    exact Machine.Bilateral.mapReturn_bindReturning (Lowered.returning b).machine () Sum.inl
  | inr next =>
    change Bilateral (.returning (.inr (f next) : value B ⊕ value A'))
      ((lower (LetParIter.Typing.underBinder (X := A) dh) γ ((ρ, x), next)).bind
        fun v => .returning (.inr v))
    rw [weaken x next]
    have inject := Machine.Bilateral.mapReturn_bindReturning (Lowered.returning (f next)).machine
      () (Sum.inr (α := value B))
    exact inject.trans (bind (pureMap next).symm fun v => returningRefl (Sum.inr (α := value B) v))

theorem normalization_nonempty
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A')
    (pureMap : PureMap dh γ ρ f)
    (weaken : ∀ prior current : value A,
      lower (LetParIter.Typing.underBinder (X := A) dh) γ ((ρ, prior), current) =
        lower dh γ (ρ, current))
    (subst : Substitution dh db' γ ρ f) :
    Nonempty (Normalization da dh db db' γ ρ f) := by
  refine ⟨⟨?_, normalizeLeft dh db γ ρ f pureMap weaken, subst⟩⟩
  change Bilateral (mapReturn (lower da γ ρ) f) ((lower da γ ρ).bind fun a => lower dh γ (ρ, a))
  exact mapThen (lower da γ ρ) f _ fun a => (pureMap a).symm

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
