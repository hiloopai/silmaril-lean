module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefix.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefix

/-! # Shape requests under a shared mixed prefix

`prefix_shape_iff` compares two programs that share a mixed prefix `P` of
pinned pure case tests and effectful requests (`MixedPrefix`), and below it
each send an effectful request `r ← g(a)` and dispatch on the reply's outer
shape (`Shape.disp`), continuing at every reply shape `s` with a control tree
over the shape's fresh atom slots. The requests may differ: equal operator
and argument are recovered from validity, not assumed. A reply type without
shapes (it contains an unavoidable `empty`) leaves both dispatches equal,
while the request itself stays observable.

The proof (`MixedPrefixProofs.prefix_shape_iff`):
- **Descent through the prefix** (`PCtx.desc`): closed-program runs give
  equal runs at the request, at every separated environment and admissible
  choice compatible with the prefix's pins.
- **One head**: the two pending requests are aligned in one compatible
  choice.
- **Shape by shape** (`ClosureProofs.shape_step`): the dispatch branches are
  exchanged one shape at a time, each under the closure step `PCtx.shapeS`,
  which records the chosen shape, keeps every other branch as it currently
  stands, and extends the prefix's pins past the shape's fresh atoms. Its
  congruence is the dispatch congruence; its descent cancels the request at
  the shape's value and reifies the dispatch there (`disp_reify`); its
  reading carries every pin into the chosen branch through the request and
  the dispatch by substitution naturality (`disp_bsubst`), so a re-test of a
  pinned key inside the branch is pruned natively under the prefix.
- **Per shape** the two trees are compared by `ClosureProofs.main` under the
  extended closure, so later cases, requests, pair and sum requests and
  further pins inside a branch are covered as for `ctl_iff`.

Restrictions: the shape request is the last step of the shared prefix (the
public prefix has no shape step of its own, so an earlier shape request with
retained branches is not part of `MixedPrefix`, although the proof closure
`PCtx.shapeS` supports it); below it, each shape's continuation is a control
tree (symbolic keys and arguments, return leaves, no `abort`); both programs
share the prefix syntactically. Independently given programs with shape
requests anywhere are compared by `tree_iff` (`ShapeTree.Thms`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Completeness for a shape request under a shared mixed prefix.** -/
theorem prefix_shape_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (P : MixedPrefix Φ Δ C Γ) (hP : P.OK pe) (hF : P.Fresh) (g g' : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) (a' : Symbol Γ (instrSrc (τ := Ty α) g'))
    (hg : ¬ IsPure pe g) (hg' : ¬ IsPure pe g')
    (T₁ : (s : Shape (instrTrg (τ := Ty α) g)) → ControlTree Φ (s.extend Γ).2)
    (T₂ : (s : Shape (instrTrg (τ := Ty α) g')) → ControlTree Φ (s.extend Γ).2)
    (F₁ : ∀ s, (T₁ s).Fill C) (F₂ : ∀ s, (T₂ s).Fill C)
    (o₁ : ∀ s, (T₁ s).OpsOK pe) (o₂ : ∀ s, (T₂ s).OpsOK pe)
    (r₁ : ∀ s, (T₁ s).RetOK pe (F₁ s)) (r₂ : ∀ s, (T₂ s).RetOK pe (F₂ s))
    (d₁ : Derivation Φ Γ₀ Γ (.let₁ (.op g a.term) (Shape.disp _ Γ (fun s => (T₁ s).term (F₁ s)))) C)
    (d₂ : Derivation Φ Γ₀ Γ (.let₁ (.op g' a'.term) (Shape.disp _ Γ (fun s => (T₂ s).term (F₂ s)))) C) :
    AbortEquiv pe Γ₀ Δ (P.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (fun s => (T₁ s).term (F₁ s)))))
        (P.fill (.let₁ (.op g' a'.term) (Shape.disp _ Γ (fun s => (T₂ s).term (F₂ s))))) C ↔
      ValidAt pe (P.fillD d₁) (P.fillD d₂) :=
  MixedPrefixProofs.prefix_shape_iff hps P hP hF g g' a a' hg hg' T₁ T₂ F₁ F₂ o₁ o₂ r₁ r₂ d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
