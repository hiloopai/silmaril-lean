module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Defs
import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Valid

/-!
# Completeness for arbitrary nested pure flowcharts

New proofs for Neel Krishnaswami's pinned sequential calculus.
Every derivation in the conclusion of a completeness theorem carries
a control-rule certificate. Exits have unrestricted assertions.
-/

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested

open _root_.SSA Ref AssertionCompleteness
open Pointers (unrestricted)
open PureLoop (Control)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
    {r s : RTm I Γ l .reg} {P : Assn I Γ} {sg : Specs I} {e : EffAlg I}

theorem realize_pure (I : Model N S W) {t : LTm S Γ l p} (h : Partial.Pure t) :
    Pure (realize I t) := Proofs.realize_pure t h

/-- A pure region either silently returns or silently diverges. -/
theorem leaf (hr : Pure r) (γ : I.env Γ) : Partial.Leaf (r.den γ) := Proofs.leaves hr γ

theorem leaf_lab {t : RTm I Γ l (.lab k)} (ht : Pure t) (γ : I.env Γ) (x : I.lab k) :
    Partial.Leaf (t.den γ x) := Proofs.leaves ht γ x

/-- Derive partial typing from the exit assertions on actual returns.
The jumps in the exit record have identity effects. -/
theorem typed_reg (E : PureEffects e) (hr : Pure r) (L : LTyR I Γ l)
    (h : ∀ γ w, w ∈ P.sat γ → ∀ y, r.den γ = Tree.ret y → w ∈ L.at γ y) :
    Der sg e (.reg .part (L.set .one) r P e.one) :=
  Proofs.typed_reg E hr (Proofs.one_set L) (by simpa only [LTyR.at_set] using h)

theorem typed_lab (E : PureEffects e) {t : RTm I Γ l (.lab k)} (ht : Pure t)
    (L : LTyR I Γ l) (M : LTyR I Γ k)
    (h : ∀ γ x w, w ∈ M.at γ x → ∀ y, t.den γ x = Tree.ret y → w ∈ L.at γ y) :
    Der sg e (.lab .part (L.set .one) t (M.set .one)) :=
  Proofs.typed_lab E ht (Proofs.one_set L) (Proofs.one_set M) (by simpa only [LTyR.at_set] using h)

/-- No laws of the step relation or effects are needed for this equivalence. -/
theorem valid_iff (hr : Pure r) (hs : Pure s) :
    EqReg (unrestricted I Γ l) r s P ↔ ∀ γ, (P.sat γ).Nonempty → r.den γ = s.den γ :=
  Proofs.valid_iff hr hs

/-- Pointwise equality on the assertion's domain suffices. -/
theorem of_den_eq (E : PureEffects e) (hr : Pure r) (hs : Pure s)
    (h : ∀ γ, (P.sat γ).Nonempty → r.den γ = s.den γ) :
    Control sg e (unrestricted I Γ l) r s P := Proofs.derive E hr hs h

/-- Fixed-model completeness at any input assertion and unrestricted exits. -/
theorem complete (E : PureEffects e) (hr : Pure r) (hs : Pure s)
    (h : EqReg (unrestricted I Γ l) r s P) : Control sg e (unrestricted I Γ l) r s P :=
  of_den_eq E hr hs ((valid_iff hr hs).mp h)

/-- Completeness for pure label terms with any record of input assertions. -/
theorem complete_lab (E : PureEffects e) {t u : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (ht : Pure t) (hu : Pure u) (h : EqLab (unrestricted I Γ l) t u M) :
    ∃ d : Der sg e (.eqLab (unrestricted I Γ l) t u M), ControlEq d :=
  Proofs.complete_lab E ht hu h

/-- Use exactly the additional hypotheses of the pinned soundness theorem
for the converse. -/
theorem control_iff (E : PureEffects e) (hr : Pure r) (hs : Pure s)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hsp : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (hax : ∀ {Δ : Ctx S} {j : S.LTy} (L : LTyR I Δ j) (t u : RTm I Δ j .reg) (Q : Assn I Δ),
      sg.ax L t u Q → EqReg L t u Q) :
    Control sg e (unrestricted I Γ l) r s P ↔ EqReg (unrestricted I Γ l) r s P :=
  ⟨fun ⟨d, _⟩ => Der.sound hE hI hW1 hW2 hsp hax d, complete E hr hs⟩

/-- The real syntax may contain unreachable instructions of any arity. -/
theorem silent_complete (E : PureEffects e) {a b : Reg S Γ l}
    (h : EqReg (unrestricted I Γ l) (realize I a) (realize I b) P)
    (ha : ∀ γ, (P.sat γ).Nonempty → Partial.Leaf ((realize I a).den γ))
    (hb : ∀ γ, (P.sat γ).Nonempty → Partial.Leaf ((realize I b).den γ)) :
    Control sg e (unrestricted I Γ l) (realize I a) (realize I b) P :=
  Proofs.silent_complete E h ha hb

/-- The pure side of the earlier reduction, with arbitrary nested fixes. -/
theorem pureC3At (i : Interpretation S) (sp : Specs i.model) {eff : EffAlg i.model}
    (E : PureEffects eff) : Partial.PureC3At Γ l i sp eff :=
  fun _ _ hr hs h => complete E (realize_pure _ hr) (realize_pure _ hs) (h i)

/-- All partial interpretations, unrestricted assertions, unit actions,
and region axioms disabled. The effect hypothesis concerns only the
interpretation where the derivation is requested. -/
theorem C3 (i : Interpretation S) (sp : Specs i.model) {eff : EffAlg i.model}
    (E : PureEffects eff) : (Partial.language S).C3 i sp eff :=
  (Partial.C3_iff_pure i sp eff).mpr (fun _ _ => pureC3At i sp E)

end Silmaril.SSA.AssertionFlowcharts.Nested
