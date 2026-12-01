module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Defs

/-! # Two independent pure tests in either order, with spine leaves

- `Spine.rename` reads a spine over a renamed context. Each argument is
  renamed, and the renaming is lifted across every reply.
  `Spine.finalRen` is the induced renaming of the final contexts.
- `SpineLeaf.rename` renames a spine leaf.
- `swapRen` swaps the two newest slots.
- `twoTests k₁ k₂` is the shared control tree that tests `k₁` and then
  `k₂` on both branches. Both keys are over the root context.
- `swapFill` turns spine leaves for `twoTests k₂ k₁` into spine leaves for
  `twoTests k₁ k₂` by swapping their two payload slots.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

namespace Spine

/-- A spine over a renamed context. -/
def rename : {n m : Nat} → {Δ : BoundCtx (Ty α) n} → {Δ' : BoundCtx (Ty α) m} →
    BoundCtx.Renaming Δ Δ' → Spine Φ Δ → Spine Φ Δ'
  | _, _, _, _, _, .done => .done
  | _, _, _, _, W, .step g a rest => .step g (a.rename W) (rest.rename (W.up _))

/-- The induced renaming of the final contexts. -/
def finalRen : {n m : Nat} → {Δ : BoundCtx (Ty α) n} → {Δ' : BoundCtx (Ty α) m} →
    (W : BoundCtx.Renaming Δ Δ') → (sp : Spine Φ Δ) →
      BoundCtx.Renaming sp.finalCtx (sp.rename W).finalCtx
  | _, _, _, _, W, .done => W
  | _, _, _, _, W, .step _ _ rest => rest.finalRen (W.up _)

end Spine

/-- A spine leaf over a renamed context. -/
noncomputable def SpineLeaf.rename {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    {C : Ty α} (W : BoundCtx.Renaming Γ Γ') (L : SpineLeaf Φ Γ C) : SpineLeaf Φ Γ' C :=
  ⟨L.sp.rename W, L.body.rename (L.sp.finalRen W).toFun,
    Classical.choice (Derivation.ofHasType (L.deriv.toHasType.rename (L.sp.finalRen W)))⟩

/-- Swap the two newest slots. -/
def swapRen {n : Nat} (Γ : BoundCtx (Ty α) n) (X Y : Ty α) :
    BoundCtx.Renaming ((Γ.snoc X).snoc Y) ((Γ.snoc Y).snoc X) :=
  ⟨Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ)), by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl⟩

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- Test `k₁`, then `k₂` on both branches. -/
def twoTests (k₁ k₂ : Query Φ Δ) {A₁ B₁ A₂ B₂ : Ty α}
    (h₁ : instrTrg (τ := Ty α) k₁.op = .coprod A₁ B₁)
    (h₂ : instrTrg (τ := Ty α) k₂.op = .coprod A₂ B₂) : ControlTree Φ Δ :=
  .node k₁.op k₁.arg h₁
    (.node k₂.op (k₂.arg.rename (BoundCtx.Renaming.succ Δ A₁)) h₂ .leaf .leaf)
    (.node k₂.op (k₂.arg.rename (BoundCtx.Renaming.succ Δ B₁)) h₂ .leaf .leaf)

/-- Spine leaves of the opposite order, with their payload slots swapped. -/
noncomputable def swapFill (k₁ k₂ : Query Φ Δ) {A₁ B₁ A₂ B₂ : Ty α}
    (h₁ : instrTrg (τ := Ty α) k₁.op = .coprod A₁ B₁)
    (h₂ : instrTrg (τ := Ty α) k₂.op = .coprod A₂ B₂) {C : Ty α}
    (G : (twoTests k₂ k₁ h₂ h₁).SpineFill C) : (twoTests k₁ k₂ h₁ h₂).SpineFill C :=
  ((G.1.1.rename (swapRen Δ A₂ A₁), G.2.1.rename (swapRen Δ B₂ A₁)),
    (G.1.2.rename (swapRen Δ A₂ B₁), G.2.2.rename (swapRen Δ B₂ B₁)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
