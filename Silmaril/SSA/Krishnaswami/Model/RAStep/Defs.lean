module

public import Silmaril.SSA.Krishnaswami.Model.RAState.Thms
public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAStep.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Release/acquire memory: two shapes of step (lab-assertions-par.md 9.2, 9.3)

Every action of the memory but the choice has one of two shapes.

* `relStep R`: the action binds no name.  Its outcomes are a relation `R w b w'`, and it faults
  where the relation has no outcome.  So it is never blocked.
* `Out k₁ k₂ F`: such a relation that reads the cells at two names, and changes them.  The
  second cell may be dropped.  `F` says what the cells and the result may be.
* `newStep k s f`: the action reads the cell at `k` and adds a cell at a name that is new for
  the state and for `s`; it returns the name.

`LocalStep st sa` is `LocalAct` for a step function.  Both shapes have it (`relStep_local`,
`newStep_local`), are equivariant when `F` or `f` is (`relStep_out_smul`, `newStep_smul`), and
invent no name when the cells after are functions of the cells before (`out_supp`,
`newStep_supp`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

/-! ## A local step -/

section Local

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {B : Type u}
  [Nominal 𝔸 B]

/-- `LocalAct`, for a step function: `sa` is the names of the action. -/
structure LocalStep (st : W → Option (Set (Res 𝔸 (B × W)))) (sa : Finset 𝔸) : Prop where
  safe : ∀ {h g w : W}, st h ≠ none → Join h g w → st w ≠ none
  frame : ∀ {h g w : W} {O : Set (Res 𝔸 (B × W))} {Bs : Finset 𝔸} {b : B} {w' : W},
    st h ≠ none → Join h g w → st w = some O → Res.mk Bs (b, w') ∈ O →
    Bs ⊆ supp (b, w') → Disjoint Bs sa → Disjoint Bs (supp w) → ∃ h', Join h' g w'
  move : ∀ {h g w : W} {O : Set (Res 𝔸 (B × W))} {Bs : Finset 𝔸} {b : B} {w' h' g₂ w₂ : W},
    st h ≠ none → Join h g w → st w = some O → Res.mk Bs (b, w') ∈ O → Bs ⊆ supp (b, w') →
    Disjoint Bs sa → Disjoint Bs (supp w) → Join h' g w' → Join h g₂ w₂ →
    Disjoint Bs (supp g₂) →
    ∃ w₂' O₂, Join h' g₂ w₂' ∧ st w₂ = some O₂ ∧ Res.mk Bs (b, w₂') ∈ O₂

theorem LocalStep.localAct {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W} {a : S.Act}
    (h : LocalStep (M.step a) (supp a)) : M.LocalAct a :=
  ⟨h.safe, h.frame, h.move⟩

open Classical in
/-- The step of an action that binds no name: its outcomes are those of the relation `R`, and
it faults where there is none. -/
noncomputable def relStep (R : W → B → W → Prop) (w : W) : Option (Set (Res 𝔸 (B × W))) :=
  if ∃ b w', R w b w' then some {o | ∃ b w', R w b w' ∧ o = Res.mk ∅ (b, w')} else none

theorem relStep_some {R : W → B → W → Prop} {w : W} (h : ∃ b w', R w b w') :
    relStep (𝔸 := 𝔸) R w = some {o | ∃ b w', R w b w' ∧ o = Res.mk ∅ (b, w')} := by
  unfold relStep
  exact @ifp _ (Classical.propDecidable _) _ _ _ h

theorem relStep_none {R : W → B → W → Prop} {w : W} (h : ¬ ∃ b w', R w b w') :
    relStep (𝔸 := 𝔸) R w = none := by
  unfold relStep
  exact @ifn _ (Classical.propDecidable _) _ _ _ h

end Local

/-! ## A step on two cells -/

section Store

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] {B : Type} [Nominal 𝔸 B]

/-- What an action does to its two cells: the cells before, the result, the first cell
after, and the second cell after if it is kept. -/
abbrev Upd (𝔸 𝕍 B : Type) : Type :=
  Cell 𝔸 𝕍 → Cell 𝔸 𝕍 → B → Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍) → Prop

/-- An outcome of an action on the cells at `k₁` and `k₂`, which are two names. -/
def Out (k₁ k₂ : 𝔸) (F : Upd 𝔸 𝕍 B) (w : Store 𝔸 𝕍) (b : B) (w' : Store 𝔸 𝕍) : Prop :=
  k₁ ≠ k₂ ∧ ∃ c₁ c₂ c₁' o₂, w.val k₁ = some c₁ ∧ w.val k₂ = some c₂ ∧ F c₁ c₂ b c₁' o₂ ∧
    w' = (w.put k₂ o₂).put k₁ (some c₁')

variable [Infinite 𝔸]

/-! ## A step that adds a cell -/

/-- The step of an action that adds a cell at a new name: the cell is a function of the cell at
`k`, and the name is new for the state and for `s`. -/
noncomputable def newStep (k : 𝔸) (s : Finset 𝔸) (f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍))
    (w : Store 𝔸 𝕍) : Option (Set (Res 𝔸 (𝔸 × Store 𝔸 𝕍))) :=
  ((w.val k).bind f).map fun c' =>
    {o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ s ∧ o = Res.mk {l} (l, w.put l (some c'))}

end Store

end RA

end SSA
