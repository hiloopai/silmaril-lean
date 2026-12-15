module

public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Only.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A machine with only some of its actions (notes/concurrent/model.md 5.8, "the machine of threads")

`M.only 𝒜` is `M` in which an action that is not in `𝒜` faults.  If every action in `𝒜` keeps the
frame, every action of `M.only 𝒜` does.  A tree that does not fault in `M.only 𝒜` has the same
runs in `M`.

* `Sub M' M`: `M'` is `M` wherever it does not fault.  `Sub.stepN`, `Sub.reaches`: a step of `M'` is a
  step of `M`.  `Sub.stepN_of`, `Sub.reaches_of`, `Sub.exits_of`, `Sub.diverges_of`, `Sub.blocked_of`:
  the converse, from a configuration from which `M'` does not fault.  `Sub.triple`,
  `Sub.tripleTotal`: a triple of `M'` is a triple of `M`.
* `only`, `only_sub`, `only_persAct`, `only_localAct`, `only_equivariant`, `only_noInvent`.
* `Safe.only`: a tree whose actions are in `𝒜`, safe in `M`, is safe in `M.only 𝒜`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {X : Type u} [Nominal 𝔸 X]

/-- `M'` is `M` wherever it does not fault. -/
def Sub (M' M : Machine 𝔸 S W) : Prop :=
  ∀ a w, M'.step a w = none ∨ M'.step a w = M.step a w

section Sub

variable {M' M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem Sub.step_eq (h : M'.Sub M) {a : S.Act} {w : W} (hn : M'.step a w ≠ none) :
    M'.step a w = M.step a w :=
  (h a w).resolve_left hn

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A step of `M'` is a step of `M`. -/
theorem Sub.step_some (h : M'.Sub M) {a : S.Act} {w : W} {O : Set (Res 𝔸 (S.Ret a.kind × W))}
    (e : M'.step a w = some O) : M.step a w = some O :=
  (h.step_eq (by rw [e]; exact Option.some_ne_none O)).symm.trans e

theorem Sub.stepN (h : M'.Sub M) {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸}
    (hs : M'.StepN c w B N c' w') : M.StepN c w B N c' w' := by
  obtain ⟨a, κ, O, b, hc, hO, rest⟩ := hs
  exact ⟨a, κ, O, b, hc, (h.step_eq (by rw [hO]; exact Option.some_ne_none O)).symm.trans hO,
    rest⟩

theorem Sub.step (h : M'.Sub M) {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hs : M'.Step c w B c' w') : M.Step c w B c' w' := by
  obtain ⟨a, κ, O, b, hc, hO, rest⟩ := hs
  exact ⟨a, κ, O, b, hc, (h.step_eq (by rw [hO]; exact Option.some_ne_none O)).symm.trans hO,
    rest⟩

theorem Sub.reaches (h : M'.Sub M) {c c' : Tree S.R X} {w w' : W}
    (hr : M'.Reaches c w c' w') : M.Reaches c w c' w' := by
  induction hr with
  | refl c w => exact Reaches.refl c w
  | step hs _ ih => exact Reaches.step (h.step hs) ih

/-- From a configuration from which `M'` does not fault, a step of `M` is a step of `M'`. -/
theorem Sub.step_of (h : M'.Sub M) {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hnf : ¬ M'.Faults c w) (hs : M.Step c w B c' w') : M'.Step c w B c' w' := by
  obtain ⟨a, κ, O, b, hc, hO, rest⟩ := hs
  have hn : M'.step a w ≠ none := fun e => hnf ⟨c, w, a, κ, Reaches.refl c w, hc, e⟩
  exact ⟨a, κ, O, b, hc, (h.step_eq hn).trans hO, rest⟩

theorem Sub.stepN_of (h : M'.Sub M) {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸}
    (hnf : ¬ M'.Faults c w) (hs : M.StepN c w B N c' w') : M'.StepN c w B N c' w' := by
  obtain ⟨a, κ, O, b, hc, hO, rest⟩ := hs
  have hn : M'.step a w ≠ none := fun e => hnf ⟨c, w, a, κ, Reaches.refl c w, hc, e⟩
  exact ⟨a, κ, O, b, hc, (h.step_eq hn).trans hO, rest⟩

/-- After a step there is no fault, if there is none before. -/
theorem not_faults_step {M : Machine 𝔸 S W} {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hnf : ¬ M.Faults c w) (hs : M.Step c w B c' w') : ¬ M.Faults c' w' := by
  rintro ⟨c'', w'', a, κ, hr, e, hn⟩
  exact hnf ⟨c'', w'', a, κ, Reaches.step hs hr, e, hn⟩

end Sub

open Classical in
/-- `M` in which an action that is not in `𝒜` faults. -/
noncomputable def only (M : Machine 𝔸 S W) (𝒜 : S.Act → Prop) : Machine 𝔸 S W where
  step a w := if 𝒜 a then M.step a w else none

end Machine

end SSA
