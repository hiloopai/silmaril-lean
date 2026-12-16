module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Ghost.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The RA machine with the ghost step of typed terms (notes/concurrent/ra/logic.md L1)

A typed term denotes a tree over the machine of threads `M₀.withGhostT El`, the machine of the model
with the ghost steps.  This file takes an RA machine over `M₀` to one over `M₀.withGhostT El`, on
the same memories and with the same erasure, lifts and currency (plan.md, risk 1).

A ghost step at a view is run on the erased memory.  It changes neither the memory nor the view, and
it faults exactly where the ghost step of the SC machine faults from the erasure.  The definition
does not name a ghost kind: in `M₀.withGhostT El` the only ghost step that does not fault is
`observe` of a functional family.

* An `Over` makes (W1), (I8) and (I9) true of its SC machine (`Over.sc_w1`, `Over.sc_equivariant`,
  `Over.sc_noInvent`, `Over.sc_localAct`, in `RA/Over.lean`).  So `Over.withGhostT` takes no
  hypothesis.
* `Machine.withGhostT_step_inl`, `Machine.withGhostT_actStep_inl`: at an action of `M₀` the machine
  of threads is `M₀`.
* `Machine.withGhostT_ghost_mem`, `Machine.withGhostT_actStep_ghost`: **a ghost step that does not
  fault leaves the state as it was and makes no name**: every outcome is `ν∅. (b, w)`.  The one case
  analysis on the ghost kind.
* `RAV.ghostOut V m O`: the outcomes `νB. (b, _)` of `O` as `νB. ((b, V), m)`, with `B` away from
  `V` and `m`.  `ghostOut_smul`.
* `Over.stepT`, `Over.machT`: the machine.  At `⟨.inl k, (a, V)⟩` it is the step of `R.MR`; at
  `⟨.inr γ, (𝓟, V)⟩` it is the step of `M₀.withGhostT El` from `R.erase m`, through `ghostOut V m`.
* `Over.mem_ghostOut_iff`, `Over.machT_actStep_ghost`: a ghost step at a view from `m` is
  `ν∅. ((b, V), m)` for a ghost step `ν∅. (b, erase m)` of the SC machine.
  `Machine.withGhostT_observe_mem`, `Over.machT_actStep_observe`: `observe(𝓟)@V` from `m` has the
  outcome `ν∅. ((b, V), m)` exactly if `𝓟` is functional and a part of `erase m` is in `𝓟(b)`.
* `Over.machT_equivariant`, `Over.machT_noInvent`, `Over.machT_localAct`; `Over.machT_act_fault`,
  `machT_act_erase`, `machT_act_lift`, `machT_act_safe`, `machT_act_cur`.
* `Over.withGhostT R El : Over (M₀.withGhostT El) Mem`.
* `RAV.overT 𝔸 : Over (Std.model 𝔸).Mt (Mem 𝔸)`: the standard instance, over the machine of threads
  of the standard model.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Nom.Res

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X Y : Type*} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Private names that do not occur can be dropped. -/
theorem mk_eq_mk_empty {B : Finset 𝔸} {x : X} (h : Disjoint B (supp x)) : mk B x = mk ∅ x :=
  mk_congr fun a ha =>
    ⟨fun hB => (Finset.disjoint_left.1 h hB ha).elim, fun h0 => (Finset.notMem_empty a h0).elim⟩

end Nom.Res

/-! ## The machine of threads at a ghost kind -/

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
/-- At an action of `M₀` the machine of threads is `M₀`. -/
theorem withGhostT_step_inl (k : S₀.Kind) (a : S₀.Arg k) (w : W) :
    (M₀.withGhostTD16 El).step (⟨.inl k, a⟩ : (ghostSig 𝔸 S₀ El W).Act) w = M₀.step ⟨k, a⟩ w :=
  only_step_of (M := M₀.withGhost El) (𝒜 := TStepD16 𝔸 S₀ El W)
    (a := (⟨.inl k, a⟩ : (ghostSig 𝔸 S₀ El W).Act)) trivial w

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem withGhostT_actStep_inl {k : S₀.Kind} {a : S₀.Arg k} {w : W} {B : Finset 𝔸} {b : S₀.Ret k}
    {w' : W} :
    (M₀.withGhostTD16 El).ActStep (⟨.inl k, a⟩ : (ghostSig 𝔸 S₀ El W).Act) w B b w' ↔
      M₀.ActStep ⟨k, a⟩ w B b w' :=
  ⟨fun ⟨O, h1, h2⟩ => ⟨O, (withGhostT_step_inl k a w).symm.trans h1, h2⟩,
    fun ⟨O, h1, h2⟩ => ⟨O, (withGhostT_step_inl k a w).trans h1, h2⟩⟩

end Machine

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The outcomes of a ghost step at a view -/

section GhostOut

variable {W Mem Y : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Y]

/-- The outcomes `νB. (b, _)` of `O`, as outcomes `νB. ((b, V), m)`: the result with the view `V`,
and the memory `m`.  The private names are taken away from `V` and from `m`. -/
def ghostOut (V : RA.View 𝔸) (m : Mem) (O : Set (Res 𝔸 (Y × W))) :
    Set (Res 𝔸 ((Y × RA.View 𝔸) × Mem)) :=
  {o | ∃ (B : Finset 𝔸) (b : Y) (w' : W), Res.mk B (b, w') ∈ O ∧ Disjoint B (supp V) ∧
    Disjoint B (supp m) ∧ o = Res.mk B ((b, V), m)}

end GhostOut

/-! ## The machine -/

namespace Over

variable {S₀ : ActSig.{0}} {Srt : Type} {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)]
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M₀ Mem)

variable (El) in
/-- The step of each action of the machine of threads at a view.  An action of `M₀` is the step of
`R.MR`.  A ghost step is run on the erased memory: its outcomes `νB. (b, _)` are `νB. ((b, V), m)`,
and it faults where the ghost step of the SC machine faults. -/
noncomputable def stepT : (k : (ghostSig 𝔸 S₀ El W).Kind) →
    (ghostSig 𝔸 S₀ El W).Arg k × RA.View 𝔸 → Mem →
      Option (Set (Res 𝔸 (((ghostSig 𝔸 S₀ El W).Ret k × RA.View 𝔸) × Mem)))
  | .inl k, x, m => R.MR.step (⟨k, x⟩ : (S₀.withView 𝔸).Act) m
  | .inr γ, x, m =>
    ((M₀.withGhostTD16 El).step (⟨.inr γ, x.1⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m)).map
      (ghostOut (Y := GKind.Ret 𝔸 El γ) x.2 m)

variable (El) in
/-- The RA machine over the machine of threads. -/
noncomputable def machT : Machine 𝔸 ((ghostSig 𝔸 S₀ El W).withView 𝔸) Mem where
  step a m := R.stepT El a.kind a.arg m

end Over

end RAV

end SSA
