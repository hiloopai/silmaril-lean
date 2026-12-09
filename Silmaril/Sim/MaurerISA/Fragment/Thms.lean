module

public import Silmaril.Sim.MaurerISA.Fragment.Defs
public import Silmaril.Sim.MaurerISA.Thms
public import Silmaril.Semantics.MaurerUB.Thms
public import Silmaril.Semantics.MaurerWP.Bridge.Thms
public import Silmaril.Machine.Block

/-! Exact boundaries of a fragment and transfer of block proofs to refinements. -/

public section

namespace Silmaril.Sim.MaurerISA.Bridge

open Silmaril.Semantics Silmaril.Machine
variable {α σ ω : Type} (D : Bridge α σ ω) (enabled : α → Bool)

theorem fragment_step_mask :
    (D.fragment enabled).step =
      MaurerWP.mask (MaurerWP.total D.decoded.step) (fun a => enabled a = true) := by
  funext a v
  change (if enabled a then some (D.decoded.step a v) else none) = _
  cases h : enabled a <;> simp [MaurerWP.mask, MaurerWP.restrict, h, MaurerWP.total]

theorem fragment_eq_mask :
    D.fragment enabled = D.indexed.mask (fun a => enabled a = true) :=
  congrArg D.indexed.withStep (D.fragment_step_mask enabled)

theorem fragment_submodel :
    MaurerWP.Submodel (D.fragment enabled).step (MaurerWP.total D.decoded.step) := by
  rw [fragment_step_mask]
  exact MaurerWP.mask_submodel (MaurerWP.total D.decoded.step) (fun a => enabled a = true)

/-- A disabled instruction yields UB even in a suffix after a stop. -/
theorem fragment_run_iff (w : List α) (v t : Memory σ ω) :
    (D.fragment enabled).run w v = some t ↔
      D.decoded.run w v = t ∧ ∀ a ∈ w, enabled a = true := by
  rw [MaurerUB.Machine.run, fragment_step_mask]
  exact (MaurerWP.run_mask (MaurerWP.total D.decoded.step) _ w v t).trans
    (and_congr_left fun _ => by rw [MaurerWP.run_machine D.decoded w v]; exact ⟨Option.some.inj, congrArg some⟩)

/-- Every defined result survives in the larger, unmasked ISA. -/
theorem decoded_of_fragment {w : List α} {v t : Memory σ ω}
    (r : (D.fragment enabled).run w v = some t) : D.decoded.run w v = t :=
  Option.some.inj ((MaurerWP.run_machine D.decoded w v).symm.trans
    ((D.fragment_submodel enabled).run r))

/-- A step correspondence with an embedded register fragment suffices for
arbitrary instruction blocks in the partial machine. -/
theorem fragment_block {ι τ : Type} (embed : ι → α) (f : ι → τ → τ) (init : τ → Memory σ ω)
    (h : ∀ i s, (D.fragment enabled).step (embed i) (init s) = some (init (f i s)))
    (w : List ι) (s : τ) :
    (D.fragment enabled).run (w.map embed) (init s) = some (init (Block.run f w s)) := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => exact (MaurerWP.run_cons_some ..).mpr ⟨_, h i s, ih _⟩

end Silmaril.Sim.MaurerISA.Bridge
