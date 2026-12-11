module

public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Source
public import Silmaril.Logic.Lem.Recursion.Signed.Targets
public import Silmaril.Logic.Lem.Recursion.Targets.Native.Defs

/-! # Target equations in the original argument order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
open Core
variable {F : Fragment} {a i : Ty 0} {D : TypeModel} (M : Model F)
  (e : Arms F i a a) (r : ∀ δ, e.Rank M δ) {u : Signed.Body F a i}

theorem determines (ok : Corresponds M e u) (δ : TyEnv 0) :
    Native.Determines (.lam u) M δ (table M e r _ .fresh δ) := by
  cases (show (Fin.elim0 : TyEnv 0) = δ from funext fun j => j.elim0)
  exact solves_iff M e r ok

/-- The installed evaluator is the least total group expansion
with its two arguments exchanged. -/
theorem table_eq (ok : Corresponds M e u) :
    table M e r _ .fresh Fin.elim0 = fun y x => e.expand M r _ (.inr (.fn 0)) Fin.elim0 x y := by
  apply Eq.symm; apply (solves_iff M e r ok _).mp
  funext y x
  exact (e.equations M r Fin.elim0 x y).trans (ok (fun y x => e.expand M r _ (.inr (.fn 0)) Fin.elim0 x y) y x).symm

/-- The three target conditions on the original closed equation
identify precisely the new table for these imports. -/
theorem targets_iff (ok : Corresponds M e u) (v : Model (Spine.decl (Signed.type a i))) :
    ClosedTargets (Signed.sides u) (M.sum v) ↔ v = table M e r :=
  (Signed.targets_iff u _).trans (valid_iff M e r ok v)

def RealizedAt (w : Elaboration.World) (s : Elaboration.Scope) (bs : List Source.Binding)
    (after : Elaboration.Frame) : Prop :=
  letI := w.types
  ∃ (b : Source.Binding) (o : Signed.Origin w s b) (v : Model (Spine.decl o.ty)),
    bs = [b] ∧ after = (w.install (o.batch v)).frame ∧
    (∀ δ, Native.Determines (.lam o.body) w.runtime δ (v _ .fresh δ)) ∧
    ClosedTargets (Signed.sides o.body) (w.runtime.sum v)

theorem Declares.realizedAt {s t span ts bs p w after}
    (d : Declares t w s ⟨span, .value (.recursive ts bs)⟩ p after) : RealizedAt w s bs after := by
  obtain ⟨_, b, o, eq, _, _, e, r, ok, out⟩ := d
  let _ := w.types
  exact ⟨b, o, table w.runtime e r, by cases eq; rfl, out, determines _ _ r ok, (targets_iff _ _ r ok _).mpr rfl⟩

end Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
