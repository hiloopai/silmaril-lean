module

public import Silmaril.Proofs.SSA.RestrictiveExits.RefillOuter.Laws
import all Silmaril.Proofs.SSA.RestrictiveExits.Refill.Separate

/-! # The response tests need a law that can introduce a fresh thread or lock -/

public section
namespace SSA.HavocIndependence.Arguments

open Ref SSA.Std HavocDerivations Silmaril.SSA.RestrictiveExits.Outer
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {A : Law → Prop} {p : Placement}
  {n : Size} {a : Instruction} {L : LTyR (thr 𝔸).parts Γ (.arr (sig.etrg a.code))}
local notation "S" => Der (specs 𝔸) (eff 𝔸) (ax 𝔸)

theorem separate (h : p = .before ∨ (p = .both ∧ n = .two)) :
    ¬ S withoutCreation (.eqReg true L (program n a p) (program n a .after) (entry n a)) := by
  intro d
  obtain ⟨b⟩ := HeapTest.Refill.Scene.exists_scene (𝔸 := 𝔸)
  have e := (HeapTest.Refill.Outer.sound d b.env HeapTest.Refill.Scene.box rfl _ (b.here n a)).2
  obtain ⟨t, u, v⟩ := b.late n a
  unfold HeapTest.Refill.Reaches at u
  rw [← e] at u
  exact v (b.early n a p h u)

theorem needs (h : p = .before ∨ (p = .both ∧ n = .two))
    (d : S A (.eqReg true L (program n a p) (program n a .after) (entry n a))) :
    A .forkJoin ∨ A .forkFirst ∨ A .newlockDestroy := by
  by_contra! e
  apply separate h (d.mono ?_)
  exact fun c hc => ⟨fun i => e.1 (i ▸ hc), fun i => e.2.1 (i ▸ hc), fun i => e.2.2 (i ▸ hc)⟩

end SSA.HavocIndependence.Arguments
