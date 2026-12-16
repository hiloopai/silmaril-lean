module

public import Silmaril.SSA.SpawnLaws.Translation.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Translation.Lift

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit

theorem collapse_eq (t : STm I Γ l) (hn : maySpawn t = false) (γ : I.env Γ) :
    t.den γ = Sched.lift 𝔸 ((collapse t).den γ) := by
  induction t with
  | lift => rfl
  | spawn => cases hn
  | seq a b ha hb =>
    simp only [maySpawn, Bool.or_eq_false_iff] at hn
    simp only [STm.den, collapse, RTm.den, ha hn.1, hb hn.2, I.sch.lift_bind]
  | par a b k ha hb hk =>
    simp only [maySpawn, Bool.or_eq_false_iff] at hn
    simp only [STm.den, collapse, RTm.den, ha hn.1.1, hb hn.1.2, hk hn.2,
      joinP_lift, I.sch.lift_bind]
  | case v a b ha hb =>
    simp only [maySpawn, Bool.or_eq_false_iff] at hn
    simp only [STm.den, collapse, RTm.den]
    cases I.val v γ with
    | inl x => exact ha hn.1 (γ, x)
    | inr y => exact hb hn.2 (γ, y)
  | iter v a ha =>
    simp only [STm.den, collapse, RTm.den, ha hn, iterS_lift, Tree.bind_ret]

end Silmaril.SSA.SpawnLaws.Proofs
