module

public import Silmaril.SSA.SpawnLaws.Loops.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Turn

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
  {J : Set (X × W)} {Q : Set (Y × W)} {body : X → I.T ((Y ⊕ X) × I.Th)}

variable (a : STm I (.unit :: Γ) (.arr .unit))

theorem forever_typed {Sg : Specs I} {𝓔 : EffAlg I} {φ : Fx}
    (h : DerS Sg 𝓔 (.arr .unit .emp φ) a .emp) :
    DerS Sg 𝓔 (.arr .unit .emp Fx.one) (spawnForever a) .emp := by
  let L : LTyR I Γ (.arr .unit) := .arr .unit .emp Fx.one
  let J : Assn I (.unit :: Γ) := .emp
  let K := (L.wk (A := .unit)).prod (.arr .unit (J.ren Ren.wk.lift) Fx.one)
  have jump : DerS Sg 𝓔 K (.lift (.app (.snd .stoup) .unit)) J := by
    apply DerS.lift (m := .part) (ε := 𝓔.one)
    · exact Der.app (Der.snd Der.stoup) .unit (Fx.one_le _)
    · exact fun _ => Acts.ret _ _
  have body := DerS.conseq (P' := J) (DerS.spawn h jump)
    (fun _ h hh => ⟨h, emp, hh, rfl, join_emp h⟩)
  exact DerS.iter (v := .unit) body

theorem forever_bot (γ : I.env Γ) : Sched.close ((spawnForever a).den γ) = ⊥ := by
  unfold spawnForever
  rw [STm.den, close_iter_turn]
  by_contra n
  obtain ⟨q, _, no, _⟩ := Tree.dagger_ne_bot n
  simp only [loopTurn, STm.den, RTm.den, Model.val, Sched.seqS, Sched.spawnR, Sched.lift,
    Tree.ret_bind, I.sch.race_ret, Sched.after, finishTurn] at no
  exact no _ rfl

end Silmaril.SSA.SpawnLaws.Proofs
