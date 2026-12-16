module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Thms
public import Silmaril.Proofs.SSA.RecordSaturation.Records

public section

namespace SSA.RecordSaturation.Proofs

open Ref BaseRuleRepair
open Silmaril.SSA.AssertionCompleteness.Pointers (unrestricted)
open Silmaril.SSA.AssertionFlowcharts.Nested

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l k : S.LTy} {Sg : Specs I} {E : EffAlg I}
    {L : LTyR I Γ l} {M : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

theorem admitted (γ : I.env Γ) (y : I.lab l) (w : W) : w ∈ (unrestricted I Γ l).at γ y := by
  induction l with
  | top => exact y.elim
  | arr => trivial
  | prod _ _ a b => cases y <;> first | apply a | apply b

private theorem safe (ht : Pure t) : TypLab (unrestricted I Γ l) t M := by
  intro γ x
  rcases leaf_lab ht γ x with h | ⟨y, h⟩
  · rw [h]
    exact fun _ _ _ _ _ => ⟨I.M.not_faults_bot, fun _ _ _ ex => (I.M.not_exits_bot ex).elim⟩
  · rw [h]
    refine Machine.Triple.ret (LTyR.supports_post _ γ) (fun w _ => ?_)
    change w ∈ (unrestricted I Γ l).at γ y
    exact admitted γ y w

theorem pure_complete (g : PureEffects E) (ht : Pure t) (hu : Pure u)
    (dt : Der Sg E (.lab .part L t (M.set .none)))
    (du : Der Sg E (.lab .part L u (M.set .none))) (h : AgreeLab t u M) :
    TypedEquation Sg E L t u M := by
  have f : EqLab (unrestricted I Γ l) t u M := eqLab_iff.mpr ⟨safe ht, safe hu, h⟩
  obtain ⟨d, _⟩ := complete_lab (sg := Sg) g ht hu f
  exact ⟨dt, du, change_exits dt du d⟩

end SSA.RecordSaturation.Proofs
