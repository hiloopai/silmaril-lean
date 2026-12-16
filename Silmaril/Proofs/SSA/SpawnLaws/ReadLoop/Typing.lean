module

public import Silmaril.SSA.SpawnLaws.ReadLoop.Defs
public import Silmaril.SSA.SpawnLaws.Thms
import Silmaril.Proofs.SSA.SpawnLaws.ReadLoop.Read

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg
variable (P : Assn I Γ) (sg : Specs I)

theorem readLoop_typed :
    Der sg (observationEffects I)
      (.reg .part (.arr .unit .emp Fx.one) (readLoop P) P (observationEffects I).one) := by
  let E := observationEffects I
  let L : LTyR I Γ (.arr .unit) := .arr .unit .emp Fx.one
  let M : LTyR I Γ (.arr .unit) := .arr .unit P.wk Fx.one
  let U := Ty.unit (B := S.Base)
  let Q : Assn I (U :: U :: Γ) := P.wk.wk
  let back : RTm I (U :: U :: Γ) (.prod (.arr U) (.arr U)) .reg :=
    .app (.snd .stoup) .unit
  have jump : Der sg E (.reg .part (L.prod M).wk.wk back Q E.one) := by
    apply Der.conseq (Der.app (Der.snd (Der.stoup (L := (L.prod M).wk.wk))) .unit (Fx.one_le _))
    exact fun _ _ h => h
  have body : Der sg E (.reg .part (L.prod M).wk (.observe .unit Q back) P.wk E.one) := by
    have cont : Der sg E (.reg .part (L.prod M).wk.wk back
        (((Q.subst .unit).star Assn.emp).wk.and (Assn.eqTop .unit)) (E.wk E.one)) := by
      apply Der.conseq jump
      rintro γ h ⟨⟨p, f, hp, rfl, hj⟩, _⟩
      exact join_func (join_emp p) hj ▸ hp
    apply Der.subEffectReg (ε := E.seq E.observe E.one) _ (fun _ => ⟨trivial, trivial⟩)
    apply Der.conseq (Der.observe .unit (unit_functional Q) cont)
    exact fun _ h hh => ⟨h, emp, hh, rfl, join_emp h⟩
  have loop := Der.fix (Der.stoup (L := L)) (Der.lam body)
  exact Der.conseq (Der.app loop .unit (Fx.one_le _)) (fun _ _ h => h)

private theorem readLoop_thr : (readLoop P).Thr := by
  intro γ
  unfold readLoop
  simp only [RTm.den, Model.val, Tree.bind_ret]
  apply Machine.Acts.dagger
  intro a
  exact (Machine.Acts.op (Or.inl (.loc (.observe _ (unit_functional _ _))))).bind
    fun _ => Machine.Acts.ret _ _

theorem startLoop_typed :
    DerS sg (observationEffects I) (.arr .unit .emp Fx.one) (startLoop P) P := by
  have loop := DerS.lift (readLoop_typed P sg) (readLoop_thr P)
  have ret : DerS sg (observationEffects I) (.arr .unit .emp Fx.one)
      (.lift (.app .stoup .unit)) (.emp : Assn I Γ) := by
    apply DerS.lift (m := .part) (ε := (observationEffects I).one)
    · exact Der.app Der.stoup .unit (Fx.one_le _)
    · exact fun _ => Machine.Acts.ret _ _
  exact DerS.conseq (DerS.spawn loop ret) fun _ h hh => ⟨h, emp, hh, rfl, join_emp h⟩

theorem badRead_typed (hn : ∀ γ, emp ∉ P.sat γ) :
    DerS sg (observationEffects I) ((LTyR.arr .unit .emp Fx.one).wk)
      (.lift (badRead I (.unit :: Γ))) (Assn.emp.and P.wk) :=
  DerS.conseq DerS.bot (fun γ _ h => hn γ.1 (h.1 ▸ h.2))

end Silmaril.SSA.SpawnLaws.Proofs
