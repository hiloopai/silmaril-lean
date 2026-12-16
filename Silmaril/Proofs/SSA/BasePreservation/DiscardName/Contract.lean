module

public import Silmaril.SSA.BasePreservation.Abstraction.Thms

/-! S7 for Neel Krishnaswami's unused fresh binder. At a paired
total rule, availability must be established outside the binder. -/

public section

namespace SSA.BasePreservation.DiscardName.Proofs

open Nom Ref SSA.Std BaseStructure Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)}
  {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy} {L : LTyR (model N) Γ l}
  {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {ε : Fx} {m : Mode}

local notation "D" => Der S (HeapTypicality.effects N)

private theorem hide (d : D (.reg m (L.wk (A := Addr)) r.wk (P.wk.and Assn.fresh) ε)) :
    D (.reg m L r P ε) := by
  refine .conseq (.exReg (𝓔 := HeapTypicality.effects N) (ε := ε) d) ?_
  intro γ w hw
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  refine ⟨a, hw, ?_⟩
  change Disjoint (supp a) (supp γ)
  rwa [supp_name, Finset.disjoint_singleton_left]

theorem avail {Q : Assn (model N) (A :: Γ)} (h : (Q.ren (Ren.wk (A := Addr)).lift).AvailNu) :
    Q.Avail := by
  intro γ w
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ ∪ supp w)
  rw [Finset.mem_union, not_or] at ha
  obtain ⟨v, p, hp, j⟩ := h γ w a ha.1 ha.2
  refine ⟨v, p, ?_, j⟩
  change p ∈ Q.sat ((model N).renEnv (Ren.wk (A := Addr)).lift ((γ, a), v)) at hp
  rwa [Model.renEnv_lift, Model.renEnv_wk] at hp

private theorem paired {Q : Assn (model N) (A :: Γ)} {t : RTm (model N) (A :: Γ) l .reg}
    (ha : (Q.ren (Ren.wk (A := Addr)).lift).AvailNu)
    (d : D (.reg .tot L.wk.wk (t.ren (Ren.wk (A := Addr)).lift)
      (((Q.ren Ren.wk.lift).star P.wk.wk).and Assn.fresh.wk) ε)) :
    D (.reg .tot L (.inhale A Q t) P (Fx.none.both ε)) := by
  apply hide
  refine .inhaleTotal (𝓔 := HeapTypicality.effects N) (ε := ε) ?_ (.conseq d ?_)
  · rintro ⟨γ, a⟩ w
    obtain ⟨v, p, hp, j⟩ := avail ha γ w
    refine ⟨v, p, ?_, j⟩
    change p ∈ Q.sat ((model N).renEnv (Ren.wk (A := Addr)).lift ((γ, a), v))
    rwa [Model.renEnv_lift, Model.renEnv_wk]
  · rintro δ w ⟨p, q, hp, ⟨hq, hf⟩, hj⟩
    exact ⟨⟨p, q, hp, hq, hj⟩, hf⟩

theorem commute (r : RTm (model N) Γ l .reg) (A : sig.Ty) :
    (RTm.new r.wk).wk (A := A) = .new ((r.wk (A := A)).wk) := by
  rw [wk_eq_subst, RTm.subst, subst_wk, ← wk_eq_subst]

private def Head (S : Specs (model N)) : Site.J N → Prop
  | .reg μ L t P ε => ∀ r, t = .new r.wk → Der S (HeapTypicality.effects N) (.reg μ L r P ε)
  | _ => True

private theorem heads {j : Site.J N} (d : D j) : Head S j := by
  induction d with
  | new d _ =>
    rintro r h
    cases h
    exact .subEffectReg (hide d) ⟨And.right, And.right, And.right⟩
  | newInhaleTotal ha d _ =>
    intro r h
    cases r <;> cases h
    exact .subEffectReg (paired ha d) ⟨And.right, And.right, And.right⟩
  | eqEffectReg d e u ih _ _ =>
    rintro r rfl
    have h := ih r rfl
    have b := Der.newDiscard r (toMode_reg d (Mode.Below.part _)) (toMode_reg h (Mode.Below.part _))
    exact .eqEffectReg h (.transReg b.symmReg e) u
  | conseq _ hp ih => exact fun r h => .conseq (ih r h) hp
  | narrowReg _ hl ih => exact fun r h => .narrowReg (ih r h) hl
  | or _ _ ih ik => exact fun r h => .or (ih r h) (ik r h)
  | exReg _ ih => rintro r rfl; exact .exReg (ih r.wk (commute r _))
  | bot => exact fun _ _ => .bot
  | frameReg _ F ih => exact fun r h => .frameReg (ih r h) F
  | subEffectReg _ he ih => exact fun r h => .subEffectReg (ih r h) he
  | thenReg _ δ ih => exact fun r h => .thenReg (ih r h) δ
  | roInv _ hr G F δ ih => exact fun r h => .roInv (ih r h) hr G F δ
  | forgetReg _ ih => exact fun r h => .forgetReg (ih r h)
  | _ => first | exact trivial | intro r h; cases h

theorem contract (d : D (.reg m L (.new r.wk) P ε)) :
    D (.reg m L r P ε) ∧ D (.eqReg L (.new r.wk) r P) := by
  have h := heads d r rfl
  exact ⟨h, .newDiscard r (toMode_reg d (Mode.Below.part _)) (toMode_reg h (Mode.Below.part _))⟩

end SSA.BasePreservation.DiscardName.Proofs
