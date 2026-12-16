module

public import Silmaril.SSA.BasePreservation.DiscardName.Defs
public import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Contract

/-! Delete fresh prefixes on either side of a base parallel composition.
Only a typing is transported at the parallel head. -/

public section

namespace SSA.BasePreservation.DiscardName.Proofs
open Ref Nom SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A B : sig.Ty}
  {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {ε : Fx} {m : Mode}

theorem thread (r : RTm (model N) Γ l .reg) : (RTm.new r.wk).Thr ↔ r.Thr := by
  constructor
  · intro h γ
    have e := h γ
    erw [RTm.den, Model.new, newT, Tree.op, Tree.bind_node] at e
    have q := e.node.2 (Classical.choice (inferInstance : Nonempty N))
    erw [Tree.ret_bind, RTm.den_wk] at q
    exact q
  · intro h γ
    erw [RTm.den, Model.new, newT, Tree.op, Tree.bind_node]
    apply Machine.Acts.node_intro
    · exact .inl (.loc .new)
    intro a
    erw [Tree.ret_bind, RTm.den_wk]
    exact h γ

theorem peel {S : Specs (model N)} (p : Peel r s) (d : Der S (HeapTypicality.effects N) (.reg m L r P ε)) :
    Der S (HeapTypicality.effects N) (.reg m L s P ε) ∧ Der S (HeapTypicality.effects N) (.eqReg L r s P) := by
  induction p with
  | same => exact ⟨d, .reflReg (toMode_reg d (Mode.Below.part _))⟩
  | more _ ih =>
    obtain ⟨a, e⟩ := contract d
    obtain ⟨b, f⟩ := ih a
    exact ⟨b, .transReg e f⟩

private theorem threads (p : Peel r s) : r.Thr ↔ s.Thr := by
  induction p with
  | same => rfl
  | more _ ih => exact (thread _).trans ih

private theorem subst_peel (p : Peel r s) (σ : Subst Γ Δ) : Peel (r.subst σ) (s.subst σ) := by
  induction p with
  | same => exact .same _
  | more _ ih => rw [RTm.subst, subst_wk]; exact .more ih

private inductive Edit : {Γ : Ctx sig} → {l : sig.LTy} → RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | par {Γ : Ctx sig} {l : sig.LTy} {A B : sig.Ty} {x x' : RTm (model N) Γ (.arr A) .reg} {y y' : RTm (model N) Γ (.arr B) .reg}
      {t t' : RTm (model N) (B :: A :: Γ) l .reg} :
      Peel x x' → Peel y y' → Peel t t' → Edit (.par x y t) (.par x' y' t')

private theorem wk_edit (e : Edit r s) (A : sig.Ty) : Edit (r.wk (A := A)) s.wk := by
  rw [wk_eq_subst, wk_eq_subst]
  cases e with | par x y t => exact .par (subst_peel x _) (subst_peel y _) (subst_peel t _)

private def Moves : Site.J N → Prop
  | .reg m L r P ε => ∀ s, Edit r s → Proven (.reg m L s P ε)
  | _ => True

private theorem moves {j : Site.J N} (d : Proven j) : Moves j := by
  have orig := d
  induction d
  all_goals try exact trivial
  all_goals intro s b
  case conseq d h ih => exact .conseq (ih d s b) h
  case narrowReg d h ih => exact .narrowReg (ih d s b) h
  case subEffectReg d h ih => exact .subEffectReg (ih d s b) h
  case or d e ih ik => exact .or (ih d s b) (ik e s b)
  case exReg d ih => exact .exReg (ih d _ (wk_edit b _))
  case bot => exact .bot
  case frameReg d F ih => exact .frameReg (ih d s b) F
  case thenReg d δ ih => exact .thenReg (ih d s b) δ
  case roInv d hr G F δ ih => exact .roInv (ih d s b) hr G F δ
  case forgetReg d ih => exact .forgetReg (ih d s b)
  case eqEffectReg P _ _ _ _ d _ _ ih _ _ =>
    cases b with
    | par x y t =>
      by_cases hp : ∃ γ w, w ∈ P.sat γ
      · rw [(Parallel.head_grade orig hp).2]
        exact .subEffectReg (ih d _ (.par x y t)) (Fx.le_none _)
      · exact .subEffectReg (.conseq .bot (fun γ w hw => hp ⟨γ, w, hw⟩)) (Fx.one_le _)
  all_goals cases b
  case par.par dx dy tx ty dt _ _ _ _ _ _ x y t =>
    exact .par (peel x dx).1 (peel y dy).1 ((threads x).mp tx) ((threads y).mp ty) (peel t dt).1

theorem parallel {x x' : RTm (model N) Γ (.arr A) .reg} {y y' : RTm (model N) Γ (.arr B) .reg}
    {t t' : RTm (model N) (B :: A :: Γ) l .reg}
    (u : Peel x x') (v : Peel y y') (w : Peel t t') (d : Proven (.reg m L (.par x y t) P ε)) :
    Proven (.reg m L (.par x' y' t') P ε) :=
  moves d _ (.par u v w)

end SSA.BasePreservation.DiscardName.Proofs
