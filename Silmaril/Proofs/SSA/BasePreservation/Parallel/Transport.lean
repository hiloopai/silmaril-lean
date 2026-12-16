module

public import Silmaril.Proofs.SSA.BasePreservation.Parallel.Return

/-! Transport base parallel typings through structural rules and arbitrary
effect transfers. See Neel Krishnaswami, `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.Parallel.Proofs
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
  {A B : sig.Ty}

variable {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx} {μ : Mode}
  {r s : RTm (model N) Γ l .reg}

private theorem wf (u : LTm sig Γ l p) : (embed (model N) u).Wf := by
  induction u <;> simp_all [embed, RTm.Wf]

private theorem thr (h : Change r s) (a : r.Thr) : s.Thr := by
  cases h with
  | same => exact a
  | calcEq => exact RTm.Wf.thr localAct (wf _)

private theorem retype (h : Change r s) (d : Proven (.reg .part L r P ε)) :
    Proven (.reg .part L s P ε) := by
  cases h with
  | same => exact d
  | calcEq e => exact Silmaril.SSA.RestrictiveExits.Sequential.rewrite_partial e d

private theorem rename {Δ : Ctx sig} (h : Change r s) (ρ : Ren Γ Δ) :
    Change (r.ren ρ) (s.ren ρ) := by
  cases h with
  | same => exact .same _
  | calcEq e => rw [← embed_ren, ← embed_ren]; exact .calcEq (e.ren ρ)

private theorem reverse (h : Change r s) : Change s r := by
  cases h with
  | same => exact .same _
  | calcEq e => exact .calcEq e.symm

private inductive Move : {l : sig.LTy} → RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | parts {l : sig.LTy} {A B : sig.Ty} {x x' : RTm (model N) Γ (.arr A) .reg}
      {y y' : RTm (model N) Γ (.arr B) .reg} {t t' : RTm (model N) (B :: A :: Γ) l .reg} :
      Change x x' → Change y y' → Change t t' → Move (.par x y t) (.par x' y' t')
  | left (x : RTm (model N) Γ U .reg) : Move (.par x now now) x
  | right (x : RTm (model N) Γ U .reg) : Move (.par now x now) x

private theorem move_wk (h : Move r s) : Move (r.wk (A := A)) s.wk := by
  cases h with
  | parts x y t => exact .parts (rename x _) (rename y _) (rename t _)
  | left => exact .left _
  | right => exact .right _

private theorem bound_grade (h : Move r s) (d : Proven (.reg μ L r P ε))
    (hp : ∃ γ w, w ∈ P.sat γ) : ε = Fx.none := by
  cases h <;> exact (head_grade d hp).2

private def Moves : Site.J N → Prop
  | .reg μ L r P ε => ∀ s, Move r s → Proven (.reg μ L s P ε)
  | _ => True

private theorem moves {j : Site.J N} (d : Proven j) : Moves j := by
  induction d with
  | par dx dy tx ty dt _ _ _ =>
    intro s h
    cases h with
    | parts x y t => exact .par (retype x dx) (retype y dy) (thr x tx) (thr y ty) (retype t dt)
    | left => exact .subEffectReg (left_thread dt dx dy) ⟨And.left, And.left, And.left⟩
    | right => exact .subEffectReg (right_thread dt dx dy) ⟨And.left, And.left, And.left⟩
  | @eqEffectReg μ Γ l L P r r' ε₀ ε d e p ih _ _ =>
    intro s h
    by_cases hp : ∃ γ w, w ∈ P.sat γ
    · rw [bound_grade h (.eqEffectReg d e p) hp]
      exact .subEffectReg (ih s h) (Fx.le_none _)
    · exact .subEffectReg (.conseq .bot (fun γ w hw => hp ⟨γ, w, hw⟩)) (Fx.one_le _)
  | conseq _ hp ih => exact fun s h => .conseq (ih s h) hp
  | narrowReg _ l ih => exact fun s h => .narrowReg (ih s h) l
  | or _ _ ih ik => exact fun s h => .or (ih s h) (ik s h)
  | exReg _ ih => exact fun s h => .exReg (ih _ (move_wk h))
  | bot => exact fun _ _ => .bot
  | frameReg _ F ih => exact fun s h => .frameReg (ih s h) F
  | subEffectReg _ le ih => exact fun s h => .subEffectReg (ih s h) le
  | thenReg _ δ ih => exact fun s h => .thenReg (ih s h) δ
  | roInv _ ro G F δ ih => exact fun s h => .roInv (ih s h) ro G F δ
  | forgetReg _ ih => exact fun s h => .forgetReg (ih s h)
  | _ => first | exact trivial | intro s h; cases h

theorem rewrite_iff {x x' : RTm (model N) Γ (.arr A) .reg} {y y' : RTm (model N) Γ (.arr B) .reg}
    {t t' : RTm (model N) (B :: A :: Γ) l .reg} (u : Change x x') (v : Change y y') (w : Change t t') :
    Proven (.reg μ L (.par x y t) P ε) ↔ Proven (.reg μ L (.par x' y' t') P ε) :=
  ⟨fun d => moves d _ (.parts u v w), fun d => moves d _ (.parts (reverse u) (reverse v) (reverse w))⟩

theorem project {L : LTyR (model N) Γ U} {u : RTm (model N) Γ U .reg} (left : Bool)
    (d : Proven (.reg μ L (beside left u) P ε)) : Proven (.reg μ L u P ε) := by
  cases left
  · exact moves d _ (.right u)
  · exact moves d _ (.left u)

end SSA.BasePreservation.Parallel.Proofs
