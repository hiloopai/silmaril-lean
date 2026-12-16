module

public import Silmaril.SSA.BasePreservation.ChangeExits.Defs

/-! Close over unit to apply the base record simulation, then open the
constant label. Unit introduces no names, even in a replacement proof. -/

public section

namespace SSA.BasePreservation.ChangeExits.Proofs
open Nom Ref SSA.Std BaseStructure Escape RecordSaturation SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L K : LTyR (model N) Γ l} {P Q : Assn (model N) Γ} {ε δ : Fx} {m n : Mode}
  {r s : RTm (model N) Γ l .reg} {S : Specs (model N)}

local notation "D" => Der S (HeapTypicality.effects N)

private theorem unit_wk {j : Site.J N} (h : D j) : D (wk .unit j) :=
  weaken_nameFree (heapSubst N) h .unit (fun a => supp_punit a)

private theorem part (d : D (.reg m L r P ε)) : D (.reg .part L r P Fx.none) :=
  .subEffectReg (toMode_reg d (Mode.Below.part _)) (Fx.le_none _)

private theorem unwrap (d : D (.reg .part L r P Fx.none)) :
    D (.eqReg L (.app (.lam r.wk) .unit) r P) := by
  have h : D (.reg .part L (.app (.lam r.wk) .unit) P Fx.none) :=
    .app (.lam (unit_wk d)) .unit (Fx.le_refl _)
  have b := (RootBeta.ValueStep.contract (.arrow _ .unit) h).2
  have identity : (r.wk (A := .unit)).subst₁ .unit = r := by
    rw [RTm.subst₁, wk_eq_subst, subst_subst, Subst.wk_comp_cons, RuleCorrespondence.subst_identity]
  rwa [identity] at b

theorem region (a : D (.reg m L r P ε)) (b : D (.reg n L s P δ)) (e : D (.eqReg K r s P)) :
    D (.eqReg L r s P) := by
  have eq : D (.eqLab K (.lam r.wk) (.lam s.wk) (.arr .unit P.wk .none)) := .congLam (unit_wk e)
  have cmp := change_exits (L := L) (.lam (unit_wk (part a))) (.lam (unit_wk (part b))) eq
  have h : D (.eqReg L (.app (.lam r.wk) .unit) (.app (.lam s.wk) .unit) P) :=
    .conseqEq (.congApp cmp (fun _ => rfl)) (fun _ _ hw => hw)
  exact (unwrap (part a)).symmReg.transReg (h.transReg (unwrap (part b)))

theorem exits_sub (L : LTyR (model N) Γ l) : SubD (exits (model N) Γ l) L := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ _ => trivial) (Fx.one_le _)
  | prod _ _ a b => exact .prod a b

theorem saturated_iff (a : D (.reg m L r P ε)) (b : D (.reg n L s P δ)) :
    D (.eqReg L r s P) ↔ D (.eqReg (exits (model N) Γ l) r s (P.star .top)) := by
  refine ⟨fun e => (e.frameEq .top).narrowEq (exits_sub _), fun e => region a b (e.conseqEq ?_)⟩
  exact fun _ w hw => ⟨w, emp, hw, trivial, join_emp w⟩

theorem invariant {F G : Assn (model N) Γ} (a : D (.reg m L r P ε)) (b : D (.reg n L s P δ))
    (e : D (.eqReg L r s P)) (h : ε.ro) (φ : Fx) :
    D (.reg n (((L.and G).star F).seq φ) s ((P.and G).star F) (ε.both φ)) ∧
      D (.eqReg (((L.and G).star F).seq φ) r s ((P.and G).star F)) := by
  have hb := Der.eqEffectReg b e.symmReg (toMode_reg a (Mode.Below.part _))
  have u := a.roInv h G F φ
  have v := hb.roInv h G F φ
  exact ⟨v, region u v ((e.conseqEq (P' := P.and G) (fun _ _ hw => hw.1)).frameEq F)⟩

end SSA.BasePreservation.ChangeExits.Proofs
