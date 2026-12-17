module

public import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Labels

/-! Exchange the observation label argument and a hidden witness.
The exchange keeps every name. The outer induction also handles
hiding the well-founded variant of a total recursive label. -/

@[expose] public section
namespace SSA.BasePreservation.ObservationRelay.Proofs
open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k j : sig.LTy}
  {A Y : sig.Ty} {L K : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {t : RTm (model N) Γ l (.lab k)} {b : Bool} {S : Specs (model N)}

open Nom

private abbrev switch : Subst (A :: Y :: Γ) (Y :: A :: Γ) := Subst.ofRen Ren.swap

private theorem swapEnv (γ : (model N).env Γ) (x : (model N).ty A) (y : (model N).ty Y) :
    (model N).substEnv switch ((γ, x), y) = ((γ, y), x) := by
  rw [switch, Model.substEnv_ofRen, Model.renEnv_swap]

private theorem swapNames (δ : (model N).env (Y :: A :: Γ)) :
    supp (𝔸 := N) ((model N).substEnv switch δ) = supp δ := by
  obtain ⟨⟨γ, x⟩, y⟩ := δ
  rw [swapEnv]
  erw [supp_cons (I := model N) (Γ := Y :: Γ) (A := A) (γ, y) x,
    supp_cons (I := model N) (Γ := A :: Γ) (A := Y) (γ, x) y,
    supp_cons (I := model N) (A := Y) γ y, supp_cons (I := model N) (A := A) γ x]
  ac_rfl

private theorem swapBody (r : RTm (model N) (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := Y)).lift).subst switch = r.wk := by
  rw [← subst_ofRen, subst_subst, wk_eq_subst]
  congr 1
  funext B x
  cases x <;> simp [Subst.comp, Subst.ofRen, Tm.subst, Ren.wk, Ren.lift, switch, Ren.swap]

-- Adapt the binder exchange in Silmaril's RecordDerivations to retain
-- the comparison of the bodies, before lambda congruence.
private theorem lam {X : LTyR (model N) (Y :: Γ) l} {r : RTm (model N) (A :: Γ) l .reg}
    {P : Assn (model N) (A :: Y :: Γ)} {φ : Fx}
    (d : Der S (HeapTypicality.effects N) (.eqReg X.wk (r.ren Ren.wk.lift) (relay b (r.ren Ren.wk.lift)) P)) :
    Aligned S b X.ex (.lam r) (LTyR.arr A P φ).ex := by
  have e := der_subst (heapSubst N) d switch swapNames
  simp only [subst, csubst, ← reindex, swapBody, weaken] at e
  have incl : Incl (X.wk.substS switch) ((X.ex.wk (A := A)).wk (A := Y)) := by
    rintro ⟨⟨γ, x⟩, y⟩ z
    rw [LTyR.substS, LTyR.at_map, swapEnv, LTyR.at_wk, LTyR.at_wk, LTyR.at_wk, LTyR.at_ex]
    exact fun _ h => ⟨y, h⟩
  refine .lam ((incl.mono e).exEq.conseqEq ?_)
  rintro ⟨γ, x⟩ w ⟨y, h⟩
  refine ⟨y, ?_⟩
  change w ∈ P.sat ((model N).substEnv switch ((γ, x), y))
  rwa [swapEnv]

private def Hide (S : Specs (model N)) (b : Bool) (Y : sig.Ty) : {i : sig.CTy} → RTm (model N) Γ l i → Prop
  | .reg, _ => True
  | .lab k, u => ∀ {X : LTyR (model N) (Y :: Γ) l} {V : LTyR (model N) (Y :: Γ) k},
      Aligned S b X u.wk V → Aligned S b X.ex u V.ex

private theorem hidden {i : sig.CTy} (u : RTm (model N) Γ l i) : Hide S b Y u := by
  induction u with
  | stoup => intro _ _ a; cases a with | stoup e => exact .stoup e.ex
  | top => intro _ _ a; cases a; exact .top
  | fst _ p => intro _ _ a; cases a with | fst e => exact .fst (p e)
  | snd _ p => intro _ _ a; cases a with | snd e => exact .snd (p e)
  | pair _ _ p q => intro _ _ a; cases a with | pair e f => exact .pair (p e) (q f)
  | lam => intro _ _ a; cases a with | lam e => exact lam e
  | fix _ _ p q => intro _ _ a; cases a with | fix e f g => exact .fix (p e) (q f) g.ex
  | @slet _ _ _ i _ _ p q =>
    cases i
    · intro _ _ a; cases a with | slet e f => exact .slet (p e) (q f)
    · exact trivial
  | _ => exact trivial

theorem Aligned.hide {X : LTyR (model N) (Y :: Γ) l} {V : LTyR (model N) (Y :: Γ) k}
    (a : Aligned S b X t.wk V) : Aligned S b X.ex t V.ex :=
  hidden (b := b) (Y := Y) t a

end SSA.BasePreservation.ObservationRelay.Proofs
