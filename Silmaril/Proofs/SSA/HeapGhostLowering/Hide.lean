module

public import Silmaril.Proofs.SSA.HeapGhostLowering.Spine

/-! Adapt Silmaril's ObservationRelay argument exchange to a pair of terms.
The exchange keeps every name. The outer induction also handles
hiding the well-founded variant of a total recursive label. -/

@[expose] public section
namespace SSA.HeapGhostLowering.Proofs
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k j : sig.LTy}
  {A Y : sig.Ty} {L K : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {t z : RTm (model N) Γ l (.lab k)}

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
private theorem lam {X : LTyR (model N) (Y :: Γ) l} {r r' : RTm (model N) (A :: Γ) l .reg}
    {P : Assn (model N) (A :: Y :: Γ)} {φ : Fx}
    (d : WithHeap (.eqReg X.wk (r.ren Ren.wk.lift) (r'.ren Ren.wk.lift) P)) :
    Aligned N X.ex (.lam r) (.lam r') (LTyR.arr A P φ).ex := by
  have e := der_subst (heapSubst N) d switch swapNames
  simp only [subst, csubst, swapBody] at e
  have incl : Incl (X.wk.substS switch) ((X.ex.wk (A := A)).wk (A := Y)) := by
    rintro ⟨⟨γ, x⟩, y⟩ z
    rw [LTyR.substS, LTyR.at_map, swapEnv, LTyR.at_wk, LTyR.at_wk, LTyR.at_wk, LTyR.at_ex]
    exact fun _ h => ⟨y, h⟩
  refine .lam ((incl.mono e).exEq.conseqEq ?_)
  rintro ⟨γ, x⟩ w ⟨y, h⟩
  refine ⟨y, ?_⟩
  change w ∈ P.sat ((model N).substEnv switch ((γ, x), y))
  rwa [swapEnv]

private def Hide (Y : sig.Ty) : {i : sig.CTy} → RTm (model N) Γ l i → RTm (model N) Γ l i → Prop
  | .reg, _, _ => True
  | .lab k, u, v => ∀ {X : LTyR (model N) (Y :: Γ) l} {V : LTyR (model N) (Y :: Γ) k},
      Aligned N X u.wk v.wk V → Aligned N X.ex u v V.ex

private theorem hidden {i : sig.CTy} {u v : RTm (model N) Γ l i} (e : Pass u v) : Hide Y u v := by
  induction e with
  | stoup => intro _ _ a; cases a with | stoup e => exact .stoup e.ex
  | top => intro _ _ a; cases a; exact .top
  | fst _ p => intro _ _ a; cases a with | fst e => exact .fst (p e)
  | snd _ p => intro _ _ a; cases a with | snd e => exact .snd (p e)
  | pair _ _ p q => intro _ _ a; cases a with | pair e f => exact .pair (p e) (q f)
  | lam => intro _ _ a; cases a with | lam e => exact lam e
  | fix _ _ p q => intro _ _ a; cases a with | fix e f g => exact .fix (p e) (q f) g.ex
  | @slet _ _ _ i _ _ _ _ _ _ p q =>
    cases i
    · intro _ _ a; cases a with | slet e f => exact .slet (p e) (q f)
    · exact trivial
  | _ => exact trivial

theorem Aligned.hide {X : LTyR (model N) (Y :: Γ) l} {V : LTyR (model N) (Y :: Γ) k}
    (a : Aligned N X t.wk z.wk V) (e : Pass t z) : Aligned N X.ex t z V.ex :=
  hidden (Y := Y) e a

end SSA.HeapGhostLowering.Proofs
