module

public import Silmaril.SSA.MixedDesignations.Interface.Defs

public section
namespace Silmaril.Proofs.SSA.MixedDesignations
open Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B W} {T : ThrModel I N}

variable {R : Guarded.Ref.SafeRel (packThreads T)}

private theorem handle_eq {Γ : Ctx S} (v : Tm S .pure Γ (.base N.tid)) (P : FmlIn T Γ) :
    Guarded.Ref.handle v (packFormula P) = packPart (handle v P) :=
  Guarded.Ref.Assn.ext (pack_handle v P)

private theorem cell_eq {Γ : Ctx S} (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1) (b : Bool)
    (v : Tm S .pure Γ (.base N.lck)) (P : FmlIn T Γ) :
    Guarded.Ref.cellA x hx hx' b v (packFormula P) = packPart (cellA x hx hx' b v P) :=
  Guarded.Ref.Assn.ext (pack_cell x hx hx' b v P)

theorem index_op {k : S.EOp} (s : Spec I k) {fr : Prop} (h : R.OpAt (packSpec s) fr) :
    (indexed T R).OpAt s fr := by
  intro Γ l A v e F γ d
  have hi := @h Γ l A v e (packPart F) γ d
  have hpre : (packSpec s).preAt v e = packAssn (s.preAt v e) :=
    Guarded.Ref.Assn.ext (pack_pre s v e)
  have hpost : (packSpec s).postAt v e = packAssn (s.postAt v e) :=
    Guarded.Ref.Assn.ext (pack_post s v e)
  rw [pack_val, hpre, hpost] at hi
  exact hi

theorem index_observe (h : R.Observe) : (indexed T R).Observe := by
  intro Γ l Post A P F e γ d
  have hi := @h Γ l Post A (packAssn P) (packPart F) e γ d
  have he : (packAssn P).subst e = packAssn (P.subst e) := by
    apply Guarded.Ref.Assn.ext
    intro δ
    simp only [Guarded.Ref.Assn.subst, Assn.subst, pack_val]
  have ht : Guarded.Ref.Assn.eqTop (I := (packThreads T).parts) e =
      packPart (T := T) (Assn.eqTop e) := by
    apply Guarded.Ref.Assn.ext
    intro δ
    have eq := pack_val T.parts e δ.1
    simp only [Guarded.Ref.Assn.eqTop, Assn.eqTop, Guarded.Ref.Assn.pure, Assn.pure]
    erw [eq]
  rw [he, ht] at hi
  exact hi

theorem index_join (h : R.Join) : (indexed T R).Join := by
  intro Γ l Post Q F v γ c
  have hi := @h Γ l Post (packFormula Q) (packPart F) v γ c
  erw [pack_val I v γ] at hi
  simp only [handle_eq] at hi
  exact hi

theorem index_joinT (h : R.JoinT) : (indexed T R).JoinT := by
  intro Γ l Post Q F v m O γ c
  have hi := @h Γ l Post (packFormula Q) (packPart F) v m O γ c
  erw [pack_val I v γ] at hi
  simp only [handle_eq] at hi
  exact hi

theorem index_detach (h : R.Detach) : (indexed T R).Detach := by
  intro Γ l Post Q F v γ c
  have hi := @h Γ l Post (packFormula Q) (packPart F) v γ c
  erw [pack_val I v γ] at hi
  simp only [handle_eq] at hi
  exact hi

theorem index_acquire {t : Prop} (h : R.Acquire t) : (indexed T R).Acquire t := by
  intro Γ l Post Q F v m O x hx hx' γ c
  have hi := @h Γ l Post (packFormula Q) (packPart F) v m O x hx hx' γ c
  erw [pack_val I v γ] at hi
  simp only [Guarded.Ref.lockA, Guarded.Ref.heldA, cell_eq] at hi
  exact hi

theorem index_release {t : Prop} (h : R.Release t) : (indexed T R).Release t := by
  intro Γ l Post Q F v m O x hx hx' γ c
  have hi := @h Γ l Post (packFormula Q) (packPart F) v m O x hx hx' γ c
  erw [pack_val I v γ] at hi
  simp only [Guarded.Ref.lockA, Guarded.Ref.heldA, cell_eq] at hi
  exact hi

theorem index_destroy (h : R.Destroy) : (indexed T R).Destroy := by
  intro Γ l Post Q F v γ c
  have hi := @h Γ l Post (packFormula Q) (packPart F) v γ c
  erw [pack_val I v γ] at hi
  simp only [Guarded.Ref.lockA, cell_eq] at hi
  exact hi

theorem index_fork (h : R.Fork) : (indexed T R).Fork := by
  intro Γ l Post P Q F φ γ c d
  have hi := @h Γ l Post (packFormula P) (packFormula Q) (packPart F) φ γ c d
  have hw : (packFormula Q).wk (A := .base N.tid) = packFormula Q.wk := rfl
  simp only [hw, handle_eq] at hi
  exact hi

theorem index_forkT (h : R.ForkT) : (indexed T R).ForkT := by
  intro Γ l Post P Q F φ γ c d
  have hi := @h Γ l Post (packFormula P) (packFormula Q) (packPart F) φ γ c d
  have hw : (packFormula Q).wk (A := .base N.tid) = packFormula Q.wk := rfl
  simp only [hw, handle_eq] at hi
  exact hi

theorem index_newlock {t : Prop} (h : R.Newlock t) : (indexed T R).Newlock t := by
  intro Γ l Post Q F γ d
  have hi := @h Γ l Post (packFormula Q) (packPart F) γ d
  have hw : (packFormula Q).wk (A := .base N.lck) = packFormula Q.wk := rfl
  simp only [hw, Guarded.Ref.lockA, cell_eq] at hi
  exact hi

end Silmaril.Proofs.SSA.MixedDesignations
