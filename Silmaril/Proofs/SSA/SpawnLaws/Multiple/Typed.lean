module

public import Silmaril.SSA.SpawnLaws.Multiple.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Multiple.Local
import Silmaril.Proofs.SSA.SpawnLaws.Multiple.Order

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit

variable {A B : S.Ty} {L : LTyR I Γ l} {P F : Assn I Γ} {φ : Fx}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)

private theorem closed_sup (s : STm I (A :: Γ) l) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (fun x : I.ty A => Sched.close (s.den (γ, x))) :=
  fun π hπ x => by rw [Sched.smul_close, s.funSupports_den γ π hπ x]

include hE in
private theorem closed_thread {s : STm I Γ l} (n : Structured s) (v : ValidS L s P) (γ : I.env Γ) :
    I.M.Thread I.TAct (Sched.close (s.den γ)) (P.sat γ) (L.post γ) :=
  ⟨thread_closed n γ, v.close hE γ, ⟨_, supports_closed s γ⟩, ⟨_, L.supports_post γ⟩⟩

include hE hI hW progress in
theorem image_spawn {a : STm I Γ (.arr .unit)} {b : STm I Γ l}
    (na : Structured a) (nb : Structured b)
    (va : ValidS (.arr .unit .emp φ) a P) (vb : ValidS L b F)
    (ha : ClosedAgreement a P) (hb : ClosedAgreement b F) :
    ClosedAgreement (.spawn a b) (P.star F) := by
  intro γ
  have sk : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun p : I.ty .unit × I.lab l => (Tree.ret p.2 : I.T _)) := fun π _ p => Tree.smul_ret π p.2
  have h := agree_pair_bind hE hI hW progress (closed_thread hE na va γ) (closed_thread hE nb vb γ)
    (local_closed na γ) ((serialS a).supports_den γ) ((serialS b).supports_den γ)
    (F.supports γ) supports_emp (ha γ) (hb γ) sk sk (fun _ => Agree.refl _ _)
  rw [close_spawn_terms]
  have wk (x : I.ty .unit) : (serialS b).wk.den (γ, x) = (serialS b).den γ := RTm.den_wk _ _ _
  simp only [serialS, RTm.den, wk]
  simp only [Tree.bind_ret] at h
  exact h.mono (fun w hw => ⟨w, emp, hw, rfl, join_emp w⟩)

include hE hI hW in
private theorem image_seq {a : STm I Γ (.arr A)} {b : STm I (A :: Γ) l}
    {Q : Assn I (A :: Γ)} (n : maySpawn a = false) (va : ValidS (.arr A Q φ) a P)
    (ha : ClosedAgreement a P) (hb : ClosedAgreement b Q) : ClosedAgreement (.seq a b) P := by
  intro γ
  rw [close_seq_lift b n γ]
  exact Agree.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW)
    (supports_closed a γ) ((serialS a).supports_den γ) (closed_sup b γ)
    ((RTm.lam (serialS b)).funSupports_den γ) ((LTyR.arr A Q φ).supports_post γ)
    (va.close hE γ) (ha γ) (fun x => hb (γ, x))

include hE hI hW progress in
private theorem image_par {a : STm I Γ (.arr A)} {b : STm I Γ (.arr B)}
    {k : STm I (B :: A :: Γ) l} {P₁ P₂ : Assn I Γ} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {φ₁ φ₂ : Fx} (n : Structured (.par a b k))
    (va : ValidS (.arr A Q₁ φ₁) a P₁) (vb : ValidS (.arr B Q₂ φ₂) b P₂)
    (ha : ClosedAgreement a P₁) (hb : ClosedAgreement b P₂)
    (hk : ClosedAgreement k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) :
    ClosedAgreement (.par a b k) ((P₁.star P₂).star F) := by
  intro γ
  have sk : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      (fun p : I.ty A × I.ty B => Sched.close (k.den ((γ, p.1), p.2))) :=
    fun π hπ p => by rw [Sched.smul_close, k.funSupports_den₂ γ π hπ p]
  have sk' : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      (fun p : I.ty A × I.ty B => (serialS k).den ((γ, p.1), p.2)) := by
    intro π hπ p
    have h : π • (serialS k).den ((γ, p.1), p.2) = (serialS k).den ((π • γ, π • p.1), π • p.2) :=
      RTm.den_smul π (serialS k) _
    rw [smul_eq_of_fixes_supp hπ] at h
    exact h
  rw [close_par_lift k n.1 n.2.1 γ, serialS, den_ordered]
  have pair := agree_pair_bind hE hI hW progress (closed_thread hE n.2.2.1 va γ)
    (closed_thread hE n.2.2.2.1 vb γ) (local_closed n.2.2.1 γ)
    ((serialS a).supports_den γ) ((serialS b).supports_den γ)
    (P₂.supports γ) (F.supports γ) (ha γ) (hb γ) sk sk'
    (fun p => (hk ((γ, p.1), p.2)).mono (par_post_sub γ p))
  exact pair

include hE hI hW in
private theorem image_iter {a : STm I (A :: Γ) (.prod l (.arr A))} {J : Assn I (A :: Γ)}
    (v : Tm S .pure Γ A) (n : maySpawn a = false)
    (va : ValidS (.prod L.wk (.arr A (J.ren Ren.wk.lift) φ)) a J)
    (ha : ClosedAgreement a J) : ClosedAgreement (.iter v a) (J.subst v) := by
  intro γ
  have post : ∀ x : I.ty A,
      (LTyR.prod (L.wk (A := A)) (.arr A (J.ren Ren.wk.lift) φ)).post (γ, x) =
        sumPost (L.post γ) ((LTyR.arr A J φ).post γ) := fun x => by
    rw [LTyR.post_prod, LTyR.post_wk]
    congr 1
    ext q
    show q.2 ∈ J.sat (I.renEnv Ren.wk.lift (((γ, x), q.1) : I.env (A :: A :: Γ))) ↔ _
    rw [I.renEnv_lift, I.renEnv_wk]
    rfl
  rw [close_iter_lift v n γ]
  simp only [serialS, RTm.den, Tree.bind_ret]
  exact Agree.dagger (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW)
    (closed_sup a γ) ((RTm.lam (serialS a)).funSupports_den γ) (L.supports_post γ)
    (supports_sumPost (L.supports_post γ) ((LTyR.arr A J φ).supports_post γ))
    (fun x => post x ▸ va.close hE (γ, x)) (fun x => ha (γ, x)) _

include hE hI hW progress in
theorem serial_structured {Sg : Specs I} {𝓔 : EffAlg I}
    (hW2 : NomSepAlg.W2 𝔸 W) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {s : STm I Γ l} (d : DerS Sg 𝓔 L s P) (n : Structured s) : ClosedAgreement s P := by
  have sound : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} {P : Assn I Γ},
      DerS Sg 𝓔 L s P → ValidS L s P := DerS.sound hE hI hW hW2 hSg hAx
  induction d with
  | lift d _ =>
    intro γ
    rw [STm.den, Sched.close_lift]
    exact serial_reg hE hI hW hW2 progress hSg hAx d n.1 γ
  | spawn da db ia ib =>
    exact image_spawn hE hI hW progress n.1 n.2 (sound da) (sound db) (ia n.1) (ib n.2)
  | seq da _ ia ib => exact image_seq hE hI hW n.1 (sound da) (ia n.2.1) (ib n.2.2)
  | par da db _ ia ib ik =>
    exact image_par hE hI hW progress n (sound da) (sound db) (ia n.2.2.1) (ib n.2.2.2.1) (ik n.2.2.2.2)
  | @case _ _ _ _ _ _ v _ _ _ _ ia ib =>
    intro γ w hw
    simp only [STm.den, serialS, RTm.den]
    cases hv : I.val v γ with
    | inl x => exact ia n.1 (γ, x) w ⟨hw, hv⟩
    | inr y => exact ib n.2 (γ, y) w ⟨hw, hv⟩
  | iter da ia => exact image_iter hE hI hW _ n.1 (sound da) (ia n.2)
  | conseq _ hp ih => exact fun γ => (ih n γ).mono (hp γ)
  | narrow _ _ ih => exact ih n
  | frame _ F ih => exact fun γ => (ih n γ).frame (F.sat γ)
  | or _ _ ih ih' => exact fun γ w hw => hw.elim (ih n γ w) (ih' n γ w)
  | bot => exact fun _ _ hw => hw.elim

end Silmaril.SSA.SpawnLaws.Proofs
