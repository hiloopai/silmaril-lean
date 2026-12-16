module

public import Silmaril.SSA.SpawnLaws.Loops.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Divergence
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Turn

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
  {J : Set (X × W)} {Q : Set (Y × W)} {body : X → I.T ((Y ⊕ X) × I.Th)}
variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (progress : Progress I) (sq : Supports (↑D : Set 𝔸) Q) (sj : Supports (↑D : Set 𝔸) J)
  (sb : FunSupports (↑D : Set 𝔸) body)
  (localBody : ∀ (π : FinPerm 𝔸) x, Acts (LocalChoice I) (Sched.close (π • body x)))
  (safeBody : ∀ x h, (x, h) ∈ J → ∀ B, D ∪ supp x ⊆ B →
    I.M.Safe {emp} B (body x) h (spawnPost I.M {emp} fun _ => sumPost Q J))

include hE hI hW progress sq sj sb localBody safeBody in
theorem agree_iterS (p : X × I.Th) :
    I.M.Agree (Sched.close (I.sch.iterS body p))
      ((complete p).bind (Tree.dagger fun x => Sched.close (body x)))
      {h | (p, h) ∈ residualPost I J} := by
  rw [close_iter_turn]
  exact loop_fusion (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW)
    (spawn_map hE hI hW progress sq sj sb localBody safeBody) p

include hE hI hW progress sq sj sb localBody safeBody in
theorem agree_iter_empty (x : X) :
    I.M.Agree (Sched.close (I.sch.iterS body (x, Tree.fs 𝔸 (Tree.ret PUnit.unit))))
      (Tree.dagger (fun x => Sched.close (body x)) x) {h | (x, h) ∈ J} := by
  have h := agree_iterS hE hI hW progress sq sj sb localBody safeBody
    (x, Tree.fs 𝔸 (Tree.ret PUnit.unit))
  simp only [complete, fs_ret_val, Tree.ret_bind] at h
  refine h.mono fun v hv => ⟨v, emp, join_emp v, hv, drains_iff.mpr ?_, ?_⟩
  · rw [fs_ret_val]
    exact Triple.ret empty_support (fun _ hx => hx)
  · intro π
    rw [fs_ret_val, Tree.smul_ret]
    exact Acts.ret _ _

variable {A : S.Ty} {L : LTyR I Γ l} {P : Assn I Γ} {φ : Fx}

include hE hI hW progress

theorem agree_iter_terms {a : STm I (A :: Γ) (.prod l (.arr A))} {U : Assn I (A :: Γ)}
    (v : Tm S .pure Γ A) (n : LocalThreads a)
    (ha : ValidS (.prod L.wk (.arr A (U.ren Ren.wk.lift) φ)) a U) (γ : I.env Γ) :
    I.M.Agree (Sched.close ((STm.iter v a).den γ))
      (Tree.dagger (fun x => Sched.close (a.den (γ, x))) (I.val v γ)) ((U.subst v).sat γ) := by
  refine agree_iter_empty hE hI hW progress (L.supports_post γ) ((LTyR.arr A U φ).supports_post γ)
    (a.funSupports_den γ) ?_ ?_ (I.val v γ)
  · intro π x
    rw [STm.den_smul]
    exact all_local n _
  · intro x h hx B hB
    have post : (LTyR.prod (L.wk (A := A)) (.arr A (U.ren Ren.wk.lift) φ)).post (γ, x) =
        sumPost (L.post γ) ((LTyR.arr A U φ).post γ) := by
      rw [LTyR.post_prod, LTyR.post_wk]
      congr 1
      ext q
      show q.2 ∈ U.sat (I.renEnv Ren.wk.lift (((γ, x), q.1) : I.env (A :: A :: Γ))) ↔ _
      rw [I.renEnv_lift, I.renEnv_wk]
      rfl
    rw [← post]
    exact ha (γ, x) h hx B (by rwa [supp_cons])

theorem serial_spawn {Sg : Specs I} {𝓔 : EffAlg I}
    (hW2 : NomSepAlg.W2 𝔸 W) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {s : STm I Γ l} (d : DerS Sg 𝓔 L s P) (n : LocalThreads s) : ClosedAgreement s P := by
  have sound : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} {P : Assn I Γ},
      DerS Sg 𝓔 L s P → ValidS L s P := DerS.sound hE hI hW hW2 hSg hAx
  induction d with
  | lift d _ =>
    intro γ
    rw [STm.den, Sched.close_lift]
    exact serial_reg hE hI hW hW2 progress hSg hAx d n.1 γ
  | spawn da db ia ib =>
    exact image_spawn_of hE hI hW progress (all_local n.1) (fun γ => (all_thread hE n.2 (sound db) γ).acts)
      (sound da) (sound db) (ia n.1) (ib n.2)
  | seq da db ia ib =>
    exact image_seq_of hE hI hW (agree_seq_terms hE hI hW progress n.1 n.2 (sound da) (sound db))
      (sound da) (ia n.1) (ib n.2)
  | par da db dk ia ib ik =>
    exact image_par_of hE hI hW progress
      (agree_par_terms hE hI hW progress n.1 n.2.1 n.2.2 (sound da) (sound db) (sound dk))
      (all_local n.1) (fun γ => (all_thread hE n.2.1 (sound db) γ).acts)
      (sound da) (sound db) (ia n.1) (ib n.2.1) (ik n.2.2)
  | @case _ _ _ _ _ _ v _ _ _ _ ia ib =>
    intro γ w hw
    simp only [STm.den, serialS, RTm.den]
    cases hv : I.val v γ with
    | inl x => exact ia n.1 (γ, x) w ⟨hw, hv⟩
    | inr y => exact ib n.2 (γ, y) w ⟨hw, hv⟩
  | iter da ia =>
    exact image_iter_of hE hI hW _ (agree_iter_terms hE hI hW progress _ n (sound da))
      (sound da) (ia n)
  | conseq _ hp ih => exact fun γ => (ih n γ).mono (hp γ)
  | narrow _ _ ih => exact ih n
  | frame _ F ih => exact fun γ => (ih n γ).frame (F.sat γ)
  | or _ _ ih ih' => exact fun γ w hw => hw.elim (ih n γ w) (ih' n γ w)
  | bot => exact fun _ _ hw => hw.elim

end Silmaril.SSA.SpawnLaws.Proofs
