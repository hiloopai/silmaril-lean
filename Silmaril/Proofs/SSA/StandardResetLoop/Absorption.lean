module

public import Silmaril.Proofs.SSA.StandardResetLoop.Ghost

/-! Both marking and banning are upward closed under havoc absorption.
Adapted from Neel Krishnaswami’s Ref/GhostLaws and Silmaril’s StandardReset. -/

@[expose] public noncomputable section
namespace SSA.StandardResetLoop.Proofs
open StandardReset
open Ref Nom SepAlg Machine
variable {Γ : Ctx sig} {l : sig.LTy}

theorem AR.exhaleInhale {P F : Assn I Γ} (h : ∀ γ, (P.sat γ).Subsingleton) (r : RTm I Γ l .reg) :
    AR (RTm.havoc P r) r (P.star F) := fun γ => by
  rw [RTm.den_havoc]
  let c := I.havocT ((P.wk (A := U)).fam γ)
  have p : Plain c := Plain.bind (plain_exhale _ _) fun _ => Plain.op (free_unique fun _ => h γ)
  have a := AgreeReg.exhaleInhale (F := F) equivariant noInvent w1 h (RTm.exit .unit) γ
  rw [RTm.den_havoc,RTm.den_exit] at a
  change I.M.Agree (c.bind Tree.ret) (Tree.ret (PUnit.unit : I.ty U)) _ at a
  rw [Tree.bind_ret] at a
  exact Same.cancel (f := fun _ => r.den γ) p a (supports_havocT P γ)
    (supports_ret_val .unit γ) (u := supp γ) (fun π hp _ => r.supports_den γ π hp)

theorem marks (Q : Assn I Γ) (γ : I.env Γ) :
    Mark (inh U ((Q.wk (A := U)).fam γ)) ↔ Spread (Q.sat γ) :=
  mark_unit _

private theorem uptake {X : Type} (F : Fam ℕ (I.ty U) W) {i j k} {c : I.T X}
    (h : Script c (next (inh U F) i) k j) :
    Script ((I.havocT F).bind fun _ => c) i (¬ Banned (inh U F) ∧ k) j := by
  unfold Model.havocT
  rw [Tree.bind_assoc]
  have a := (plain_exhale U F i).bind fun _ => (Script.op (inh U F) i).bind fun _ => h
  rw [true_and] at a
  exact a

private theorem monotone_test (P Q : Assn I Γ) (γ : I.env Γ) (e : Q.Entails P) :
    (Mark (inh U (Q.wk.fam γ)) → Mark (inh U (P.wk.fam γ))) ∧
    (Banned (inh U (Q.wk.fam γ)) → Banned (inh U (P.wk.fam γ))) := by
  have m : Mark (inh U (Q.wk.fam γ)) → Mark (inh U (P.wk.fam γ)) := by
    rw [marks,marks]
    exact fun h => spread_mono h (e γ)
  refine ⟨m,?_⟩
  rintro ⟨h,F,k,w,p,z,hz⟩
  cases k
  exact ⟨m h,_,rfl,w,e γ p,z,hz⟩

theorem AR.absorb {J : LTyR I Γ l} {P P' R : Assn I Γ} {r : RTm I Γ l .reg}
    {ε : Fx} (hp : P'.Entails P) (hd : ∀ γ, ((P.wk (A := U)).fam γ).Determinate)
    (ht : ValidReg .part J (RTm.havoc P' (RTm.havoc P r)) R ε) :
    AR (RTm.havoc P' (RTm.havoc P r)) (RTm.havoc P r) R := fun γ => by
  let u : RTm I Γ (.arr U) .reg := RTm.exit .unit
  let a := RTm.havoc P u
  let b := RTm.havoc P' a
  have ht' : ∀ γ, ((P'.wk (A := U)).fam γ).Determinate :=
    fun γ _ _ _ _ _ _ _ j k a b => hd γ j k (hp γ a) (hp γ b)
  let L : LTyR I Γ (.arr U) := .arr U .top .none
  have du : Der sg E (.reg .part L u (Assn.top.star P) Fx.none) :=
    (Der.app (L := L) Der.stoup .unit (Fx.le_none _)).conseq (fun _ _ _ => trivial)
  have da := ResourceLaws.havoc_typed (BaseStructure.heapSubst ℕ) hd du
  have sub : (Assn.top.star P').Entails (Assn.top.star P) :=
    fun γ _ ⟨w,h,t,s,j⟩ => ⟨w,h,t,hp γ s,j⟩
  have db := ResourceLaws.havoc_typed (BaseStructure.heapSubst ℕ) ht' (da.conseq sub)
  have vb := nominal_sound db
  have eq := AgreeReg.havocAbsorb equivariant noInvent w1 Std.w2 hp hd vb γ
  let A := inh U (P.wk.fam γ)
  let B := inh U (P'.wk.fam γ)
  have hc (i) : Script (a.den γ) i (¬ Banned A) (next A i) := by
    unfold a
    rw [RTm.den_havoc]
    have k := uptake (i := i) (P.wk.fam γ) (Script.ret (PUnit.unit : I.ty U) (next A i))
    rw [and_true] at k
    exact k
  have hb (i) : Script (b.den γ) i (¬ Banned A) (next A i) := by
    obtain ⟨hm,hn⟩ := monotone_test P P' γ hp
    change Mark B → Mark A at hm
    change Banned B → Banned A at hn
    have hbit : next A (next B i) = next A i := by unfold next; split <;> simp_all
    have hban : (¬ Banned B ∧ ¬ Banned A) = (¬ Banned A) := propext ⟨And.right,fun k => ⟨mt hn k,k⟩⟩
    unfold b
    rw [RTm.den_havoc,←hbit,←hban]
    exact uptake _ (hc _)
  have close : Same (b.den γ) (a.den γ) (R.sat γ) := by
    intro v hv g w hj
    have nf := ((ht γ).triple v hv g w hj).1
    rw [RTm.den_havoc] at nf
    have hm := withGhost_equivariant (El := TyDen I.base) equivariant
    have ne : ¬ I.M.Faults (I.exhale U ((P'.wk (A := U)).fam γ)) w :=
      not_faults_of_bind hm (sd := supp γ) (fun π he _ => supports_inhale P'.wk γ π he)
        (not_faults_of_bind hm (sd := supp γ) (fun π he _ => (RTm.havoc P r).supports_den γ π he) nf)
    have nonempty : (exhaleSet ((P'.wk (A := U)).fam γ) w).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro e
      apply ne
      apply faults_op_iff.mpr
      change orFault (exhaleSet ((P'.wk (A := U)).fam γ) w) = none
      unfold orFault
      simp only [e,↓reduceIte]
    obtain ⟨_,_,f,p,hj',h',_⟩ := nonempty
    have h : w ∈ (Assn.top.star P').sat γ := ⟨f,p,trivial,h',hj'⟩
    have he := ((out_eq_iff'.mp (eq w h _ w (join_emp _))).2 ((vb γ).triple w h _ w (join_emp _)).1).1
    refine ⟨iff_of_false ((hb false).1 w) ((hc false).1 w),?_⟩
    intro i D Z s
    rw [(hb i).2,(hc i).2]
    exact and_congr_right fun _ => raw_eq (b.supports_den γ) (a.supports_den γ) he s
  have e := close.prefix
    (f := fun _ => r.den γ) (u := supp γ) (fun π h _ => r.supports_den γ π h)
  simpa only [b,a,u,RTm.den_havoc,RTm.den_exit,Tree.bind_assoc,Tree.ret_bind] using e

end SSA.StandardResetLoop.Proofs
