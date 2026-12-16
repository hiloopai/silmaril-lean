module

public import Silmaril.Proofs.SSA.StandardReset.Ghost

/-! Marking is upward closed under the original havoc-absorb premise. -/

@[expose] public noncomputable section
namespace SSA.StandardReset.Proofs
open Ref Nom SepAlg Machine
variable {Γ : Ctx sig} {l : sig.LTy}

theorem AR.exhaleInhale {P F : Assn I Γ} (h : ∀ γ, (P.sat γ).Subsingleton) (r : RTm I Γ l .reg) :
    AR (RTm.havoc P r) r (P.star F) := fun γ => by
  rw [RTm.den_havoc]
  let c := I.havocT ((P.wk (A := U)).fam γ)
  have p : Plain c := Acts.bind (plain_exhale ..) fun _ => Acts.op (free_unique fun _ => h γ)
  have a := AgreeReg.exhaleInhale (F := F) equivariant noInvent w1 h (RTm.exit .unit) γ
  rw [RTm.den_havoc,RTm.den_exit] at a
  change I.M.Agree (c.bind Tree.ret) (Tree.ret (PUnit.unit : I.ty U)) _ at a
  rw [Tree.bind_ret] at a
  exact agrees.cancel (f := fun _ => r.den γ) p a (supports_havocT P γ)
    (supports_ret_val .unit γ) (u := supp γ) (fun π hp _ => r.supports_den γ π hp)

theorem marks (Q : Assn I Γ) (γ : I.env Γ) :
    Mark (inh U ((Q.wk (A := U)).fam γ)) ↔ Spread (Q.sat γ) :=
  mark_unit _

theorem marked {X : Type} [Nominal ℕ X] (F : Fam ℕ (I.ty U) W) (i) (c : I.T X)
    (h : Mark (inh U F)) : Ends ((I.havocT F).bind fun _ => c) i true := by
  rw [Model.havocT,Tree.bind_assoc]
  refine Ends.op fun _ => Ends.op fun _ => ?_
  change Ends c (next (inh U F) _) true
  rw [next,ite_eq_left h]
  exact sticky c

private theorem uptake {X : Type} [Nominal ℕ X] (F : Fam ℕ (I.ty U) W) {i j} {c : I.T X}
    (h : Ends c (next (inh U F) i) j) : Ends ((I.havocT F).bind fun _ => c) i j := by
  rw [Model.havocT,Tree.bind_assoc]
  refine Ends.op fun _ => Ends.op fun _ => ?_
  change Ends c (next (inh U F) (next (exh U F) i)) j
  rwa [(free_exhale F).same]

private theorem next_absorb (P Q : Assn I Γ) (γ : I.env Γ) (e : Q.Entails P) (i) :
    next (inh U (P.wk.fam γ)) (next (inh U (Q.wk.fam γ)) i) = next (inh U (P.wk.fam γ)) i := by
  have m : Mark (inh U (Q.wk.fam γ)) → Mark (inh U (P.wk.fam γ)) := by
    rw [marks,marks]
    rintro ⟨h,k⟩
    refine ⟨fun s => h (fun _ a _ b => s (e γ a) (e γ b)),?_⟩
    intro n
    obtain ⟨w,hw,p,q⟩ := k n
    exact ⟨w,e γ hw,p,q⟩
  unfold next
  split <;> simp_all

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
  have hc (i) : Ends (a.den γ) i (next (inh U (P.wk.fam γ)) i) := by
    unfold a
    rw [RTm.den_havoc]
    exact uptake _ (Ends.ret _ _)
  have hb (i) : Ends (b.den γ) i (next (inh U (P.wk.fam γ)) i) := by
    unfold b
    rw [RTm.den_havoc,←next_absorb P P' γ hp i]
    exact uptake _ (hc _)
  have close : agrees (b.den γ) (a.den γ) (R.sat γ) := by
    apply by_world
    intro v hv g w hj i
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
      simp only [e,orFault,↓reduceIte]
    obtain ⟨_,_,f,p,hj',h',_⟩ := nonempty
    have h : w ∈ (Assn.top.star P').sat γ := ⟨f,p,trivial,h',hj'⟩
    exact Ends.agree (hb i) (hc i) ((vb γ).triple w h _ w (join_emp _)).1 (eq w h _ w (join_emp _))
  have e := close.prefix (b.supports_den γ) (a.supports_den γ)
    (f := fun _ => r.den γ) (u := supp γ) (fun π h _ => r.supports_den γ π h)
  simpa only [b,a,u,RTm.den_havoc,RTm.den_exit,Tree.bind_assoc,Tree.ret_bind] using e

end SSA.StandardReset.Proofs
