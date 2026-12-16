module

public import Silmaril.Proofs.SSA.ResetSeparation.Ghost

/-! Check both original havoc equations. A determinate unit assertion is
either subsingleton or precisely the two occupied tokens. -/

@[expose] public noncomputable section
namespace SSA.ResetSeparation.Proofs
open Ref Nom SepAlg Machine
variable {Γ : Ctx sig} {l : sig.LTy}

private theorem fam_eq {P P' : Assn I Γ} {γ : I.env Γ} (h : P.sat γ = P'.sat γ) :
    (P.wk (A := U)).fam γ = (P'.wk (A := U)).fam γ := by
  have eq {a b : Fam ℕ (I.ty U) Token} (h : a.sat = b.sat) : a = b := by
    cases a; cases b; cases h; rfl
  exact eq (funext fun _ => h)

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

private theorem all_colors (P : Assn I Γ) (γ : I.env Γ)
    (hp : ((P.wk (A := U)).fam γ).Determinate) (h : ¬ (P.sat γ).Subsingleton) :
    P.sat γ = Q.sat γ := by
  have no : Token.empty ∉ P.sat γ := by
    intro e
    have zero {r : Token} (hr : r ∈ P.sat γ) : r = .empty :=
      (hp (a₁ := .unit) (a₂ := .unit) (join_emp r) (join_comm (join_emp r)) e hr).2
    exact h (fun _ a _ b => (zero a).trans (zero b).symm)
  ext w
  change _ ↔ w ≠ .empty
  constructor
  · exact fun a e => no (e ▸ a)
  · intro hw
    by_contra n
    apply h
    intro a ha b hb
    cases w <;> cases a <;> cases b <;> first | rfl | contradiction

private theorem full_havoc {P : Assn I Γ} {γ : I.env Γ} (h : P.sat γ = Q.sat γ)
    (r : RTm I Γ l .reg) : (RTm.havoc P r).den γ = H (r.den γ) := by
  rw [RTm.den_havoc,fam_eq h,Model.havocT,Tree.bind_assoc]
  change ((Tree.op erase).bind fun _ => (Tree.op fill).bind fun _ => r.den γ) = _
  simp only [H,Tree.node_eq_bind]

private theorem double {X : Type} [Nominal ℕ X] {c : I.T X}
    (h : FS (H (H c))) (k : FS (H c)) (w i) :
    aux.out (H (H c)) (.at w i) = aux.out (H c) (.at w i) := by
  have eq (d) : Seen (H (H c)) w i d ↔ Seen (H c) w i d := by
    simp only [seen_H h,seen_H k]
    constructor
    · rintro ⟨p,_,j,_,a,_,v,n,q,b,e⟩
      exact ⟨p,v,n,q,(reset_idem i n).mp ⟨j,a,b⟩,e⟩
    · rintro ⟨p,v,n,q,b,e⟩
      obtain ⟨j,a,b⟩ := (reset_idem i n).mpr b
      exact ⟨p,v,j,q,a,q,v,n,q,b,e⟩
  have hd : aux.Diverges (H (H c)) (.at w i) ↔ aux.Diverges (H c) (.at w i) := eq none
  have he (D x v) : aux.Exits (H (H c)) (.at w i) D x v ↔ aux.Exits (H c) (.at w i) D x v :=
    eq (some (D,x,v))
  simp only [Machine.out,safe,↓reduceIte,hd,he]

theorem AR.absorb {J : LTyR I Γ l} {P P' R : Assn I Γ} {r : RTm I Γ l .reg}
    {ε : Fx} (hp : P'.Entails P) (hd : ∀ γ, ((P.wk (A := U)).fam γ).Determinate)
    (ht : ValidReg .part J (RTm.havoc P' (RTm.havoc P r)) R ε) :
    AR (RTm.havoc P' (RTm.havoc P r)) (RTm.havoc P r) R := fun γ => by
  let v := RTm.havoc P r
  by_cases ss : (P'.sat γ).Subsingleton
  · let C : Assn I Γ := ⟨fun _ => P'.sat γ,fun _ _ _ h => h⟩
    have eq : (RTm.havoc P' v).den γ = (RTm.havoc C v).den γ := by
      rw [RTm.den_havoc P' v,RTm.den_havoc C v,fam_eq (P := P') (P' := C) (γ := γ) rfl]
    apply by_world
    intro a ha g w hj i
    have nf := ((ht γ).triple a ha g w hj).1
    rw [RTm.den_havoc] at nf
    have hm := withGhost_equivariant (El := TyDen I.base) equivariant
    have ne : ¬ I.M.Faults (I.exhale U ((P'.wk (A := U)).fam γ)) w :=
      not_faults_of_bind hm (sd := supp γ) (fun π he _ => supports_inhale P'.wk γ π he)
        (not_faults_of_bind hm (sd := supp γ) (fun π he _ => v.supports_den γ π he) nf)
    have nonempty : (exhaleSet ((P'.wk (A := U)).fam γ) w).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro e
      apply ne
      apply faults_op_iff.mpr
      change orFault (exhaleSet ((P'.wk (A := U)).fam γ) w) = none
      simp only [e,orFault,↓reduceIte]
    obtain ⟨_,_,f,p,hj',h',_⟩ := nonempty
    change aux.out ((RTm.havoc P' v).den γ) _ = _
    rw [eq]
    exact AR.exhaleInhale (P := C) (F := .top) (fun _ => ss) v γ .empty _
      ⟨w,w,i,⟨p,f,h',trivial,join_comm hj'⟩,join_emp _,rfl⟩ _ _ (join_emp _)
  have hp' : ((P'.wk (A := U)).fam γ).Determinate :=
    fun _ _ _ _ _ _ _ j k a b => hd γ j k (hp γ a) (hp γ b)
  have e := full_havoc (all_colors P' γ hp' ss) (RTm.havoc P r)
  have f := full_havoc (all_colors P γ (hd γ) (fun s => ss (fun _ a _ b => s (hp γ a) (hp γ b)))) r
  have fs (u : RTm I Γ l .reg) : FS (u.den γ) :=
    ⟨supp γ,u.supports_den γ,Finset.disjoint_empty_left _⟩
  rw [f] at e
  rw [e,f]
  exact by_world fun _ _ _ w _ i => double (e ▸ fs _) (f ▸ fs _) w i

end SSA.ResetSeparation.Proofs
