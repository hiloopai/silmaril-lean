module

public import Silmaril.Proofs.SSA.ResetSeparation.Shadow

/-! Transport Neel Krishnaswami's general machine simulation to the test.
See the public source notice and the port's Ref/Sim and Run/Sim.
-/

@[expose] public noncomputable section

namespace SSA.ResetSeparation.Proofs
open Ref Nom SepAlg
open scoped Pointwise

theorem aux_w1 : NomSepAlg.W1 ℕ World := by
  intro a b c _
  simp only [world_supp, Finset.empty_union]

theorem token_supp (w : Token) : supp (𝔸 := ℕ) w = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))

theorem act_special {a w i x r j} (h : act a w i x r j) : Special a :=
  h.imp And.left (fun k => k.imp And.left And.left)

theorem aux_noInvent : aux.NoInvent := by
  intro a v O e o ho
  obtain rfl := Option.some.inj e
  rcases ho with ⟨w,i,x,r,j,rfl,⟨h,rfl⟩ | ⟨_,_,_,_,D,O,h,k,rfl⟩⟩
  · rw [Res.supp_mk, supp_prod, special_supp (act_special h), world_supp,
      Finset.empty_union, Finset.empty_sdiff]
    exact Finset.empty_subset _
  · have n := Machine.withGhost_noInvent (El := TyDen I.base) noInvent w1 a w O h _ k
    simpa only [Res.supp_mk, supp_prod, world_supp, token_supp] using n

theorem fixed (π : FinPerm ℕ) {a : A} (ha : Special a) : π • a = a := by
  rcases ha with rfl | rfl | rfl <;>
    exact ActSig.Act.ext rfl (heq_of_eq (Assn.fam_smul (Γ := []) Q π .unit))

private theorem fixed_iff (π : FinPerm ℕ) (a b : A) (h : π • b = b) :
    π • a = b ↔ a = b := by
  constructor
  · intro e; exact smul_left_cancel π (e.trans h.symm)
  · rintro rfl; exact h

private theorem act_perm (π : FinPerm ℕ) {a w i x r j} (h : act a w i x r j) :
    act (π • a) w i (π • x : I.sig.R a) r j := by
  have ha := act_special h
  have hx : π • x = x := smul_eq_of_fixes_supp (by simp [special_supp ha])
  rcases h with ⟨he,h⟩|⟨he,h⟩|⟨he,h,h',b,k,v⟩
  · exact .inl ⟨(fixed π ha).trans he,h⟩
  · exact .inr (.inl ⟨(fixed π ha).trans he,h⟩)
  · exact .inr (.inr ⟨(fixed π ha).trans he,h,h',b,(heq_of_eq hx).trans k,v⟩)

def outcomes (a : A) (v : World) := (aux.step a v).getD ∅

private theorem perm (π : FinPerm ℕ) (a : A) (v : World)
    (o : Res ℕ (I.sig.R a × World)) (ho : o ∈ outcomes a v) :
    π • o ∈ outcomes (π • a) v := by
  rcases ho with ⟨w,i,x,r,j,rfl,⟨h,rfl⟩ | ⟨ne,nf,ns,ij,D,O,h,k,rfl⟩⟩
  · refine ⟨w,i,π • x,r,j,rfl,.inl ⟨act_perm π h,?_⟩⟩
    rw [Res.smul_mk, Finset.map_empty]
    rfl
  · refine ⟨w,i,π • x,r,j,rfl,.inr ⟨?_,?_,?_,ij,D.map π.toEmbedding,(π • ·) '' O,?_,?_,?_⟩⟩
    · exact mt (fixed_iff π a _ (fixed π (.inl rfl))).mp ne
    · exact mt (fixed_iff π a _ (fixed π (.inr (.inl rfl)))).mp nf
    · exact mt (fixed_iff π a _ (fixed π (.inr (.inr rfl)))).mp ns
    · exact (Machine.withGhost_equivariant (El := TyDen I.base) equivariant π a w).trans
        (congrArg _ h)
    · exact ⟨_,k,rfl⟩
    · rfl

theorem aux_equivariant : aux.Equivariant := by
  rintro π ⟨k,x⟩ v
  change some (outcomes ⟨k,π • x⟩ v) = some ((π • ·) '' outcomes ⟨k,x⟩ v)
  congr 1
  ext o
  constructor
  · intro ho
    have hh := perm π⁻¹ ⟨k,π • x⟩ v o ho
    change π⁻¹ • o ∈ outcomes ⟨k,π⁻¹ • π • x⟩ v at hh
    rw [inv_smul_smul] at hh
    exact ⟨_,hh,smul_inv_smul _ _⟩
  · rintro ⟨y,hy,rfl⟩
    exact perm π ⟨k,x⟩ v y hy

variable {Γ : Ctx sig} {l k k' k'' : sig.LTy}

theorem support_post (g : Token) (J : LTyR I Γ k) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) (post g (J.post γ)) := by
  intro π hp
  ext ⟨x,v⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change v ∈ pre g (J.at γ (π⁻¹ • x)) ↔ v ∈ pre g (J.at γ x)
  have e : J.at γ (π⁻¹ • x) = J.at γ x := by
    ext h
    change (π⁻¹ • (x,h)) ∈ J.post γ ↔ (x,h) ∈ J.post γ
    rw [←Set.mem_smul_set_iff_inv_smul_mem, J.supports_post γ π hp]
  rw [e]

theorem post_prod (g : Token) (K : LTyR I Γ k) (J : LTyR I Γ k') (γ : I.env Γ) :
    post g ((K.prod J).post γ) = sumPost (post g (K.post γ)) (post g (J.post γ)) := by
  ext ⟨z,w⟩
  cases z <;> rfl

theorem one_round {m} {φ : Fx} {K : LTyR I Γ k} {J : LTyR I Γ k'}
    {u : RTm I Γ k (.lab k')} (h : Test (.lab m (K.set Fx.one) u (J.set φ)))
    (γ : I.env Γ) (g : Token) (x : I.lab k') :
    aux.Holds m φ (supp γ ∪ supp x) (u.den γ x) (pre g (J.at γ x)) (post g (K.post γ)) := by
  have d := (h γ x g).1.holds
  simpa only [LTyR.fx_set_apply,LTyR.at_set,LTyR.post_set] using d

/-- Both cases of the original simulation rule preserve the test, for
arbitrary simulators, label products, name-bearing parameters and handlers.
This adapts Krishnaswami's Ref.AgreeLab.fixSim to explicit visible frames. -/
theorem simulation {m₁ m₂ : Mode} {φ φ' φh : Fx}
    {K : LTyR I Γ k} {M : LTyR I Γ k'} {N : LTyR I Γ k''} {J : LTyR I Γ l}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
    {u : RTm I Γ (.prod k k'') (.lab k'')} {h : RTm I Γ k'' (.lab k')}
    (ht : Test (.lab m₁ ((K.prod M).set Fx.one) t (M.set φ)))
    (hu : Test (.lab m₂ ((K.prod N).set Fx.one) u (N.set φ')))
    (hh : Test (.lab .tot (N.set Fx.one) h (M.set φh)))
    (side : φh.det ∨ (φ.det ∧ φ'.nb))
    (square : Test (.eqLab (.prod K N) (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst u) M)) :
    Test (.eqLab J (.fix s t) (h.ssubst (.fix s u)) M) := by
  intro γ e g
  have ht := one_round ht γ g
  have hu := one_round hu γ g
  have hh := one_round hh γ g
  rw [post_prod] at ht hu
  have hmd := FunSupports.bind (h.funSupports_den γ) (FunSupports.dagger (u.funSupports_den γ))
  rw [Set.union_self] at hmd
  have e0 : (h.ssubst (.fix s u)).den γ e =
      Tree.bind (Tree.bind (h.den γ e) (Tree.dagger (u.den γ))) (s.den γ) := by
    rw [RTm.den_ssubst]
    exact (Tree.bind_assoc ..).symm
  change aux.Agree (Tree.bind (Tree.dagger (t.den γ) e) (s.den γ)) _ _
  rw [e0]
  refine Machine.Agree.prefix aux_equivariant aux_noInvent
    ((FunSupports.dagger (t.funSupports_den γ)).apply e) (hmd.apply e) (s.funSupports_den γ) ?_
  intro v hv f w hj
  let D : Finset ℕ := supp γ ∪ supp f ∪ supp e
  have sub : (↑(supp (𝔸 := ℕ) γ) : Set ℕ) ⊆ ↑D := Finset.coe_subset.mpr
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have supports {a : sig.LTy} (T : LTyR I Γ a) : Supports (↑D : Set ℕ) (post g (T.post γ)) :=
    fun π hp => support_post g T γ π fun b hb => hp b (sub hb)
  have F : aux.SimHyp (t.den γ) (u.den γ) (h.den γ) (post g (K.post γ)) (post g (M.post γ))
      (post g (N.post γ)) f D :=
    { hE := aux_equivariant
      hI := aux_noInvent
      cs := (t.funSupports_den γ).mono sub
      ds := (u.funSupports_den γ).mono sub
      ms := (h.funSupports_den γ).mono sub
      gs := Finset.subset_union_right.trans Finset.subset_union_left
      QI := post_prod .. ▸ supports (.prod K M)
      QJ := post_prod .. ▸ supports (.prod K N)
      Is := supports M
      Js := supports N
      hc := fun x => (ht x).triple
      hd := fun z => (hu z).triple
      hm := fun x => (hh x).1
      sim := fun x => by
        have d := square γ x g
        rw [RTm.den_sim_left,RTm.den_ssubst] at d
        exact d }
  refine F.out_eq (supports K) ?_ Finset.subset_union_right hv hj
  rcases side with hd | ⟨hd,hn⟩
  · exact F.stepT_fun fun x r ⟨a,j,p⟩ => (hh x).2.2.1 hd a p f r j
  · exact F.stepT_det (fun x r ⟨a,j,p⟩ => (ht x).2.2.1 hd a p f r j)
      fun x r ⟨a,j,p⟩ => ((hu x).2.2.2 hn a p f r j).2.1

end SSA.ResetSeparation.Proofs
