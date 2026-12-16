module

public import Silmaril.Proofs.SSA.StandardReset.Replacement

/-! Lift effect predicates through the test. See Neel Krishnaswami's Run/Behave. -/

@[expose] public noncomputable section

namespace SSA.StandardReset.Proofs
open Ref Nom SepAlg Machine
open scoped Pointwise

variable {X Y : Type} [Nominal ℕ X] [Nominal ℕ Y]

/-- Every effect predicate implies a nonempty observation and preservation
of the bit on every finite exit. -/
def Progress (c : I.T X) (w : W) (i : Bool) : Prop :=
  (aux.Diverges c (.at w i) ∨ ∃ o, aux.ExitsTo c (.at w i) o) ∧
  ∀ D x v, aux.Exits c (.at w i) D x v → ∃ r, v = .at r i

def Good (c : I.T X) (P : Set W) : Prop :=
  ∀ h ∈ P, ∀ g w, Join h g w → ∀ i, Progress c w i

def G (j : Judg I E) : Prop :=
  match j with
  | .reg _ _ r P ε => ∀ γ p, (E.fx ε).has p → Good (r.den γ) (P.sat γ)
  | .lab _ _ t M => ∀ γ x p, (M.fx x).has p → Good (t.den γ x) (M.at γ x)
  | .eqReg .. | .eqLab .. => Test j

theorem Good.keep {c : I.T X} {P} (h : Good c P) : keep c (pre P) := by
  rintro w i ⟨a,g,b,j,hp,hj,e⟩
  obtain ⟨rfl,rfl⟩ := World.at.inj e
  exact (h a hp g w hj i).2

theorem Progress.agree {c d : I.T X} {w i} (hc : Progress c w i)
    (h : aux.out c (.at w i) = aux.out d (.at w i)) : Progress d w i := by
  obtain ⟨he,hv⟩ := (out_eq_iff'.mp h).2 (safe _ _)
  refine ⟨hc.1.imp hv.mp (fun h => h.imp fun o ho => (he o).mp ho),?_⟩
  intro D x v hx
  obtain ⟨_,_,_,hy,eq⟩ := (he _).mpr ⟨_,_,_,hx,rfl⟩
  obtain ⟨r,rfl⟩ := hc.2 _ _ _ hy
  obtain ⟨q,e,_⟩ := projectRes eq
  exact ⟨q,e⟩

theorem Good.agree {c d : I.T X} {P} (hc : Good c P) (h : agrees c d P) : Good d P :=
  fun a hp g w j i => (hc a hp g w j i).agree (h _ ⟨a,g,w,i,hp,j,rfl⟩ _ _ (join_emp _))

theorem Good.mono {c : I.T X} {P P'} (h : Good c P) (e : P' ⊆ P) : Good c P' :=
  fun a hp => h a (e hp)

theorem Good.frame {c : I.T X} {P} (h : Good c P) (F) : Good c (star P F) := by
  rintro _ ⟨a,b,hp,_,hj⟩ g w k i
  obtain ⟨bg,_,j⟩ := join_assoc hj k
  exact h a hp bg w j i

theorem Good.ret (x : X) (P) : Good (Tree.ret x) P := by
  intro _ _ _ w _ i
  exact ⟨.inr ⟨_,_,_,_,.ret _ _,rfl⟩,fun _ _ _ h => Plain.keeps (Acts.ret _ _) h⟩

theorem Progress.det {c : I.T X} {w i} (hc : Progress c w i)
    (h : I.M.OneOut c w) : aux.OneOut c (.at w i) := by
  refine ⟨safe _ _,?_⟩
  rcases hc.1 with d|⟨o,D,x,v,hx,rfl⟩
  · have dv := divergence_projects d
    rcases h.2 with ⟨_,hw⟩|⟨_,_,h,_⟩
    · refine .inl ⟨d,?_⟩
      rintro _ ⟨_,_,_,hz,_⟩
      obtain ⟨_,_,_,he⟩ := exits_project hz
      exact hw _ ⟨_,_,_,he,rfl⟩
    · exact (h dv).elim
  · obtain ⟨r,rfl⟩ := hc.2 _ _ _ hx
    have ex := project_exitsTo ⟨_,_,_,hx,rfl⟩
    rcases h.2 with ⟨_,hw⟩|⟨_,_,hd,hu⟩
    · exact (hw _ ex).elim
    refine .inr ⟨_,⟨_,_,_,hx,rfl⟩,fun h => hd (divergence_projects h),?_⟩
    rintro _ ⟨_,_,_,hy,rfl⟩
    obtain ⟨s,rfl⟩ := hc.2 _ _ _ hy
    exact liftRes ((hu _ (project_exitsTo ⟨_,_,_,hy,rfl⟩)).trans (hu _ ex).symm) i

theorem Progress.ro {c : I.T X} {w i} (hc : Progress c w i)
    (h : I.M.RoOut c w) : aux.RoOut c (.at w i) := by
  obtain ⟨safe,h'|⟨o,ho,hd,hu⟩⟩ := hc.det h.oneOut
  · exact ⟨safe,.inl h'⟩
  obtain ⟨D,x,v,hx,rfl⟩ := ho
  obtain ⟨_,rfl⟩ := hc.2 _ _ _ hx
  have he := project_exitsTo ⟨_,_,_,hx,rfl⟩
  rcases h.2 with ⟨_,h⟩|⟨y,_,_,h⟩
  · exact (h _ he).elim
  have eq := liftRes (h _ he) i
  exact ⟨safe,.inr ⟨y,⟨_,_,_,hx,eq.symm⟩,hd,fun o e => (hu o e).trans eq⟩⟩

theorem Good.psi {c : I.T X} {P π D} (hc : Good c P) (h : I.M.Psi π D c P) :
    aux.Psi π D c (pre P) := by
  cases π <;> rintro _ ⟨a,g,w,i,hp,hj,rfl⟩ f v (⟨e,_⟩|⟨rfl,rfl⟩)
  all_goals try {cases e}
  · exact (hc a hp g w hj i).ro (h a hp g w hj)
  · exact (hc a hp g w hj i).det (h a hp g w hj)
  · refine ⟨safe _ _,(hc a hp g w hj i).1,?_⟩
    intro D' x v he hs
    obtain ⟨r,j,rfl,he'⟩ := exits_project he
    have hD : Disjoint D' (D ∪ supp a ∪ supp g) := by
      simpa only [world_supp,emp_supp,w1 _ _ _ hj, Finset.union_empty,Finset.union_assoc] using hs
    obtain ⟨u,hg,hu⟩ := (h a hp g w hj).2.2 _ _ _ he' hD
    refine ⟨_,join_emp _,?_⟩
    rw [supp_prod,world_supp,world_supp,w1 _ _ _ hj,w1 _ _ _ hg]
    rw [supp_prod] at hu
    intro b hb
    have h := @hu b
    simp only [Finset.mem_union] at hb h ⊢
    tauto

theorem valid_of_good {m ε D P J f} {c : I.T X}
    (d : I.M.HoldsL m ε D c P J f) (h : ∀ π, ε.has π → Good c P) : valid m ε D c P J f := by
  refine ⟨⟨typed d.1,fun π hp => ⟨(h π hp).psi (d.2 π hp).1,?_⟩⟩,
    fun hp => (h .nb hp).keep⟩
  have eq : post (Fx.restr J f π) = Fx.restr (post J) f π := by
    ext ⟨x,v⟩
    exact ⟨fun ⟨a,g,w,i,⟨ha,hp⟩,j,e⟩ => ⟨⟨a,g,w,i,ha,j,e⟩,hp⟩,
      fun ⟨⟨a,g,w,i,ha,j,e⟩,hp⟩ => ⟨a,g,w,i,⟨ha,hp⟩,j,e⟩⟩
  rw [←eq]
  exact triple (d.2 π hp).2

theorem to_test {j} (h : Der sg E j) (p : G j) : Test j := by
  have d := nominal_sound h
  cases j with
  | reg => exact fun γ => valid_of_good (d γ) (p γ)
  | lab => exact fun γ x => valid_of_good (d γ x) (p γ x)
  | eqReg | eqLab => exact p

theorem Good.bind {c : I.T X} {d : X → I.T Y} {P J} {s t u : Finset ℕ}
    (hc : Supports (↑s : Set ℕ) c) (hd : FunSupports (↑t : Set ℕ) d)
    (hJ : Supports (↑u : Set ℕ) J) (ht : I.M.Triple c P J)
    (pc : Good c P) (pd : ∀ x, Good (d x) {h | (x,h) ∈ J}) : Good (c.bind d) P := by
  intro h hp g w hj i
  have pr := pc h hp g w hj i
  have next {D x v} (hx : aux.Exits c (.at w i) D x v) (hD : Disjoint D (supp g ∪ u)) :
      ∃ r, v = .at r i ∧ Progress (d x) r i := by
    obtain ⟨r,rfl⟩ := pr.2 _ _ _ hx
    obtain ⟨v,j,eq,he⟩ := exits_project hx
    obtain ⟨rfl,rfl⟩ := World.at.inj eq
    obtain ⟨p,k,hk⟩ := ht.exits hJ hp hj he hD
    exact ⟨r,rfl,pd x p hk g r k i⟩
  constructor
  · rcases pr.1 with p|⟨_,_,_,_,hx,_⟩
    · exact .inl (p.bind_left aux_equivariant hd)
    obtain ⟨D,x,v,he,_,hD⟩ := hx.exists_rep_disjoint aux_equivariant ((supp g ∪ u) ∪ t)
    obtain ⟨hu,hv⟩ := Finset.disjoint_union_right.mp hD
    obtain ⟨r,rfl,hh⟩ := next he hu
    rcases hh.1 with dv|⟨_,_,_,_,he',_⟩
    · exact .inl (Diverges.bind_right hd he hv dv)
    · exact .inr ⟨_,_,_,_,he.bind hd hv he',rfl⟩
  · intro D x v hx
    obtain ⟨_,_,_,_,_,_,h₁,h₂,hD,eq⟩ := hx.of_bind aux_equivariant hc (supp g ∪ u)
    obtain ⟨_,rfl,hh⟩ := next h₁ (hD.mono_left Finset.subset_union_left)
    obtain ⟨r,rfl⟩ := hh.2 _ _ _ h₂
    obtain ⟨q,e,_⟩ := projectRes eq
    exact ⟨q,e⟩

def pin (i : Bool) (J : Set (X × W)) : Set (X × World) :=
  {p | p ∈ post J ∧ ∃ r, p.2 = .at r i}

theorem pin_support (i) {J : Set (X × W)} {s : Set ℕ} (h : Supports s J) :
    Supports s (pin i J) := by
  intro π hp
  ext ⟨x,v⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change (π⁻¹ • (x,v) ∈ post J ∧ ∃ r, π⁻¹ • v = .at r i) ↔ _
  rw [←Set.mem_smul_set_iff_inv_smul_mem, post_support h π hp]
  cases v with
  | emp => rfl
  | «at» w j =>
    exact and_congr_right fun _ => ⟨fun ⟨_,e⟩ => ⟨w,congrArg _ (World.at.inj e).2⟩,
      fun ⟨_,e⟩ => ⟨π⁻¹ • w,congrArg _ (World.at.inj e).2⟩⟩

theorem Good.dagger {c : X → I.T (Y ⊕ X)} {K : Set (Y × W)} {J : Set (X × W)}
    {s t u : Finset ℕ} (hc : FunSupports (↑s : Set ℕ) c)
    (hK : Supports (↑t : Set ℕ) K) (hJ : Supports (↑u : Set ℕ) (sumPost K J))
    (ht : ∀ x, I.M.Triple (c x) {h | (x,h) ∈ J} (sumPost K J))
    (pc : ∀ x, Good (c x) {h | (x,h) ∈ J}) (x) : Good (Tree.dagger c x) {h | (x,h) ∈ J} := by
  intro h hp g w hj i
  have e : sumPost (pin i K) (pin i J) = pin i (sumPost K J) := by
    ext ⟨z,v⟩; cases z <;> rfl
  have hs := e.symm ▸ pin_support i hJ
  have body (x) : aux.Triple (c x) {v | (x,v) ∈ pin i J}
      (sumPost (pin i K) (pin i J)) := by
    rw [e]
    rintro _ ⟨⟨a,g,w,j,ha,hj,rfl⟩,_,hk⟩ _ _ (⟨bad,_⟩|⟨rfl,rfl⟩)
    · cases bad
    have eq := (World.at.inj hk).2
    subst j
    refine ⟨safe _ _,?_⟩
    intro D y v h
    obtain ⟨D',y',v',h',eq,hd⟩ := h.exists_rep_disjoint aux_equivariant u
    obtain ⟨r,rfl⟩ := (pc x a ha g w hj i).2 _ _ _ h'
    have hi : World.at w i ∈ pre {h | (x,h) ∈ J} := ⟨a,g,w,i,ha,hj,rfl⟩
    obtain ⟨z,k,hz⟩ := (triple (ht x)).exits (post_support hJ) hi (join_emp _) h'
      (by change Disjoint D' (supp World.emp ∪ u); rwa [emp_supp,Finset.empty_union])
    have zz := join_func k (join_emp z)
    subst z
    exact ⟨D',y',_,_,eq,by rw [emp_supp]; exact Finset.disjoint_empty_right _,
      ⟨u,pin_support i hJ,hd⟩,join_emp _,hz,r,rfl⟩
  have init : (x,World.at w i) ∈ pin i J := ⟨⟨h,g,w,i,hp,hj,rfl⟩,w,rfl⟩
  constructor
  · by_cases hx : ∃ o, aux.ExitsTo (Tree.dagger c x) (.at w i) o
    · exact .inr hx
    refine .inl (dagger_nonempty aux_equivariant hc hs body ?_ init (join_emp _) (not_exists.mp hx))
    rintro y _ _ _ ⟨⟨a,g,v,j,ha,hj,rfl⟩,_⟩ (⟨bad,_⟩|⟨_,rfl⟩)
    · cases bad
    exact (pc y a ha g v hj j).1
  · intro D y v h
    have H := Triple.dagger aux_equivariant hc (pin_support i hK) hs body x
    obtain ⟨_,_,_,_,eq,_,_,hj,_,r,hr⟩ := (H _ init _ _ (join_emp _)).2 _ _ _ h
    have k := join_func hj (join_emp _)
    dsimp only at hr
    rw [k,hr] at eq
    obtain ⟨q,e,_⟩ := projectRes eq
    exact ⟨q,e⟩

end SSA.StandardReset.Proofs
