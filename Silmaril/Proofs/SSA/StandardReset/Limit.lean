module

public import Silmaril.Proofs.SSA.StandardReset.Obstruction
public import Silmaril.SSA.ResetReflection.Thms

/-! For the M9 square the only remaining simulation test is forward
divergence. Adapted from Neel Krishnaswami's Run/Sim and Ref/Sim. -/

@[expose] public noncomputable section
namespace SSA.StandardReset.Proofs
open Nom SepAlg Machine Ref Silmaril.SSA.FixIgnores
open scoped Pointwise

section Square
variable {Ω X Y : Type} [NomSepAlg ℕ Ω] [Nominal ℕ X] [Nominal ℕ Y]
  {B : Machine ℕ I.sig Ω} {c d : X → I.T (Y ⊕ X)} {m : X → I.T X}
  {K : Set (Y × Ω)} {J : Set (X × Ω)} {g : Ω} {D : Finset ℕ}

theorem simulation_iff (H : B.SimHyp c d m K J J g D) (ks : Supports (↑D : Set ℕ) K)
    {x : X} (hx : supp x ⊆ D) {h w : Ω} (hh : (x,h) ∈ J) (hj : Join h g w) :
    B.out (Tree.dagger c x) w = B.out ((m x).bind (Tree.dagger d)) w ↔
    (B.Diverges (Tree.dagger c x) w → B.Diverges ((m x).bind (Tree.dagger d)) w) := by
  have good : B.SimGood J g x w := ⟨h,hj,hh⟩
  have nf := (Triple.dagger H.hE H.cs ks H.QI H.hc x h hh g w hj).1
  have nf' := (Triple.bind H.hE (H.ms.apply x) H.Js ks (H.hm x).1
    (fun z => Triple.dagger H.hE H.ds ks H.QJ H.hd z) h hh g w hj).1
  refine ⟨fun e => ((out_eq_iff'.mp e).2 nf).2.mp, fun div => ?_⟩
  refine out_eq_iff'.mpr ⟨iff_of_false nf nf',fun _ => ⟨fun _ => ⟨?_,?_⟩,div,H.div_left good⟩⟩
  · rintro ⟨B,y,v,e,rfl⟩
    obtain ⟨_,_,_,r,eq⟩ := e.rounds H.hE H.cs (Finset.union_subset (Finset.Subset.refl D) hx)
    rw [eq]
    exact H.exits_right r x rfl good
  · rintro ⟨B,y,v,e,rfl⟩
    obtain ⟨F,z,_,_,_,_,p,q,hd,eq⟩ := e.of_bind H.hE (H.ms.apply x) D
    obtain ⟨_,_,_,r,eq'⟩ := q.rounds (D := D ∪ supp z) H.hE H.ds
      (Finset.union_subset_union_left (Finset.Subset.refl D))
    rw [eq, ← Res.nu_mk, eq', Res.nu_mk]
    exact H.exits_left (r.mono Finset.subset_union_left) x w F z rfl good p
      (Finset.disjoint_union_left.mp hd).1

variable {Z : Type} [Nominal ℕ Z] {s : Y → I.T Z}

private theorem finish (he : B.Equivariant) (hi : B.NoInvent)
    (hc : FunSupports (↑D : Set ℕ) c) (hd : FunSupports (↑D : Set ℕ) d)
    (hm : FunSupports (↑D : Set ℕ) m) (hs : FunSupports (↑D : Set ℕ) s)
    (hj : Supports (↑D : Set ℕ) J)
    (step : ∀ x, B.Triple (m x) {w | (x,w) ∈ J} J)
    (idem : ∀ x, B.Agree ((m x).bind m) (m x) {w | (x,w) ∈ J})
    (sim : ∀ x, B.Agree (Tree.dagger c x) ((m x).bind (Tree.dagger d)) {w | (x,w) ∈ J})
    (x : X) : B.Agree ((Tree.dagger c x).bind s)
      ((m x).bind fun y => (Tree.dagger c y).bind s) {w | (x,w) ∈ J} := by
  have f := FunSupports.dagger hc
  have k := FunSupports.dagger hd
  have mf := hm.bind f
  have mk := hm.bind k
  have mm := hm.bind hm
  simp only [Set.union_self] at mf mk mm
  have b := Agree.bind he hi (hm.apply x) (hm.apply x) f mk hj (step x) (Agree.refl _ _) sim
  rw [← Tree.bind_assoc] at b
  have e := Agree.prefix he hi (mm.apply x) (hm.apply x) k (idem x)
  have same := Agree.trans (sim x) (Agree.symm (Agree.trans b e))
  rw [← Tree.bind_assoc]
  exact Agree.prefix he hi (f.apply x) (mf.apply x) hs same

theorem lost_divergence (hs : FunSupports (↑D : Set ℕ) s)
    (square : ∀ g F, D ⊆ F → supp g ⊆ F → B.SimHyp c d m K J J g F)
    (ks : Supports (↑D : Set ℕ) K)
    (idem : ∀ x, B.Agree ((m x).bind m) (m x) {w | (x,w) ∈ J})
    {x : X} (diff : ¬ B.Agree ((Tree.dagger c x).bind s)
      ((m x).bind fun y => (Tree.dagger c y).bind s) {w | (x,w) ∈ J}) :
    ∃ y g v, B.SimGood J g y v ∧ B.Diverges (Tree.dagger c y) v ∧
      ¬ B.Diverges ((m y).bind (Tree.dagger d)) v := by
  by_contra! bad
  let D' := D ∪ supp (𝔸 := ℕ) (emp : Ω)
  have H := square emp D' Finset.subset_union_left Finset.subset_union_right
  apply diff
  refine finish H.hE H.hI H.cs H.ds H.ms (hs.mono (Finset.coe_subset.mpr Finset.subset_union_left))
    H.Is (fun y => (H.hm y).1) idem ?_ x
  intro y a ha g v j
  let F := D ∪ supp g ∪ supp y
  have sub : D ⊆ F := Finset.subset_union_left.trans Finset.subset_union_left
  have T := square g F sub (Finset.subset_union_right.trans Finset.subset_union_left)
  have sup : Supports (↑F : Set ℕ) K := fun π hp => ks π (fun n hn => hp n (sub hn))
  exact (simulation_iff T sup Finset.subset_union_right ha j).mpr (bad y g v ⟨a,j,ha⟩)

end Square

variable {Γ : Ctx sig} {T : sig.Ty} {k l : sig.LTy} {K : LTyR I Γ k}
  {P Q : Assn I (T :: Γ)} {t : RTm I Γ (.prod k (.arr T)) (.lab (.arr T))}
  (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (p : Der sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q)))
include hq p in
theorem observed_sim (γ : I.env Γ) (x : I.ty T) :
    agrees (Tree.dagger (t.den γ) x)
      (((entry Q).den γ x).bind (Tree.dagger ((onBack Q t).den γ))) ((inv P Q).at γ x) := by
  have eq := nominal_sound p
  have hb := eq.1.typ
  have ht := (ResetReflection.round_iff equivariant noInvent w1 Std.w2 hq).mp hb
  have hm := entry_total (P := P) equivariant noInvent w1 Std.w2 hq γ
  have nom := simulate equivariant noInvent w1 Std.w2 hq ht eq.2.2 γ x
  let M := inv P Q
  let D := supp (𝔸 := ℕ) γ ∪ supp x
  have sub : (↑(supp (𝔸 := ℕ) γ) : Set ℕ) ⊆ ↑D := Finset.coe_subset.mpr Finset.subset_union_left
  have supports {a : sig.LTy} (L : LTyR I Γ a) : Supports (↑D : Set ℕ) (post (L.post γ)) :=
    fun π hp => support_post L γ π fun b h => hp b (sub h)
  have H : aux.SimHyp (t.den γ) ((onBack Q t).den γ) ((entry Q).den γ)
      (post (K.post γ)) (post (M.post γ)) (post (M.post γ)) World.emp D :=
    { hE := aux_equivariant
      hI := aux_noInvent
      cs := (t.funSupports_den γ).mono sub
      ds := ((onBack Q t).funSupports_den γ).mono sub
      ms := ((entry Q).funSupports_den γ).mono sub
      gs := by rw [emp_supp]; exact Finset.empty_subset _
      QI := post_prod .. ▸ supports (.prod K M)
      QJ := post_prod .. ▸ supports (.prod K M)
      Is := supports M
      Js := supports M
      hc := fun y => post_prod .. ▸ triple (ht γ y)
      hd := fun y => post_prod .. ▸ triple (hb γ y)
      hm := fun y => total (hm y)
      sim := fun y => by
        have e := respects p γ y
        rw [den_hv,congrFun (den_onBack Q t γ) y] at e
        exact e }
  apply by_world
  intro a ha g w j i
  have hw : (x,World.at w i) ∈ post (M.post γ) := ⟨a,g,w,i,ha,j,rfl⟩
  refine (simulation_iff H (supports K) Finset.subset_union_right hw (join_emp _)).mpr ?_
  have tr := ht γ
  rw [LTyR.post_prod] at tr
  have sup := (K.prod M).supports_post γ
  rw [LTyR.post_prod] at sup
  have nf := (Triple.dagger (withGhost_equivariant (El := TyDen I.base) equivariant)
    (t.funSupports_den γ) (K.supports_post γ) sup tr x a ha g w j).1
  exact fun div => divergence_lifts (((out_eq_iff'.mp (nom a ha g w j)).2 nf).2.mp
    (divergence_projects div)) i

private theorem entry_den (γ : I.env Γ) (x : I.ty T) :
    (entry Q).den γ x = (I.havocT ((Q.wk (A := U)).fam (γ,x))).bind (fun _ => .ret x) := by
  change (RTm.havoc Q (RTm.exit (.var .z))).den (γ,x) = _
  rw [RTm.den_havoc,RTm.den_exit,Model.val_var]
  rfl

include hq in
private theorem entry_idem (γ : I.env Γ) (x : I.ty T) :
    agrees (((entry Q).den γ x).bind ((entry Q).den γ))
      ((entry Q).den γ x) ((inv P Q).at γ x) := by
  let r : RTm I (T :: Γ) (.arr T) .reg := RTm.exit (.var .z)
  let L : LTyR I (T :: Γ) (.arr T) := .arr T .top .none
  have hr : Der sg E (.reg .part L r (P.star Q) Fx.none) :=
    (Der.app (L := L) Der.stoup (.var .z) (Fx.le_none _)).conseq (fun _ _ _ => trivial)
  have e := respects (ResourceLaws.havoc_idem (BaseStructure.heapSubst ℕ) hq hr) (γ,x)
  rw [entry_den,Tree.bind_assoc]
  simp only [Tree.ret_bind,entry_den]
  simp only [RTm.den_havoc,r,RTm.den_exit,Model.val_var] at e
  exact e

include hq p in
theorem cannot_separate {s : RTm I Γ l (.lab k)} {L : LTyR I Γ l} :
    Test (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  intro γ x
  rw [den_hv]
  exact finish aux_equivariant aux_noInvent (t.funSupports_den γ) ((onBack Q t).funSupports_den γ)
    ((entry Q).funSupports_den γ) (s.funSupports_den γ) (support_post (inv P Q) γ)
    (fun y => triple (entry_total (P := P) equivariant noInvent w1 Std.w2 hq γ y).1)
    (entry_idem (P := P) hq γ) (observed_sim hq p γ) x

end SSA.StandardReset.Proofs
