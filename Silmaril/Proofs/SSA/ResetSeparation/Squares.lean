module

public import Silmaril.Proofs.SSA.ResetSeparation.Typing

/-! Lift the commuting squares from Neel Krishnaswami's Ghost/Comm.
Two clock-changing inhales can never be adjacent. -/

@[expose] public noncomputable section

namespace SSA.ResetSeparation.Proofs
open Ref Nom SepAlg Machine
variable {T V : sig.Ty} {Z : Type} [Nominal ℕ Z]

theorem starts {a v D x r} (h : Res.mk D (x,r) ∈ outcomes a v) :
    ∃ w i, v = .at w i := by
  obtain ⟨w,i,_,_,_,e,_⟩ := h
  exact ⟨w,i,e⟩

private theorem grows {F : Fam ℕ (I.ty T) Token} {w D x r}
    (h : Res.mk D (x,r) ∈ inhaleSet F w) :
    (w ≠ .empty → r = w) ∧ (¬ free (inh T F) → w = .empty ∧ r ≠ .empty) := by
  obtain ⟨y,u,v,hp,hj,_,e⟩ := h
  obtain ⟨π,he,_⟩ := Res.mk_eq_mk.mp e
  have eq : r = v := congrArg Prod.snd he
  subst v
  refine ⟨fun hw => (occupied (join_comm hj) hw).2.symm,fun hf => ?_⟩
  have hu : u ≠ .empty := fun eq => hf (free_empty ⟨y,eq ▸ hp⟩)
  obtain ⟨ew,rfl⟩ := occupied hj hu
  exact ⟨ew,hu⟩

theorem inhale_comm (F : Fam ℕ (I.ty T) Token) (G : Fam ℕ (I.ty V) Token)
    {f : I.ty T → I.ty V → Z} (hf : ∀ (π : FinPerm ℕ) x y, π • f x y = f (π • x) (π • y))
    {w o} (h : aux.ExitsTo (two (inh T F) (inh V G) f) w o) :
    aux.ExitsTo (two (inh V G) (inh T F) fun y x => f x y) w o := by
  refine exitsTo_two_comm aux_equivariant aux_noInvent (a := inh T F) (b := inh V G)
    (f := f) hf (supp F ∪ supp G) ?_ h
  intro D (x : I.ty T) v C (y : I.ty V) z O O' e hx hD hd e' hy hC hc
  obtain rfl := Option.some.inj e
  obtain rfl := Option.some.inj e'
  obtain ⟨w,i,rfl⟩ := starts hx
  obtain ⟨v,j,O,rfl,e,hx'⟩ := result_projects hx
  obtain ⟨z,k,O',rfl,e',hy'⟩ := result_projects hy
  obtain rfl := Option.some.inj e
  obtain rfl := Option.some.inj e'
  simp only [Finset.disjoint_union_right] at hd hc
  change D ⊆ supp (𝔸 := ℕ) (x,World.at v j) at hD
  change C ⊆ supp (𝔸 := ℕ) (y,World.at z k) at hC
  have ds : D ⊆ supp (𝔸 := ℕ) (x,v) := by simpa only [supp_prod,world_supp,token_supp] using hD
  have cs : C ⊆ supp (𝔸 := ℕ) (y,z) := by simpa only [supp_prod,world_supp,token_supp] using hC
  have empty (d : Finset ℕ) (r : Token) : Disjoint d (supp r) := by
    rw [token_supp]; exact Finset.disjoint_empty_right _
  obtain ⟨q,hyq,hxq,hdy,_,_⟩ := inhaleSet_comm (𝓟 := F) (𝓠 := G) w1 hx' ds (empty ..)
    hd.1.1.1 hd.1.1.2 hy' cs (empty ..) hc.1.1.1.1.1.2 hc.1.1.1.1.2 (empty ..)
  have hca : Disjoint C (supp (inh T F)) := by
    rw [ActSig.supp_act]
    exact hc.1.1.1.1.1.1
  by_cases p : free (inh T F)
  · obtain ⟨_,e⟩ := free_keeps p hx
    obtain rfl := (World.at.inj e).2
    by_cases s : free (inh V G)
    · obtain ⟨_,e⟩ := free_keeps s hy
      obtain rfl := (World.at.inj e).2
      exact ⟨_,_,_,rfl,free_lift s rfl hyq _,rfl,free_lift p rfl hxq _,hca,hdy⟩
    obtain ⟨ev,_⟩ := (grows (F := G) hy').2 s
    obtain ⟨ew,hq⟩ := (grows hyq).2 s
    have ez := (grows hxq).1 hq
    subst v
    subst w
    subst z
    exact ⟨_,_,_,rfl,hy,rfl,free_lift p rfl hxq _,hca,hdy⟩
  obtain ⟨ew,hv⟩ := (grows (F := F) hx').2 p
  have s : free (inh V G) := by
    by_contra n
    exact hv ((grows (F := G) hy').2 n).1
  obtain ⟨_,e⟩ := free_keeps s hy
  obtain rfl := (World.at.inj e).2
  have ez := (grows (F := G) hy').1 hv
  have eq := ((grows hxq).2 p).1
  subst w
  subst q
  subst z
  exact ⟨_,_,_,rfl,free_lift s rfl hyq _,rfl,hx,hca,hdy⟩


theorem exhale_comm {F : Fam ℕ (I.ty T) Token} {G : Fam ℕ (I.ty V) Token}
    (hF : F.Determinate) (hG : G.Determinate)
    {f : I.ty T → I.ty V → Z} (hf : ∀ (π : FinPerm ℕ) x y, π • f x y = f (π • x) (π • y))
    {w o} (h : aux.ExitsTo (two (exh T F) (exh V G) f) w o) :
    aux.ExitsTo (two (exh V G) (exh T F) fun y x => f x y) w o := by
  obtain ⟨_,_,_,_,_,_,_,_,_,e,hx,_⟩ := exitsTo_two_inv aux_equivariant (a := exh T F) (b := exh V G) (f := f) hf h ∅
  obtain rfl := Option.some.inj e
  obtain ⟨w,i,rfl⟩ := starts hx
  obtain ⟨D,x,v,hv,rfl⟩ := h
  have p : Plain (two (exh T F) (exh V G) f) :=
    Acts.bind (plain_exhale ..) fun _ => Acts.bind (plain_exhale ..) fun _ => Acts.ret _ _
  obtain ⟨r,rfl⟩ := p.keeps hv
  refine lift_exitsTo (Acts.bind (plain_exhale ..) fun _ =>
    Acts.bind (plain_exhale ..) fun _ => Acts.ret _ _) ?_
  exact exitsTo_exhale_comm w1 (withGhost_equivariant equivariant)
    (withGhost_noInvent noInvent w1) hF hG hf (project_exitsTo ⟨_,_,_,hv,rfl⟩)

abbrev nu : A := newA ℕ (actSigOf sig I.base) (TyDen I.base) Token

private theorem nu_free : free nu := by
  constructor <;> intro e <;> cases congrArg (fun a : A => a.kind) e

private theorem newStep (w i) : aux.step nu (.at w i) = some (newSet (𝔸 := ℕ) (World.at w i)) := by
  change some (outcomes nu (.at w i)) = _
  congr 1
  ext o
  constructor
  · obtain ⟨D,⟨x,v⟩,rfl,_⟩ := Res.exists_rep_disjoint o ∅
    intro h
    obtain ⟨r,rfl⟩ := free_keeps nu_free h
    obtain ⟨_,_,O,e,he,hx⟩ := result_projects h
    obtain ⟨rfl,_⟩ := World.at.inj e
    obtain rfl := Option.some.inj he
    obtain ⟨y,_,hy⟩ := hx
    refine ⟨y,?_,liftRes hy i⟩
    rw [world_supp]; exact Finset.notMem_empty _
  · rintro ⟨x,_,rfl⟩
    exact free_lift nu_free rfl ⟨x,by rw [token_supp]; exact Finset.notMem_empty _,rfl⟩ i

theorem new_comm
    (b : I.sig.Act) {f : ℕ → I.sig.R b → Z}
    (hf : ∀ (π : FinPerm ℕ) x y, π • f x y = f (π • x) (π • y)) (w : World) (o : Res ℕ (Z × World)) :
    aux.ExitsTo (two (nu) b f) w o ↔
      aux.ExitsTo (two b (nu) fun y x => f x y) w o := by
  -- the names of an outcome of `b`
  have hinv : ∀ {w₁ w₂ : World} {Ob : Set (Res ℕ (I.sig.R b × World))} {B' : Finset ℕ}
      {y : I.sig.R b} {x : ℕ}, aux.step b w₁ = some Ob →
      Res.mk B' (y, w₂) ∈ Ob → x ∉ B' → x ∉ supp b → x ∉ supp w₁ →
      x ∉ supp (𝔸 := ℕ) (y, w₂) := by
    intro w₁ w₂ Ob B' y x hb hy hxB hxb hxw hx
    have h1 : x ∈ supp (𝔸 := ℕ) (Res.mk B' (y, w₂)) := by
      rw [Res.supp_mk, Finset.mem_sdiff]
      exact ⟨hx, hxB⟩
    have h2 := (aux_noInvent b w₁ Ob hb _ hy) h1
    rw [Finset.mem_union] at h2
    tauto
  constructor
  · refine exitsTo_two_comm aux_equivariant aux_noInvent (a := nu) (b := b) (f := f) hf (supp b) ?_
    intro B (x : ℕ) w' B' y w₂ Oa Ob ha hx hsub hd hb hy hsub' hd'
    have m' := hx
    rw [←Option.some.inj ha] at m'
    obtain ⟨u,i,rfl⟩ := starts m'
    have ha' := (newStep u i).symm.trans ha
    obtain rfl := Option.some.inj ha'
    simp only [Finset.disjoint_union_right] at hd hd'
    obtain ⟨hww, hBx, hxw⟩ := newSet_mk (𝔸 := ℕ) hx hsub hd.1.2
    subst hBx
    rw [hww] at hb
    have hxb : x ∉ supp b := Finset.disjoint_singleton_left.1 hd.1.1
    have hxB' : x ∉ B' := fun h =>
      Finset.disjoint_left.1 hd'.1.1.1.1.2 h (Finset.mem_singleton_self x)
    have hxy := hinv hb hy hxB' hxb hxw
    rw [supp_prod] at hxy
    have hxy1 : x ∉ supp (𝔸 := ℕ) y := fun h => hxy (Finset.mem_union_left _ h)
    have hxy2 : x ∉ supp (𝔸 := ℕ) w₂ := fun h => hxy (Finset.mem_union_right _ h)
    have m : Res.mk {x} (x, w₂) ∈ newSet (𝔸 := ℕ) w₂ := ⟨x, hxy2, rfl⟩
    have mh := hy
    rw [←Option.some.inj hb] at mh
    obtain ⟨t,j,_,rfl,_⟩ := result_projects mh
    refine ⟨_, Ob, _, hb, hy, newStep t j, m, ?_, Finset.disjoint_singleton_left.2 hxy1⟩
    rw [nu, supp_newA]
    exact Finset.disjoint_empty_right _
  · refine exitsTo_two_comm aux_equivariant aux_noInvent (a := b) (b := nu) (f := fun y x => f x y)
      (fun π y x => hf π x y) (supp b) ?_
    intro B y v B' (x : ℕ) w₂ Ob Oa hb hy hsub hd ha hx hsub' hd'
    have m' := hy
    rw [←Option.some.inj hb] at m'
    obtain ⟨u,i,rfl⟩ := starts m'
    obtain ⟨t,j,_,rfl,_⟩ := result_projects m'
    have ha' := (newStep t j).symm.trans ha
    obtain rfl := Option.some.inj ha'
    simp only [Finset.disjoint_union_right] at hd hd'
    obtain ⟨hww, hBx, hxv⟩ := newSet_mk (𝔸 := ℕ) hx hsub' hd'.1.2
    subst hBx
    subst hww
    have hxw : x ∉ supp (World.at u i) := Finset.disjoint_singleton_left.1 hd'.1.1.2
    have m : Res.mk {x} (x, World.at u i) ∈ newSet (𝔸 := ℕ) (World.at u i) := ⟨x, hxw, rfl⟩
    refine ⟨_, _, Ob, newStep u i, m, hb, hy,
      Finset.disjoint_singleton_left.2 (Finset.disjoint_singleton_left.1 hd'.1.1.1.1.1), ?_⟩
    have e : supp (𝔸 := ℕ) x = {x} := supp_name x
    refine Finset.disjoint_left.2 fun c hc hcx => ?_
    have hcx' : c ∈ ({x} : Finset ℕ) := e ▸ hcx
    rw [Finset.mem_singleton] at hcx'
    subst hcx'
    exact Finset.disjoint_left.1 hd'.1.1.1.1.2 (Finset.mem_singleton_self c) hc

end SSA.ResetSeparation.Proofs
