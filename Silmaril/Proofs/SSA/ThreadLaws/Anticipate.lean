module

public import Silmaril.Proofs.SSA.ThreadLaws.Plan

/-! Move one independent step to the front, even if it is absent in the source run. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
  (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  {C : Finset 𝔸} {e : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {f : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

local notation "U" => sys M sem E
local notation "V" => paused M sem E t
local notation "Wait" => Waiting M sem E t e p

include hE hsem in
theorem By.smul {π : FinPerm 𝔸} (hN : E.Named D) (hp : Fix D π) (h : By M sem E t u v) :
    By M sem E (π t) (stSmul π u) (stSmul π v) := by
  cases h with
  | @mk D σ τ q B N z hf hs hd =>
    have hf' := hf.smul hsem π
    have hs' := hs.smul hE hsem π
    rw [← hN.part π hp] at hf' hs'
    have hd' : Disjoint (B.map π.toEmbedding) (D.map π.toEmbedding ∪ supp (π • z).1) := by
      rw [show (π • z).1 = π • z.1 from rfl, ← map_supp, ← Finset.map_union]
      exact (Finset.disjoint_map _).mpr hd
    simp only [stSmul, Finset.map_union, map_supp]
    exact By.mk hf' hs' hd'

private theorem avoid_set (hk : Known E u.1 u.2.1 u.2.2) (hc : Disjoint C u.1) (v : State) :
    ∃ π, Fix u.1 π ∧ Disjoint C (stSmul π v).1 := by
  have hb : Disjoint (v.1 \ u.1) (u.1 ∪ supp (emp : Resource).1) := by
    change Disjoint _ (_ ∪ supp (emp : W))
    simp only [NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.sdiff_disjoint
  obtain ⟨π, hπ, _, _, _, hd⟩ := exists_more (s := C) (π := 1) subset_rfl hk (fun _ _ => rfl) hb
  refine ⟨π, hπ, Finset.disjoint_left.mpr ?_⟩
  intro x hx hh
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hh
  by_cases he : y ∈ u.1
  · exact Finset.disjoint_left.mp hc hx (by change π y ∈ u.1; rw [hπ y he]; exact he)
  · exact Finset.disjoint_left.mp hd (Finset.mem_map.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy, he⟩, rfl⟩)
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))

include hW hI hP in
theorem Plan.reach (hf : Plan M sem t e p C f) (h : Wait u) (hr : (V).Reach u v)
    (hd : Disjoint C v.1) : (U).Reach (advance C f u) (advance C f v) := by
  induction hr with
  | refl => exact .refl _
  | tail hr hs ih =>
    have hw := (h.reach hW hr).1
    apply (ih (hd.mono_right (hw.tr hW hs).2)).tail
    rcases hs with hs | ⟨b, hm⟩
    · exact .inl (hf.other hW hI hP hw hs hd)
    · exact .inr ⟨b, hf.move hW hI hw hm hd⟩

private theorem Plan.bot (hf : Plan M sem t e p C f) (h : Wait u) (hd : Disjoint C u.1)
    (hb : (U).bot u) : (U).bot (advance C f u) := by
  obtain ⟨s, x, hx⟩ := hb
  have hst : s ≠ t := by
    rintro rfl
    have he := congrArg Prod.fst (Option.some.inj (hx.symm.trans h.val))
    cases hf <;> exact Tree.bot_ne_node _ _ he
  refine ⟨s, x, ?_⟩
  cases hf with
  | act => exact (FMap.val_insert_of_ne _ hst _).trans hx
  | @fork _ _ _ _ _ _ _ _ a _ _ _ _ =>
    have hsa : s ≠ a := fun e =>
      Finset.disjoint_singleton_left.mp hd (e ▸ (Cfg.supports_thr h.known.pool hx).1)
    exact (FMap.val_insert_of_ne _ hst _).trans ((FMap.val_insert_of_ne _ hsa _).trans hx)

private abbrev reserved (M : Machine 𝔸 S W) (sem : Fml → Set Resource)
    (t : 𝔸) (e : Thread) (p : Resource) (C : Finset 𝔸) (f : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X)
    (_ : ℕ) (u v : State) : Prop :=
  Waiting M sem E t e p u ∧ Disjoint C u.1 ∧ v = advance C f u

include hW hI hP hE hsem in
private theorem Plan.sim (hf : Plan M sem t e p C f) (ht : t ∈ D) (hN : E.Named D) :
    Sys.Sim V U (Ren D (reserved M sem t e p C f) 0) := by
  constructor
  · rintro u v u' ⟨π, hp, hD, hw, hd, rfl⟩ ⟨s, hne, hs⟩
    have hh := hs.smul hE hsem hN hp
    obtain ⟨ρ, hρ, hd'⟩ := avoid_set hw.known hd (stSmul π u')
    have hx := hh.smul hE hsem hw.known.env hρ
    rw [state_fixed hw.known hρ] at hx
    have hst : ρ (π s) ≠ t := by
      intro he
      have he' : ρ (π s) = ρ (π t) := by rw [hp t ht, hρ t (hD ht)]; exact he
      exact hne (π.toPerm.injective (ρ.toPerm.injective he'))
    have hy : (V).step _ _ := ⟨_, hst, hx⟩
    obtain ⟨hw', hD'⟩ := hw.tr hW (.inl hy)
    exact ⟨_, hf.other hW hI hP hw hy hd', ren_trans hp hD ⟨ρ, hρ, hD', hw', hd', rfl⟩⟩
  · rintro u v b u' ⟨π, hp, hD, hw, hd, rfl⟩ hm
    obtain ⟨b', _, hh, hb, rfl⟩ := (sys_smul hE hsem hN hp).move _ _ _ _ rfl hm
    obtain ⟨ρ, hρ, hd'⟩ := avoid_set hw.known hd (stSmul π u')
    obtain ⟨b'', _, hy, hb', rfl⟩ := (sys_smul hE hsem hw.known.env hρ).move _ _ _ _ rfl hh
    rw [state_fixed hw.known hρ] at hy
    obtain ⟨hw', hD'⟩ := hw.tr hW (.inr ⟨b'', hy⟩)
    exact ⟨_, _, hf.move hW hI hw hy hd', fun h => hb' (hb h),
      ren_trans hp hD ⟨ρ, hρ, hD', hw', hd', rfl⟩⟩
  · rintro u v ⟨π, hp, _, hw, hd, rfl⟩ hb
    exact hf.bot hw hd ((sys_smul hE hsem hN hp).bot _ _ rfl hb)

variable {o : Obs S E}

include hW hI hP hE hsem in
private theorem front (h : Wait u) (ho : o.seen U u)
    (hex : ∀ F : Finset 𝔸, ∃ C f, Plan M sem t e p C f ∧ Disjoint C F)
    (hinv : ∀ x y, Wait x → By M sem E t x y →
      ∃ C f, Plan M sem t e p C f ∧ Disjoint C x.1 ∧ y = advance C f x) :
    ∃ v, By M sem E t u v ∧ o.seen U v := by
  rcases Obs.split (t := t) ho with ho | ⟨x, y, hr, hs, ho⟩
  · cases o with
    | ends =>
      obtain ⟨he, _, hr⟩ := ho
      have hm := FMap.mem_dom_of_eq_some (h.reach hW hr).1.val
      simp [he] at hm
    | covers =>
      obtain ⟨D, σ, hr⟩ := ho
      obtain ⟨C, f, hf, hd⟩ := hex D
      exact ⟨_, hf.by hW hI h (hd.mono_right (h.reach hW hr).2), _, _, hf.reach hW hI hP h hr hd⟩
    | divAt =>
      obtain ⟨D, σ, hr, hv⟩ := ho
      obtain ⟨h', hD⟩ := h.reach hW hr
      obtain ⟨C, f, hf, hd⟩ := hex D
      have hs := hf.sim hW hI hP hE hsem h'.id h'.known.env
      exact ⟨_, hf.by hW hI h (hd.mono_right hD), _, _, hf.reach hW hI hP h hr hd,
        hs.div (ren_refl ⟨h', hd, rfl⟩ subset_rfl) hv⟩
    | infs =>
      obtain ⟨C, f, hf, hd⟩ := hex u.1
      have hs := hf.sim hW hI hP hE hsem h.id h.known.env
      exact ⟨_, hf.by hW hI h hd, hs.inf (ren_refl ⟨h, hd, rfl⟩ subset_rfl) ho⟩
  · obtain ⟨hx, hD⟩ := h.reach hW hr
    obtain ⟨C, f, hf, hd, rfl⟩ := hinv _ _ hx hs
    exact ⟨_, hf.by hW hI h (hd.mono_right hD), Obs.pre (hf.reach hW hI hP h hr hd) ho⟩

variable {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem act_exists {w : W} (h0 : M.step ⟨k, v⟩ w ≠ none)
    (hn : M.step ⟨k, v⟩ w ≠ some ∅) (F : Finset 𝔸) :
    ∃ B b w', M.ActStep ⟨k, v⟩ w B b w' ∧ Disjoint B F := by
  obtain ⟨O, he⟩ := Option.ne_none_iff_exists'.mp h0
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.mpr (show O ≠ ∅ from fun e => hn (he.trans (congrArg some e)))
  obtain ⟨B, ⟨b, w'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (F ∪ supp w)
  let C := B ∩ supp (b, w')
  have hc : Disjoint C (F ∪ supp w) := hd.mono_left Finset.inter_subset_left
  exact ⟨C, b, w', ⟨O, he, (Res.mk_inter_supp B (b, w')).symm ▸ ho, Finset.inter_subset_right,
    hc.mono_right Finset.subset_union_right⟩, hc.mono_right Finset.subset_union_left⟩

include hW hI hP hE hsem in
theorem front_base (h : Waiting M sem E t (base k v κ) p u) (ho : o.seen U u)
    (hl : M.LocalAct ⟨k, v⟩) (hn : M.step ⟨k, v⟩ p.1 ≠ some ∅) :
    ∃ w, By M sem E t u w ∧ o.seen U w := by
  have h0 := ((h.good.safe _ _ _ h.val).unfold.base k v κ rfl _ _ (join_emp _)).1
  refine front hW hI hP hE hsem h ho ?_ ?_
  · intro F
    obtain ⟨B, b, w', hs, hd⟩ := act_exists h0 hn F
    exact ⟨B, _, .act hl hs, hd⟩
  · rintro ⟨D, σ, q⟩ _ hx hs
    obtain ⟨B, b, h', hact, hd, rfl⟩ := base_inv hW hI hx.known hx.val hl.persAct h0 hs
    exact ⟨B, _, .act hl hact, hd, rfl⟩

variable {P Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {r : 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

theorem fork_inv (h : Waiting M sem E t (spawn P Q c r) p u) {w : State} (hs : By M sem E t u w) :
    ∃ a pc pp p', a ∉ u.1 ∧ Precise sem P ∧ pc ∈ sem P ∧ Join pc pp p ∧ Join pp (hdl W a Q) p' ∧
      w = (insert a u.1, park u.2.1 t a Q c (r a) pc p', u.2.2) := by
  cases hs with
  | @mk D σ τ q _ _ _ hf hs hd =>
    obtain ⟨pc, pp, p', _, a, _, rfl, rfl, hp, hc, hj, _, _, he, _, _, rfl⟩ := hs.fork_inv h.val
    obtain ⟨_, hh, rfl⟩ := he.fork_inv
    refine ⟨a, pc, pp, p', Finset.disjoint_singleton_left.mp (hd.mono_right Finset.subset_union_left),
      hp, hc, hj, hh, ?_⟩
    rw [Finset.union_right_comm D {a}, Finset.union_eq_left.mpr (h.known.supp_whole hf), Finset.union_singleton]
    rfl

include hW hI hP hE hsem in
theorem front_fork (h : Waiting M sem E t (spawn P Q c r) p u) (ho : o.seen U u) :
    ∃ a pc pp p', a ∉ u.1 ∧ Precise sem P ∧ pc ∈ sem P ∧ Join pc pp p ∧ Join pp (hdl W a Q) p' ∧
      o.seen U (insert a u.1, park u.2.1 t a Q c (r a) pc p', u.2.2) := by
  obtain ⟨w, hs, ho'⟩ := front hW hI hP hE hsem h ho (by
    intro F
    obtain ⟨hp, pc, pp, hc, hj, _⟩ := (h.good.safe _ _ _ h.val).unfold.fork P Q _ rfl
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (F ∪ pp.2.1.dom)
    have hh := join_hdl_of_not_mem Q (fun hm => ha (Finset.mem_union_right _ hm))
    exact ⟨{a}, _, .fork hp hc hj hh, Finset.disjoint_singleton_left.mpr
      (fun hm => ha (Finset.mem_union_left _ hm))⟩) (by
    intro x y hx hs
    obtain ⟨a, _, _, _, ha, hp, hc, hj, hh, rfl⟩ := fork_inv hx hs
    exact ⟨{a}, _, .fork hp hc hj hh, Finset.disjoint_singleton_left.mpr ha,
      by simp only [advance, Finset.union_singleton]⟩)
  obtain ⟨a, _, _, _, ha, hp, hc, hj, hh, rfl⟩ := fork_inv h hs
  exact ⟨a, _, _, _, ha, hp, hc, hj, hh, ho'⟩

end SSA.Pool.ThreadLaws
