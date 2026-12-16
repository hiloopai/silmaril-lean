module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/HeapAlong.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_agreeNom_read {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (model 𝔸).Mt.AgreeNom n ((model 𝔸).act SEOpD16.read l) (Tree.ret v) h :=
  (Machine.agreeAlong_op_ret (M := (model 𝔸).Mt) (a := readA l) (b := v) fun g w hj => by
    have e : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = some {Res.mk ∅ (v, w)} := by
      rw [step_readD16, Heap.join_val hj hv]
      rfl
    exact (mt_step SEOpD16.read l w).trans e).agreeNom n

theorem proof_agreeNom_write_same {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (model 𝔸).Mt.AgreeNom n ((model 𝔸).act SEOpD16.write (l, v)) (Tree.ret PUnit.unit) h := by
  have key : (model 𝔸).Mt.AgreeNom n
      (Tree.bind (writeT l v) fun _ => Tree.ret PUnit.unit) (Tree.ret PUnit.unit) h := by
    refine Machine.agreeNom_op_discard (a := writeA l v) Heap.w1
      (by rw [supp_punit]; exact Finset.empty_subset _) fun g w hj => ?_
    have hw := Heap.join_val hj hv
    have hl : l ∈ w.dom := Heap.mem_dom_of_eq_some hw
    refine ⟨{Res.mk ∅ (PUnit.unit, w)}, ?_, Set.singleton_nonempty _,
      fun B b w' hmem hsub _ => ?_⟩
    · have e : (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w = some {Res.mk ∅ (PUnit.unit, w)} := by
        rw [step_writeD16, ite_eq_left hl, set_eq_self hw]
        rfl
      exact (mt_step SEOpD16.write (l, v) w).trans e
    · obtain ⟨e', -⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
      exact (Prod.mk.inj e').2
  rwa [bind_unit] at key

theorem proof_returns_alloc_free (v : Val 𝔸) (h : Heap 𝔸) :
    (model 𝔸).Mt.Returns h PUnit.unit 2
      (Tree.bind (allocT v) fun x : 𝔸 =>
        Tree.bind (freeT x) fun _ => Tree.ret PUnit.unit) h := by
  refine Machine.Returns.op (a := allocA v) (fun _ => id) fun g w B (x : 𝔸) w' h' hj hs hj' => ?_
  obtain ⟨-, hxw, -, hw'⟩ := step_alloc_iff.1 hs
  subst w'
  have hxd : x ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
  have hxh := not_mem_dom_left hj hxd
  have hh' : h' = h.set x v := join_cancel hj' (Heap.join_set hj (not_mem_dom_right hj hxd) v)
  subst h'
  have hxin : x ∈ (h.set x v).dom := by simp
  refine Machine.Returns.op (a := freeA x) (room_of_join (Heap.join_single hxh v))
    fun g₁ w₁ B' y w₁' h'' hj₁ hs₁ hj₁' => ?_
  obtain ⟨-, -, hw₁'⟩ := step_free_iff.1 hs₁
  subst w₁'
  have hj₂ := Heap.join_erase hj₁ hxin
  rw [Heap.erase_set hxh] at hj₂
  have hh'' : h'' = h := join_cancel hj₁' hj₂
  subst h''
  exact Machine.Returns.ret

theorem proof_agreeNom_alloc_free {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOpD16.alloc v) fun x => (model 𝔸).act SEOpD16.free x)
      (Tree.ret PUnit.unit) h := by
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ n := by
    rw [supp_punit]
    exact Finset.empty_subset _
  have hku : FunSupports (↑n : Set 𝔸)
      (fun _ : PUnit => (Tree.ret PUnit.unit : (model 𝔸).T PUnit)) :=
    fun π hπ _ => Machine.supports_ret_of_supp hu π hπ
  have hK : FunSupports (↑n : Set 𝔸) (fun x : 𝔸 =>
      Tree.bind (freeT x) fun _ => (Tree.ret PUnit.unit : (model 𝔸).T PUnit)) := by
    intro π hπ x
    have e : π • freeT x = freeT (π • x) := Tree.smul_op π (freeA x)
    rw [Tree.smul_bind, e]
    congr 1
    funext _
    exact Machine.supports_ret_of_supp hu π hπ
  have key : (model 𝔸).Mt.AgreeNom n
      (Tree.bind (allocT v) fun x : 𝔸 => Tree.bind (freeT x) fun _ => Tree.ret PUnit.unit)
      (Tree.ret PUnit.unit) h := by
    refine Machine.agreeNom_iff.2 ⟨(proof_returns_alloc_free v h).refNom hh hu,
      Machine.refNom_ret_of_frameRun (M := (model 𝔸).Mt) hh hu fun g ⟨w, hj⟩ F => ?_⟩
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (F ∪ n ∪ supp w ∪ supp v)
    simp only [Finset.mem_union, not_or] at hx
    obtain ⟨⟨⟨hxF, hxn⟩, hxw⟩, hxv⟩ := hx
    have hxd : x ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
    have hxg := not_mem_dom_right hj hxd
    have hs₁ : (model 𝔸).Mt.Step (Tree.op (allocA v)) w {x} (Tree.ret x) (w.set x v) :=
      step_alloc_iff.2 ⟨rfl, hxw, hxv, rfl⟩
    have hs₂ : (model 𝔸).Mt.Step (Tree.op (freeA x)) (w.set x v) ∅ (Tree.ret PUnit.unit) w :=
      step_free_iff.2 ⟨by simp, rfl, (Heap.erase_set hxd v).symm⟩
    have r₂ := Machine.FrameRun.op_bind (a := freeA x) hku (Heap.join_set hj hxg v) hs₂ hj
      (Finset.disjoint_empty_left (F ∪ {x})) (Finset.disjoint_empty_left _)
      (Machine.FrameRun.ret (F ∪ {x} ∪ ∅) PUnit.unit h)
    exact ⟨_, Machine.FrameRun.op_bind (a := allocA v) hK hj hs₁ (Heap.join_set hj hxg v)
      (Finset.disjoint_singleton_left.2 hxF) (Finset.disjoint_singleton_left.2 hxn) r₂⟩
  simp only [fun x => bind_unit (freeT (𝔸 := 𝔸) x)] at key
  exact key

theorem proof_agreeNom_write_write {l : 𝔸} {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸}
    (hl : l ∈ h.dom) (hh : supp h ⊆ n) (hv' : supp v' ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOpD16.write (l, v)) fun _ => (model 𝔸).act SEOpD16.write (l, v'))
      ((model 𝔸).act SEOpD16.write (l, v')) h := by
  have hsa' : supp (𝔸 := 𝔸) (writeA l v') ⊆ n :=
    supp_writeA_subset (hh (Heap.dom_subset_supp h hl)) hv'
  have h₁ : (model 𝔸).Mt.RefNom n
      (Tree.bind (writeT l v) fun _ => Tree.bind (writeT l v') Tree.ret)
      (Tree.bind (writeT l v') Tree.ret) h := by
    refine Machine.refNom_two_one (a := writeA l v) (a' := writeA l v')
      (b := fun _ => writeA l v') (k := fun _ => Tree.ret)
      mt_noInvent Heap.w1 hsa' hh (funSupports_ret n) ?_
    intro g w B x w' h₁ _ hj hs hj'
    obtain ⟨hlw, hB, hw'⟩ := step_write_iff.1 hs
    subst B w'
    have hlg := Heap.not_mem_right hj hl
    have hh₁ : h₁ = h.set l v := join_cancel hj' (Heap.join_set hj hlg v)
    subst h₁
    refine ⟨PUnit.unit, w.set l v', h.set l v', step_write_iff.2 ⟨hlw, rfl, rfl⟩,
      Heap.join_set hj hlg v', fun g' _ => room_of_dom_subset (h := h.set l v)
        (h₂ := h.set l v') (Finset.Subset.refl _) g', ?_⟩
    intro g₁ w₁ B₂ y w₁' h₂ hj₁ hs₁ hj₁'
    obtain ⟨-, hB₂, hw₁'⟩ := step_write_iff.1 hs₁
    subst w₁'
    have hj₂ := Heap.join_set hj₁
      (Heap.not_mem_right hj₁ (by simp : l ∈ (h.set l v).dom)) v'
    rw [set_set] at hj₂
    exact ⟨hB₂, join_cancel hj₁' hj₂, rfl⟩
  have h₂ : (model 𝔸).Mt.RefNom n (Tree.bind (writeT l v') Tree.ret)
      (Tree.bind (writeT l v) fun _ => Tree.bind (writeT l v') Tree.ret) h := by
    refine Machine.refNom_one_two (a := writeA l v) (a' := writeA l v')
      (b := fun _ => writeA l v') (k := fun _ => Tree.ret)
      (fun π hπ _ => ?_) (fun _ => ⟨∅, fun π _ x => Tree.smul_ret π x⟩) ?_
    · show π • Tree.bind (writeT l v') Tree.ret = Tree.bind (writeT l v') Tree.ret
      rw [Tree.bind_ret]
      exact Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 hsa')) π hπ
    · intro g w B x' w'' h₁' _ hj hs hj'
      obtain ⟨hlw, hB, hw''⟩ := step_write_iff.1 hs
      subst B w''
      exact ⟨PUnit.unit, w.set l v, h.set l v, PUnit.unit, step_write_iff.2 ⟨hlw, rfl, rfl⟩,
        Heap.join_set hj (Heap.not_mem_right hj hl) v,
        step_write_iff.2 ⟨by simp, rfl, (set_set w l v v').symm⟩, rfl⟩
  simp only [Tree.bind_ret] at h₁ h₂
  exact Machine.agreeNom_iff.2 ⟨h₁, h₂⟩

variable {X : Type} [Nominal 𝔸 X]

theorem proof_refNom_free_stuck {l : 𝔸} {h : Heap 𝔸} {n : Finset 𝔸} (hl : l ∉ h.dom) (hln : l ∈ n)
    (hh : supp h ⊆ n) (k : PUnit → (model 𝔸).T X) (c' : (model 𝔸).T X) :
    (model 𝔸).Mt.RefNom n (Tree.bind (freeT l) k) c' h :=
  Machine.refNom_op_stay (a := freeA l) (supp_freeA_subset hln) hh fun g w B x w' h' hj hs hj' => by
    obtain ⟨hlw, -, hw'⟩ := step_free_iff.1 hs
    subst w'
    have hin : l ∈ (w.erase l).dom := by
      rw [Heap.join_dom hj']
      exact Finset.mem_union_right _ (mem_dom_right hj hlw hl)
    exact (Finset.notMem_erase l w.dom hin).elim

theorem proof_write_stay {l : 𝔸} {v : Val 𝔸} {h g w w' h' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit}
    (hl : l ∉ h.dom) (hj : Join h g w)
    (hs : (model 𝔸).Mt.Step (Tree.op (writeA l v)) w B (Tree.ret x) w') (hj' : Join h' g w') :
    B = ∅ ∧ h' = h := by
  obtain ⟨hlw, hB, hw'⟩ := step_write_iff.1 hs
  subst w'
  have hlg := mem_dom_right hj hlw hl
  obtain ⟨u, eu⟩ := Option.ne_none_iff_exists'.1 ((g.hdom l).1 hlg)
  have e₁ : (w.set l v).val l = some v := by rw [Heap.set_val, ite_eq_left rfl]
  have euv : u = v :=
    Option.some.inj ((Heap.join_val (join_comm hj') eu).symm.trans e₁)
  subst u
  have hw : w.set l v = w := set_eq_self (Heap.join_val (join_comm hj) eu)
  rw [hw] at hj'
  exact ⟨hB, join_cancel hj' hj⟩

theorem proof_agreeNom_write_free {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hln : l ∈ n)
    (hv : supp v ⊆ n) (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOpD16.write (l, v)) fun _ => (model 𝔸).act SEOpD16.free l)
      ((model 𝔸).act SEOpD16.free l) h := by
  have hsa' : supp (𝔸 := 𝔸) (freeA l) ⊆ n := supp_freeA_subset hln
  have h₁ : (model 𝔸).Mt.RefNom n
      (Tree.bind (writeT l v) fun _ => Tree.bind (freeT l) Tree.ret)
      (Tree.bind (freeT l) Tree.ret) h := by
    by_cases hl : l ∈ h.dom
    · refine Machine.refNom_two_one (a := writeA l v) (a' := freeA l)
        (b := fun _ => freeA l) (k := fun _ => Tree.ret)
        mt_noInvent Heap.w1 hsa' hh (funSupports_ret n) ?_
      intro g w B x w' h₁ _ hj hs hj'
      obtain ⟨hlw, hB, hw'⟩ := step_write_iff.1 hs
      subst B w'
      have hlg := Heap.not_mem_right hj hl
      have hh₁ : h₁ = h.set l v := join_cancel hj' (Heap.join_set hj hlg v)
      subst h₁
      refine ⟨PUnit.unit, w.erase l, h.erase l, step_free_iff.2 ⟨hlw, rfl, rfl⟩,
        Heap.join_erase hj hl, fun g' _ => room_of_dom_subset (h := h.set l v)
          (h₂ := h.erase l) ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _)) g',
        ?_⟩
      intro g₁ w₁ B₂ y w₁' h₂ hj₁ hs₁ hj₁'
      obtain ⟨-, hB₂, hw₁'⟩ := step_free_iff.1 hs₁
      subst w₁'
      have hj₂ := Heap.join_erase hj₁ (by simp : l ∈ (h.set l v).dom)
      rw [erase_set_eq] at hj₂
      exact ⟨hB₂, join_cancel hj₁' hj₂, rfl⟩
    · refine Machine.refNom_op_stay (a := writeA l v) (supp_writeA_subset hln hv) hh
        fun g w B x w' h' hj hs hj' => ?_
      obtain ⟨hB, hh'⟩ := proof_write_stay hl hj hs hj'
      exact ⟨hB, hh', Machine.RefNom.refl _ _ _⟩
  have h₂ : (model 𝔸).Mt.RefNom n (Tree.bind (freeT l) Tree.ret)
      (Tree.bind (writeT l v) fun _ => Tree.bind (freeT l) Tree.ret) h := by
    by_cases hl : l ∈ h.dom
    · refine Machine.refNom_one_two (a := writeA l v) (a' := freeA l)
        (b := fun _ => freeA l) (k := fun _ => Tree.ret)
        (fun π hπ _ => ?_) (fun _ => ⟨∅, fun π _ x => Tree.smul_ret π x⟩) ?_
      · show π • Tree.bind (freeT l) Tree.ret = Tree.bind (freeT l) Tree.ret
        rw [Tree.bind_ret]
        exact Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 hsa')) π hπ
      · intro g w B x' w'' h₁' _ hj hs hj'
        obtain ⟨hlw, hB, hw''⟩ := step_free_iff.1 hs
        subst B w''
        exact ⟨PUnit.unit, w.set l v, h.set l v, PUnit.unit, step_write_iff.2 ⟨hlw, rfl, rfl⟩,
          Heap.join_set hj (Heap.not_mem_right hj hl) v,
          step_free_iff.2 ⟨by simp, rfl, (erase_set_eq w l v).symm⟩, rfl⟩
    · exact proof_refNom_free_stuck hl hln hh _ _
  simp only [Tree.bind_ret] at h₁ h₂
  exact Machine.agreeNom_iff.2 ⟨h₁, h₂⟩

theorem proof_agreeNom_alloc_write {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hv : supp v ⊆ n)
    (hv' : supp v' ⊆ n) (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOpD16.alloc v) fun x =>
        Tree.bind ((model 𝔸).act SEOpD16.write (x, v')) fun _ => Tree.ret x)
      ((model 𝔸).act SEOpD16.alloc v') h := by
  have hsa' : supp (𝔸 := 𝔸) (allocA v') ⊆ n := by
    rw [supp_allocA]
    exact hv'
  have h₁ : (model 𝔸).Mt.RefNom n
      (Tree.bind (allocT v) fun x : 𝔸 => Tree.bind (writeT x v') fun _ => Tree.ret x)
      (Tree.bind (allocT v') Tree.ret) h := by
    refine Machine.refNom_two_one (a := allocA v) (a' := allocA v')
      (b := fun x : 𝔸 => writeA x v')
      (k := fun (x : 𝔸) _ => Tree.ret x) mt_noInvent Heap.w1 hsa' hh (funSupports_ret n) ?_
    intro g w B (x : 𝔸) w' h₁ hBn hj hs hj'
    obtain ⟨hB, hxw, -, hw'⟩ := step_alloc_iff.1 hs
    subst B w'
    have hxd : x ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
    have hxg := not_mem_dom_right hj hxd
    have hh₁ : h₁ = h.set x v := join_cancel hj' (Heap.join_set hj hxg v)
    subst h₁
    have hxv' : x ∉ supp v' := fun hin => Finset.disjoint_singleton_left.1 hBn (hv' hin)
    refine ⟨x, w.set x v', h.set x v', step_alloc_iff.2 ⟨rfl, hxw, hxv', rfl⟩,
      Heap.join_set hj hxg v', fun g' _ => room_of_dom_subset (h := h.set x v)
        (h₂ := h.set x v') (Finset.Subset.refl _) g', ?_⟩
    intro g₁ w₁ B₂ y w₁' h₂ hj₁ hs₁ hj₁'
    obtain ⟨-, hB₂, hw₁'⟩ := step_write_iff.1 hs₁
    subst w₁'
    have hj₂ := Heap.join_set hj₁
      (Heap.not_mem_right hj₁ (by simp : x ∈ (h.set x v).dom)) v'
    rw [set_set] at hj₂
    exact ⟨hB₂, join_cancel hj₁' hj₂, rfl⟩
  have h₂ : (model 𝔸).Mt.RefNom n (Tree.bind (allocT v') Tree.ret)
      (Tree.bind (allocT v) fun x : 𝔸 => Tree.bind (writeT x v') fun _ => Tree.ret x) h := by
    refine Machine.refNom_one_two (a := allocA v) (a' := allocA v')
      (b := fun x : 𝔸 => writeA x v')
      (k := fun (x : 𝔸) _ => Tree.ret x) (fun π hπ (x : 𝔸) => ?_)
      (fun x : 𝔸 => ⟨{x}, fun π hπ _ =>
        Machine.supports_ret_of_supp (supp_name x).subset π hπ⟩) ?_
    · have hvπ : π • v' = v' :=
        smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hv' ha))
      have e : π • writeT x v' = writeT (π • x) v' := by
        have e0 : π • writeT x v' = writeT (π • x) (π • v') := Tree.smul_op π (writeA x v')
        rw [e0, hvπ]
      show π • Tree.bind (writeT x v') (fun _ => Tree.ret x) =
        Tree.bind (writeT (π • x) v') fun _ => Tree.ret (π • x)
      rw [Tree.smul_bind, e]
      congr 1
      funext _
      exact Tree.smul_ret π x
    · intro g w B (x' : 𝔸) w'' h₁' hBn hj hs hj'
      obtain ⟨hB, hxw, -, hw''⟩ := step_alloc_iff.1 hs
      subst B w''
      have hxd : x' ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
      have hxv : x' ∉ supp v := fun hin => Finset.disjoint_singleton_left.1 hBn (hv hin)
      exact ⟨x', w.set x' v, h.set x' v, PUnit.unit, step_alloc_iff.2 ⟨rfl, hxw, hxv, rfl⟩,
        Heap.join_set hj (not_mem_dom_right hj hxd) v,
        step_write_iff.2 ⟨by simp, rfl, (set_set w x' v v').symm⟩, rfl⟩
  simp only [Tree.bind_ret] at h₁ h₂
  exact Machine.agreeNom_iff.2 ⟨h₁, h₂⟩

theorem proof_agreeNom_commute {Z : Type} [Nominal 𝔸 Z] (a b : (asigD16 𝔸).Act)
    {f : (asigD16 𝔸).R a → (asigD16 𝔸).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {n : Finset 𝔸}
    {h h_a h_b hab r : Heap 𝔸} (hsa : supp a ⊆ n) (hsb : supp b ⊆ n) (hh : supp h ⊆ n)
    (h0a : (machD16 𝔸).step a h_a ≠ none) (h0b : (machD16 𝔸).step b h_b ≠ none)
    (jab : Join h_a h_b hab) (jr : Join hab r h) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act a.kind a.arg) fun x =>
        Tree.bind ((model 𝔸).act b.kind b.arg) fun y => Tree.ret (f x y))
      (Tree.bind ((model 𝔸).act b.kind b.arg) fun y =>
        Tree.bind ((model 𝔸).act a.kind a.arg) fun x => Tree.ret (f x y)) h := by
  have hsa' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := (model 𝔸).sig) (.inl a.kind) a.arg) ⊆ n := by
    rw [ActSig.supp_act] at hsa ⊢
    exact hsa
  have hsb' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := (model 𝔸).sig) (.inl b.kind) b.arg) ⊆ n := by
    rw [ActSig.supp_act] at hsb ⊢
    exact hsb
  have loc : ∀ c : (asigD16 𝔸).Act,
      (model 𝔸).Mt.LocalAct (ActSig.Act.mk (S := (model 𝔸).sig) (.inl c.kind) c.arg) := fun c =>
    Ref.Model.mt_localAct localActD16 Heap.w1 _
  exact Machine.agreeNom_commute_local (M := (model 𝔸).Mt)
    (a := ActSig.Act.mk (S := (model 𝔸).sig) (.inl a.kind) a.arg)
    (b := ActSig.Act.mk (S := (model 𝔸).sig) (.inl b.kind) b.arg) (f := f)
    mt_equivariant mt_noInvent Heap.w1 hf hsa' hsb' hh (loc a) (loc b)
    (fun e => h0a ((mt_step a.kind a.arg h_a).symm.trans e))
    (fun e => h0b ((mt_step b.kind b.arg h_b).symm.trans e)) jab jr
    (fun w O e => step_nonemptyD16 a ((mt_step a.kind a.arg w).symm.trans e))
    (fun w O e => step_nonemptyD16 b ((mt_step b.kind b.arg w).symm.trans e))

end SC.Std

end SSA.Designated
