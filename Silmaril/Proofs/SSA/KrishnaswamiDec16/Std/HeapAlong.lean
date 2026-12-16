module

public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlong.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlong.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_agreeNom_readD16 {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (modelD16 𝔸).Mt.AgreeNom n ((modelD16 𝔸).act SEOpD16.read l) (Tree.ret v) h :=
  (Machine.agreeAlong_op_ret (M := (modelD16 𝔸).Mt) (a := readAD16 l) (b := v) fun g w hj => by
    have e : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = some {Res.mk ∅ (v, w)} := by
      rw [step_readD16, Heap.join_val hj hv]
      rfl
    exact (mt_stepD16 SEOpD16.read l w).trans e).agreeNom n

theorem proof_agreeNom_write_sameD16 {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (modelD16 𝔸).Mt.AgreeNom n ((modelD16 𝔸).act SEOpD16.write (l, v)) (Tree.ret PUnit.unit) h := by
  have key : (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind (writeTD16 l v) fun _ => Tree.ret PUnit.unit) (Tree.ret PUnit.unit) h := by
    refine Machine.agreeNom_op_discard (a := writeAD16 l v) Heap.w1
      (by rw [supp_punit]; exact Finset.empty_subset _) fun g w hj => ?_
    have hw := Heap.join_val hj hv
    have hl : l ∈ w.dom := Heap.mem_dom_of_eq_some hw
    refine ⟨{Res.mk ∅ (PUnit.unit, w)}, ?_, Set.singleton_nonempty _,
      fun B b w' hmem hsub _ => ?_⟩
    · have e : (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w = some {Res.mk ∅ (PUnit.unit, w)} := by
        rw [step_writeD16, ite_eq_left hl, set_eq_self hw]
        rfl
      exact (mt_stepD16 SEOpD16.write (l, v) w).trans e
    · obtain ⟨e', -⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
      exact (Prod.mk.inj e').2
  rwa [bind_unitD16] at key

theorem proof_returns_alloc_freeD16 (v : Val 𝔸) (h : Heap 𝔸) :
    (modelD16 𝔸).Mt.Returns h PUnit.unit 2
      (Tree.bind (allocTD16 v) fun x : 𝔸 =>
        Tree.bind (freeTD16 x) fun _ => Tree.ret PUnit.unit) h := by
  refine Machine.Returns.op (a := allocAD16 v) (fun _ => id) fun g w B (x : 𝔸) w' h' hj hs hj' => ?_
  obtain ⟨-, hxw, -, hw'⟩ := step_alloc_iffD16.1 hs
  subst w'
  have hxd : x ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
  have hxh := not_mem_dom_left hj hxd
  have hh' : h' = h.set x v := join_cancel hj' (Heap.join_set hj (not_mem_dom_right hj hxd) v)
  subst h'
  have hxin : x ∈ (h.set x v).dom := by simp
  refine Machine.Returns.op (a := freeAD16 x) (room_of_join (Heap.join_single hxh v))
    fun g₁ w₁ B' y w₁' h'' hj₁ hs₁ hj₁' => ?_
  obtain ⟨-, -, hw₁'⟩ := step_free_iffD16.1 hs₁
  subst w₁'
  have hj₂ := Heap.join_erase hj₁ hxin
  rw [Heap.erase_set hxh] at hj₂
  have hh'' : h'' = h := join_cancel hj₁' hj₂
  subst h''
  exact Machine.Returns.ret

theorem proof_agreeNom_alloc_freeD16 {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hh : supp h ⊆ n) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act SEOpD16.alloc v) fun x => (modelD16 𝔸).act SEOpD16.free x)
      (Tree.ret PUnit.unit) h := by
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ n := by
    rw [supp_punit]
    exact Finset.empty_subset _
  have hku : FunSupports (↑n : Set 𝔸)
      (fun _ : PUnit => (Tree.ret PUnit.unit : (modelD16 𝔸).T PUnit)) :=
    fun π hπ _ => Machine.supports_ret_of_supp hu π hπ
  have hK : FunSupports (↑n : Set 𝔸) (fun x : 𝔸 =>
      Tree.bind (freeTD16 x) fun _ => (Tree.ret PUnit.unit : (modelD16 𝔸).T PUnit)) := by
    intro π hπ x
    have e : π • freeTD16 x = freeTD16 (π • x) := Tree.smul_op π (freeAD16 x)
    rw [Tree.smul_bind, e]
    congr 1
    funext _
    exact Machine.supports_ret_of_supp hu π hπ
  have key : (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind (allocTD16 v) fun x : 𝔸 => Tree.bind (freeTD16 x) fun _ => Tree.ret PUnit.unit)
      (Tree.ret PUnit.unit) h := by
    refine Machine.agreeNom_iff.2 ⟨(proof_returns_alloc_freeD16 v h).refNom hh hu,
      Machine.refNom_ret_of_frameRun (M := (modelD16 𝔸).Mt) hh hu fun g ⟨w, hj⟩ F => ?_⟩
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (F ∪ n ∪ supp w ∪ supp v)
    simp only [Finset.mem_union, not_or] at hx
    obtain ⟨⟨⟨hxF, hxn⟩, hxw⟩, hxv⟩ := hx
    have hxd : x ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
    have hxg := not_mem_dom_right hj hxd
    have hs₁ : (modelD16 𝔸).Mt.Step (Tree.op (allocAD16 v)) w {x} (Tree.ret x) (w.set x v) :=
      step_alloc_iffD16.2 ⟨rfl, hxw, hxv, rfl⟩
    have hs₂ : (modelD16 𝔸).Mt.Step (Tree.op (freeAD16 x)) (w.set x v) ∅ (Tree.ret PUnit.unit) w :=
      step_free_iffD16.2 ⟨by simp, rfl, (Heap.erase_set hxd v).symm⟩
    have r₂ := Machine.FrameRun.op_bind (a := freeAD16 x) hku (Heap.join_set hj hxg v) hs₂ hj
      (Finset.disjoint_empty_left (F ∪ {x})) (Finset.disjoint_empty_left _)
      (Machine.FrameRun.ret (F ∪ {x} ∪ ∅) PUnit.unit h)
    exact ⟨_, Machine.FrameRun.op_bind (a := allocAD16 v) hK hj hs₁ (Heap.join_set hj hxg v)
      (Finset.disjoint_singleton_left.2 hxF) (Finset.disjoint_singleton_left.2 hxn) r₂⟩
  simp only [bind_unitD16] at key
  exact key

theorem proof_agreeNom_write_writeD16 {l : 𝔸} {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸}
    (hl : l ∈ h.dom) (hh : supp h ⊆ n) (hv' : supp v' ⊆ n) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act SEOpD16.write (l, v)) fun _ => (modelD16 𝔸).act SEOpD16.write (l, v'))
      ((modelD16 𝔸).act SEOpD16.write (l, v')) h := by
  have hsa' : supp (𝔸 := 𝔸) (writeAD16 l v') ⊆ n :=
    supp_writeA_subsetD16 (hh (Heap.dom_subset_supp h hl)) hv'
  have h₁ : (modelD16 𝔸).Mt.RefNom n
      (Tree.bind (writeTD16 l v) fun _ => Tree.bind (writeTD16 l v') Tree.ret)
      (Tree.bind (writeTD16 l v') Tree.ret) h := by
    refine Machine.refNom_two_one (a := writeAD16 l v) (a' := writeAD16 l v')
      (b := fun _ => writeAD16 l v') (k := fun _ => Tree.ret)
      mt_noInventD16 Heap.w1 hsa' hh (funSupports_retD16 n) ?_
    intro g w B x w' h₁ _ hj hs hj'
    obtain ⟨hlw, hB, hw'⟩ := step_write_iffD16.1 hs
    subst B w'
    have hlg := Heap.not_mem_right hj hl
    have hh₁ : h₁ = h.set l v := join_cancel hj' (Heap.join_set hj hlg v)
    subst h₁
    refine ⟨PUnit.unit, w.set l v', h.set l v', step_write_iffD16.2 ⟨hlw, rfl, rfl⟩,
      Heap.join_set hj hlg v', fun g' _ => room_of_dom_subset (h := h.set l v)
        (h₂ := h.set l v') (Finset.Subset.refl _) g', ?_⟩
    intro g₁ w₁ B₂ y w₁' h₂ hj₁ hs₁ hj₁'
    obtain ⟨-, hB₂, hw₁'⟩ := step_write_iffD16.1 hs₁
    subst w₁'
    have hj₂ := Heap.join_set hj₁
      (Heap.not_mem_right hj₁ (by simp : l ∈ (h.set l v).dom)) v'
    rw [set_set] at hj₂
    exact ⟨hB₂, join_cancel hj₁' hj₂, rfl⟩
  have h₂ : (modelD16 𝔸).Mt.RefNom n (Tree.bind (writeTD16 l v') Tree.ret)
      (Tree.bind (writeTD16 l v) fun _ => Tree.bind (writeTD16 l v') Tree.ret) h := by
    refine Machine.refNom_one_two (a := writeAD16 l v) (a' := writeAD16 l v')
      (b := fun _ => writeAD16 l v') (k := fun _ => Tree.ret)
      (fun π hπ _ => ?_) (fun _ => ⟨∅, fun π _ x => Tree.smul_ret π x⟩) ?_
    · show π • Tree.bind (writeTD16 l v') Tree.ret = Tree.bind (writeTD16 l v') Tree.ret
      rw [Tree.bind_ret]
      exact Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 hsa')) π hπ
    · intro g w B x' w'' h₁' _ hj hs hj'
      obtain ⟨hlw, hB, hw''⟩ := step_write_iffD16.1 hs
      subst B w''
      exact ⟨PUnit.unit, w.set l v, h.set l v, PUnit.unit, step_write_iffD16.2 ⟨hlw, rfl, rfl⟩,
        Heap.join_set hj (Heap.not_mem_right hj hl) v,
        step_write_iffD16.2 ⟨by simp, rfl, (set_set w l v v').symm⟩, rfl⟩
  simp only [Tree.bind_ret] at h₁ h₂
  exact Machine.agreeNom_iff.2 ⟨h₁, h₂⟩

variable {X : Type} [Nominal 𝔸 X]

theorem proof_refNom_free_stuckD16 {l : 𝔸} {h : Heap 𝔸} {n : Finset 𝔸} (hl : l ∉ h.dom) (hln : l ∈ n)
    (hh : supp h ⊆ n) (k : PUnit → (modelD16 𝔸).T X) (c' : (modelD16 𝔸).T X) :
    (modelD16 𝔸).Mt.RefNom n (Tree.bind (freeTD16 l) k) c' h :=
  Machine.refNom_op_stay (a := freeAD16 l) (supp_freeA_subsetD16 hln) hh fun g w B x w' h' hj hs hj' => by
    obtain ⟨hlw, -, hw'⟩ := step_free_iffD16.1 hs
    subst w'
    have hin : l ∈ (w.erase l).dom := by
      rw [Heap.join_dom hj']
      exact Finset.mem_union_right _ (mem_dom_right hj hlw hl)
    exact (Finset.notMem_erase l w.dom hin).elim

theorem proof_write_stayD16 {l : 𝔸} {v : Val 𝔸} {h g w w' h' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit}
    (hl : l ∉ h.dom) (hj : Join h g w)
    (hs : (modelD16 𝔸).Mt.Step (Tree.op (writeAD16 l v)) w B (Tree.ret x) w') (hj' : Join h' g w') :
    B = ∅ ∧ h' = h := by
  obtain ⟨hlw, hB, hw'⟩ := step_write_iffD16.1 hs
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

theorem proof_agreeNom_write_freeD16 {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hln : l ∈ n)
    (hv : supp v ⊆ n) (hh : supp h ⊆ n) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act SEOpD16.write (l, v)) fun _ => (modelD16 𝔸).act SEOpD16.free l)
      ((modelD16 𝔸).act SEOpD16.free l) h := by
  have hsa' : supp (𝔸 := 𝔸) (freeAD16 l) ⊆ n := supp_freeA_subsetD16 hln
  have h₁ : (modelD16 𝔸).Mt.RefNom n
      (Tree.bind (writeTD16 l v) fun _ => Tree.bind (freeTD16 l) Tree.ret)
      (Tree.bind (freeTD16 l) Tree.ret) h := by
    by_cases hl : l ∈ h.dom
    · refine Machine.refNom_two_one (a := writeAD16 l v) (a' := freeAD16 l)
        (b := fun _ => freeAD16 l) (k := fun _ => Tree.ret)
        mt_noInventD16 Heap.w1 hsa' hh (funSupports_retD16 n) ?_
      intro g w B x w' h₁ _ hj hs hj'
      obtain ⟨hlw, hB, hw'⟩ := step_write_iffD16.1 hs
      subst B w'
      have hlg := Heap.not_mem_right hj hl
      have hh₁ : h₁ = h.set l v := join_cancel hj' (Heap.join_set hj hlg v)
      subst h₁
      refine ⟨PUnit.unit, w.erase l, h.erase l, step_free_iffD16.2 ⟨hlw, rfl, rfl⟩,
        Heap.join_erase hj hl, fun g' _ => room_of_dom_subset (h := h.set l v)
          (h₂ := h.erase l) ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _)) g',
        ?_⟩
      intro g₁ w₁ B₂ y w₁' h₂ hj₁ hs₁ hj₁'
      obtain ⟨-, hB₂, hw₁'⟩ := step_free_iffD16.1 hs₁
      subst w₁'
      have hj₂ := Heap.join_erase hj₁ (by simp : l ∈ (h.set l v).dom)
      rw [erase_set_eq] at hj₂
      exact ⟨hB₂, join_cancel hj₁' hj₂, rfl⟩
    · refine Machine.refNom_op_stay (a := writeAD16 l v) (supp_writeA_subsetD16 hln hv) hh
        fun g w B x w' h' hj hs hj' => ?_
      obtain ⟨hB, hh'⟩ := proof_write_stayD16 hl hj hs hj'
      exact ⟨hB, hh', Machine.RefNom.refl _ _ _⟩
  have h₂ : (modelD16 𝔸).Mt.RefNom n (Tree.bind (freeTD16 l) Tree.ret)
      (Tree.bind (writeTD16 l v) fun _ => Tree.bind (freeTD16 l) Tree.ret) h := by
    by_cases hl : l ∈ h.dom
    · refine Machine.refNom_one_two (a := writeAD16 l v) (a' := freeAD16 l)
        (b := fun _ => freeAD16 l) (k := fun _ => Tree.ret)
        (fun π hπ _ => ?_) (fun _ => ⟨∅, fun π _ x => Tree.smul_ret π x⟩) ?_
      · show π • Tree.bind (freeTD16 l) Tree.ret = Tree.bind (freeTD16 l) Tree.ret
        rw [Tree.bind_ret]
        exact Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 hsa')) π hπ
      · intro g w B x' w'' h₁' _ hj hs hj'
        obtain ⟨hlw, hB, hw''⟩ := step_free_iffD16.1 hs
        subst B w''
        exact ⟨PUnit.unit, w.set l v, h.set l v, PUnit.unit, step_write_iffD16.2 ⟨hlw, rfl, rfl⟩,
          Heap.join_set hj (Heap.not_mem_right hj hl) v,
          step_free_iffD16.2 ⟨by simp, rfl, (erase_set_eq w l v).symm⟩, rfl⟩
    · exact proof_refNom_free_stuckD16 hl hln hh _ _
  simp only [Tree.bind_ret] at h₁ h₂
  exact Machine.agreeNom_iff.2 ⟨h₁, h₂⟩

theorem proof_agreeNom_alloc_writeD16 {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hv : supp v ⊆ n)
    (hv' : supp v' ⊆ n) (hh : supp h ⊆ n) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act SEOpD16.alloc v) fun x =>
        Tree.bind ((modelD16 𝔸).act SEOpD16.write (x, v')) fun _ => Tree.ret x)
      ((modelD16 𝔸).act SEOpD16.alloc v') h := by
  have hsa' : supp (𝔸 := 𝔸) (allocAD16 v') ⊆ n := by
    rw [supp_allocAD16]
    exact hv'
  have h₁ : (modelD16 𝔸).Mt.RefNom n
      (Tree.bind (allocTD16 v) fun x : 𝔸 => Tree.bind (writeTD16 x v') fun _ => Tree.ret x)
      (Tree.bind (allocTD16 v') Tree.ret) h := by
    refine Machine.refNom_two_one (a := allocAD16 v) (a' := allocAD16 v')
      (b := fun x : 𝔸 => writeAD16 x v')
      (k := fun (x : 𝔸) _ => Tree.ret x) mt_noInventD16 Heap.w1 hsa' hh (funSupports_retD16 n) ?_
    intro g w B (x : 𝔸) w' h₁ hBn hj hs hj'
    obtain ⟨hB, hxw, -, hw'⟩ := step_alloc_iffD16.1 hs
    subst B w'
    have hxd : x ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
    have hxg := not_mem_dom_right hj hxd
    have hh₁ : h₁ = h.set x v := join_cancel hj' (Heap.join_set hj hxg v)
    subst h₁
    have hxv' : x ∉ supp v' := fun hin => Finset.disjoint_singleton_left.1 hBn (hv' hin)
    refine ⟨x, w.set x v', h.set x v', step_alloc_iffD16.2 ⟨rfl, hxw, hxv', rfl⟩,
      Heap.join_set hj hxg v', fun g' _ => room_of_dom_subset (h := h.set x v)
        (h₂ := h.set x v') (Finset.Subset.refl _) g', ?_⟩
    intro g₁ w₁ B₂ y w₁' h₂ hj₁ hs₁ hj₁'
    obtain ⟨-, hB₂, hw₁'⟩ := step_write_iffD16.1 hs₁
    subst w₁'
    have hj₂ := Heap.join_set hj₁
      (Heap.not_mem_right hj₁ (by simp : x ∈ (h.set x v).dom)) v'
    rw [set_set] at hj₂
    exact ⟨hB₂, join_cancel hj₁' hj₂, rfl⟩
  have h₂ : (modelD16 𝔸).Mt.RefNom n (Tree.bind (allocTD16 v') Tree.ret)
      (Tree.bind (allocTD16 v) fun x : 𝔸 => Tree.bind (writeTD16 x v') fun _ => Tree.ret x) h := by
    refine Machine.refNom_one_two (a := allocAD16 v) (a' := allocAD16 v')
      (b := fun x : 𝔸 => writeAD16 x v')
      (k := fun (x : 𝔸) _ => Tree.ret x) (fun π hπ (x : 𝔸) => ?_)
      (fun x : 𝔸 => ⟨{x}, fun π hπ _ =>
        Machine.supports_ret_of_supp (supp_name x).subset π hπ⟩) ?_
    · have hvπ : π • v' = v' :=
        smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hv' ha))
      have e : π • writeTD16 x v' = writeTD16 (π • x) v' := by
        have e0 : π • writeTD16 x v' = writeTD16 (π • x) (π • v') := Tree.smul_op π (writeAD16 x v')
        rw [e0, hvπ]
      show π • Tree.bind (writeTD16 x v') (fun _ => Tree.ret x) =
        Tree.bind (writeTD16 (π • x) v') fun _ => Tree.ret (π • x)
      rw [Tree.smul_bind, e]
      congr 1
      funext _
      exact Tree.smul_ret π x
    · intro g w B (x' : 𝔸) w'' h₁' hBn hj hs hj'
      obtain ⟨hB, hxw, -, hw''⟩ := step_alloc_iffD16.1 hs
      subst B w''
      have hxd : x' ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
      have hxv : x' ∉ supp v := fun hin => Finset.disjoint_singleton_left.1 hBn (hv hin)
      exact ⟨x', w.set x' v, h.set x' v, PUnit.unit, step_alloc_iffD16.2 ⟨rfl, hxw, hxv, rfl⟩,
        Heap.join_set hj (not_mem_dom_right hj hxd) v,
        step_write_iffD16.2 ⟨by simp, rfl, (set_set w x' v v').symm⟩, rfl⟩
  simp only [Tree.bind_ret] at h₁ h₂
  exact Machine.agreeNom_iff.2 ⟨h₁, h₂⟩

theorem proof_read_nonemptyD16 {l : 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = some O) : O.Nonempty := by
  rw [step_readD16] at h
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Set.singleton_nonempty _

theorem proof_write_nonemptyD16 {l : 𝔸} {v : Val 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (PUnit × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w = some O) : O.Nonempty := by
  rw [step_writeD16] at h
  by_cases hl : l ∈ w.dom
  · rw [ite_eq_left hl] at h
    obtain rfl := Option.some.inj h
    exact Set.singleton_nonempty _
  · rw [ite_eq_right hl] at h
    cases h

theorem proof_alloc_nonemptyD16 {v : Val 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (𝔸 × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ w = some O) : O.Nonempty := by
  rw [step_allocD16] at h
  obtain rfl := Option.some.inj h
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w ∪ supp v)
  rw [Finset.mem_union, not_or] at hx
  exact ⟨_, x, hx.1, hx.2, rfl⟩

theorem proof_free_nonemptyD16 {l : 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (PUnit × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w = some O) : O.Nonempty := by
  rw [step_freeD16] at h
  by_cases hl : l ∈ w.dom
  · rw [ite_eq_left hl] at h
    obtain rfl := Option.some.inj h
    exact Set.singleton_nonempty _
  · rw [ite_eq_right hl] at h
    cases h

theorem proof_flip_nonempty {t : PUnit} {w : Heap 𝔸} {O : Set (Res 𝔸 ((PUnit ⊕ PUnit) × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.flip, t⟩ w = some O) : O.Nonempty := by
  rw [step_flip] at h
  obtain rfl := Option.some.inj h
  exact ⟨_, Or.inl rfl⟩

theorem proof_step_nonemptyD16 (a : (asigD16 𝔸).Act) {w : Heap 𝔸}
    {O : Set (Res 𝔸 ((asigD16 𝔸).Ret a.kind × Heap 𝔸))} (h : (machD16 𝔸).step a w = some O) :
    O.Nonempty := by
  obtain ⟨k, arg⟩ := a
  cases k with
  | read => exact proof_read_nonemptyD16 (𝔸 := 𝔸) (l := arg) h
  | write =>
    exact proof_write_nonemptyD16 (𝔸 := 𝔸) (l := (arg : 𝔸 × Val 𝔸).1) (v := (arg : 𝔸 × Val 𝔸).2) h
  | alloc => exact proof_alloc_nonemptyD16 (𝔸 := 𝔸) (v := arg) h
  | free => exact proof_free_nonemptyD16 (𝔸 := 𝔸) (l := arg) h
  | flip => exact proof_flip_nonempty (𝔸 := 𝔸) (t := arg) h

theorem proof_agreeNom_commuteD16 {Z : Type} [Nominal 𝔸 Z] (a b : (asigD16 𝔸).Act)
    {f : (asigD16 𝔸).R a → (asigD16 𝔸).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {n : Finset 𝔸}
    {h h_a h_b hab r : Heap 𝔸} (hsa : supp a ⊆ n) (hsb : supp b ⊆ n) (hh : supp h ⊆ n)
    (h0a : (machD16 𝔸).step a h_a ≠ none) (h0b : (machD16 𝔸).step b h_b ≠ none)
    (jab : Join h_a h_b hab) (jr : Join hab r h) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act a.kind a.arg) fun x =>
        Tree.bind ((modelD16 𝔸).act b.kind b.arg) fun y => Tree.ret (f x y))
      (Tree.bind ((modelD16 𝔸).act b.kind b.arg) fun y =>
        Tree.bind ((modelD16 𝔸).act a.kind a.arg) fun x => Tree.ret (f x y)) h := by
  have hsa' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := (modelD16 𝔸).sig) (.inl a.kind) a.arg) ⊆ n := by
    rw [ActSig.supp_act] at hsa ⊢
    exact hsa
  have hsb' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := (modelD16 𝔸).sig) (.inl b.kind) b.arg) ⊆ n := by
    rw [ActSig.supp_act] at hsb ⊢
    exact hsb
  have loc : ∀ c : (asigD16 𝔸).Act,
      (modelD16 𝔸).Mt.LocalAct (ActSig.Act.mk (S := (modelD16 𝔸).sig) (.inl c.kind) c.arg) := fun c =>
    Ref.ModelD16.mt_localAct localActD16 Heap.w1 _
  exact Machine.agreeNom_commute_local (M := (modelD16 𝔸).Mt)
    (a := ActSig.Act.mk (S := (modelD16 𝔸).sig) (.inl a.kind) a.arg)
    (b := ActSig.Act.mk (S := (modelD16 𝔸).sig) (.inl b.kind) b.arg) (f := f)
    mt_equivariantD16 mt_noInventD16 Heap.w1 hf hsa' hsb' hh (loc a) (loc b)
    (fun e => h0a ((mt_stepD16 a.kind a.arg h_a).symm.trans e))
    (fun e => h0b ((mt_stepD16 b.kind b.arg h_b).symm.trans e)) jab jr
    (fun w O e => proof_step_nonemptyD16 a ((mt_stepD16 a.kind a.arg w).symm.trans e))
    (fun w O e => proof_step_nonemptyD16 b ((mt_stepD16 b.kind b.arg w).symm.trans e))

end Std

end SSA
