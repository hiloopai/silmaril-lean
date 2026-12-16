module

public import Silmaril.SSA.Krishnaswami9BA.RA.LawsAlong.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/LawsAlong.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

namespace RAV

open _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open _root_.SSA.Std (SEOpD16)

section Std

variable {V : RA.View 𝔸} {p : Mem 𝔸} {n : Finset 𝔸} {l : 𝔸}

theorem proof_mt_ne_none {f : SEOpD16} {v : (Std.asigD16 𝔸).Arg f} {w : Heap 𝔸}
    (h : (Std.machD16 𝔸).step ⟨f, v⟩ w ≠ none) :
    (SC.Std.model 𝔸).Mt.step (ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl f) v) w ≠ none :=
  fun e => h ((SC.Std.mt_step f v w).symm.trans e)

theorem proof_supports_unit (n : Finset 𝔸) :
    Supports (↑n : Set 𝔸) (Tree.ret PUnit.unit : (SC.Std.model 𝔸).T PUnit) :=
  Machine.supports_ret_of_supp (by rw [Std.supp_punit]; exact Finset.empty_subset _)

theorem proof_supports_readT (hl : l ∈ n) :
    Supports (↑n : Set 𝔸) (Tree.op (SC.Std.readA l) : (SC.Std.model 𝔸).T (Val 𝔸)) :=
  Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 (by
    rw [SC.Std.supp_readA]
    exact Finset.singleton_subset_iff.2 hl)))

theorem proof_supports_allocT {v : Val 𝔸} (hv : supp v ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.op (SC.Std.allocA v) : (SC.Std.model 𝔸).T 𝔸) :=
  Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 (by
    rw [SC.Std.supp_allocA]
    exact hv)))

theorem proof_along_read {v : Val 𝔸} (hc : Cur V p) (hv : (erase p).val l = some v) (hV : supp V ⊆ n)
    (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V ((SC.Std.model 𝔸).act SEOpD16.read l) (Tree.ret v) p := by
  have hh := supp_erase_le hp
  have hl : l ∈ n := hh (Heap.dom_subset_supp _ (Heap.mem_dom_of_eq_some hv))
  exact Over.agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (SC.Std.agreeNom_read hv n) hc
    (Machine.not_faults_op (a := SC.Std.readA l) (proof_mt_ne_none (Std.read_ne_none_ofD16 hv)))
    ((SC.Std.model 𝔸).Mt.not_faults_ret) (proof_supports_readT hl)
    (Machine.supports_ret_of_supp ((Heap.supp_val_subset hv).trans hh)) hV hp

theorem proof_along_write_same {v : Val 𝔸} (hc : Cur V p) (hv : (erase p).val l = some v)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V ((SC.Std.model 𝔸).act SEOpD16.write (l, v)) (Tree.ret PUnit.unit) p := by
  have hh := supp_erase_le hp
  have hl : l ∈ n := hh (Heap.dom_subset_supp _ (Heap.mem_dom_of_eq_some hv))
  exact Over.agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (SC.Std.agreeNom_write_same hv n) hc
    (Machine.not_faults_op (a := SC.Std.writeA l v)
      (proof_mt_ne_none (Std.write_ne_none_ofD16 (Heap.mem_dom_of_eq_some hv) v)))
    ((SC.Std.model 𝔸).Mt.not_faults_ret)
    (SC.Std.supports_writeT hl ((Heap.supp_val_subset hv).trans hh)) (proof_supports_unit n) hV hp

theorem proof_along_write_write {v v' : Val 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (hv : supp v ⊆ n)
    (hv' : supp v' ⊆ n) (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act SEOpD16.write (l, v)) fun _ => (SC.Std.model 𝔸).act SEOpD16.write (l, v'))
      ((SC.Std.model 𝔸).act SEOpD16.write (l, v')) p := by
  have hh := supp_erase_le hp
  have hle : l ∈ (erase p).dom := hl
  have hln : l ∈ n := hh (Heap.dom_subset_supp _ hle)
  refine Over.agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (SC.Std.agreeNom_write_write hle hh hv') hc
    ?_ (Machine.not_faults_op (a := SC.Std.writeA l v') (proof_mt_ne_none (Std.write_ne_none_ofD16 hle v')))
    (Machine.supports_bind_self (SC.Std.supports_writeT hln hv)
      fun π hπ _ => SC.Std.supports_writeT hln hv' π hπ)
    (SC.Std.supports_writeT hln hv') hV hp
  refine Machine.not_faults_bind_op (a := SC.Std.writeA l v)
    (proof_mt_ne_none (Std.write_ne_none_ofD16 hle v)) fun B x w' hs => ?_
  obtain ⟨-, -, rfl⟩ := SC.Std.step_write_iff.1 hs
  exact Machine.not_faults_op (a := SC.Std.writeA l v')
    (proof_mt_ne_none (Std.write_ne_none_ofD16 (by simp) v'))

theorem proof_along_write_free {v : Val 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (hv : supp v ⊆ n)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act SEOpD16.write (l, v)) fun _ => (SC.Std.model 𝔸).act SEOpD16.free l)
      ((SC.Std.model 𝔸).act SEOpD16.free l) p := by
  have hh := supp_erase_le hp
  have hle : l ∈ (erase p).dom := hl
  have hln : l ∈ n := hh (Heap.dom_subset_supp _ hle)
  refine Over.agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (SC.Std.agreeNom_write_free hln hv hh) hc
    ?_ (Machine.not_faults_op (a := SC.Std.freeA l) (proof_mt_ne_none (Std.free_ne_none_ofD16 hle)))
    (Machine.supports_bind_self (SC.Std.supports_writeT hln hv)
      fun π hπ _ => SC.Std.supports_freeT hln π hπ)
    (SC.Std.supports_freeT hln) hV hp
  refine Machine.not_faults_bind_op (a := SC.Std.writeA l v)
    (proof_mt_ne_none (Std.write_ne_none_ofD16 hle v)) fun B x w' hs => ?_
  obtain ⟨-, -, rfl⟩ := SC.Std.step_write_iff.1 hs
  exact Machine.not_faults_op (a := SC.Std.freeA l) (proof_mt_ne_none (Std.free_ne_none_ofD16 (by simp)))

theorem proof_along_alloc_write {v v' : Val 𝔸} (hc : Cur V p) (hv : supp v ⊆ n) (hv' : supp v' ⊆ n)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act SEOpD16.alloc v) fun x =>
        Tree.bind ((SC.Std.model 𝔸).act SEOpD16.write (x, v')) fun _ => Tree.ret x)
      ((SC.Std.model 𝔸).act SEOpD16.alloc v') p := by
  have hh := supp_erase_le hp
  refine Over.agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (SC.Std.agreeNom_alloc_write hv hv' hh) hc
    ?_ (Machine.not_faults_op (a := SC.Std.allocA v') (proof_mt_ne_none (Std.alloc_ne_noneD16 v' _)))
    (Machine.supports_bind_self (proof_supports_allocT hv) fun π hπ (x : 𝔸) => ?_)
    (proof_supports_allocT hv') hV hp
  · refine Machine.not_faults_bind_op (a := SC.Std.allocA v)
      (proof_mt_ne_none (Std.alloc_ne_noneD16 v _)) fun B (x : 𝔸) w' hs => ?_
    obtain ⟨-, -, -, rfl⟩ := SC.Std.step_alloc_iff.1 hs
    exact Machine.not_faults_bind_op (a := SC.Std.writeA x v')
      (proof_mt_ne_none (Std.write_ne_none_ofD16 (by simp) v')) fun _ _ _ _ =>
        (SC.Std.model 𝔸).Mt.not_faults_ret
  · have hvπ : π • v' = v' :=
      smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hv' ha))
    have e : π • SC.Std.writeT x v' = SC.Std.writeT (π • x) v' := by
      have e0 : π • SC.Std.writeT x v' = SC.Std.writeT (π • x) (π • v') :=
        Tree.smul_op π (SC.Std.writeA x v')
      rw [e0, hvπ]
    show π • Tree.bind (SC.Std.writeT x v') (fun _ => Tree.ret x) =
      Tree.bind (SC.Std.writeT (π • x) v') fun _ => Tree.ret (π • x)
    rw [Tree.smul_bind, e]
    congr 1
    funext _
    exact Tree.smul_ret π x

theorem proof_along_alloc_free {v : Val 𝔸} (hc : Cur V p) (hv : supp v ⊆ n) (hV : supp V ⊆ n)
    (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act SEOpD16.alloc v) fun x => (SC.Std.model 𝔸).act SEOpD16.free x)
      (Tree.ret PUnit.unit) p := by
  have hh := supp_erase_le hp
  refine Over.agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (SC.Std.agreeNom_alloc_free hh) hc
    ?_ ((SC.Std.model 𝔸).Mt.not_faults_ret)
    (Machine.supports_bind_self (proof_supports_allocT hv)
      fun π _ (x : 𝔸) => Tree.smul_op π (SC.Std.freeA x))
    (proof_supports_unit n) hV hp
  refine Machine.not_faults_bind_op (a := SC.Std.allocA v)
    (proof_mt_ne_none (Std.alloc_ne_noneD16 v _)) fun B (x : 𝔸) w' hs => ?_
  obtain ⟨-, -, -, rfl⟩ := SC.Std.step_alloc_iff.1 hs
  exact Machine.not_faults_op (a := SC.Std.freeA x) (proof_mt_ne_none (Std.free_ne_none_ofD16 (by simp)))

theorem proof_along_commute {Z : Type} [Nominal 𝔸 Z] (a b : (Std.asigD16 𝔸).Act)
    {f : (Std.asigD16 𝔸).R a → (Std.asigD16 𝔸).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {p_a p_b pab r : Mem 𝔸}
    (hc : Cur V p) (hsa : supp a ⊆ n) (hsb : supp b ⊆ n) (hV : supp V ⊆ n) (hp : supp p ⊆ n)
    (h0a : (Std.machD16 𝔸).step a (erase p_a) ≠ none) (h0b : (Std.machD16 𝔸).step b (erase p_b) ≠ none)
    (jab : Join p_a p_b pab) (jr : Join pab r p) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act a.kind a.arg) fun x =>
        Tree.bind ((SC.Std.model 𝔸).act b.kind b.arg) fun y => Tree.ret (f x y))
      (Tree.bind ((SC.Std.model 𝔸).act b.kind b.arg) fun y =>
        Tree.bind ((SC.Std.model 𝔸).act a.kind a.arg) fun x => Tree.ret (f x y)) p := by
  have hh := supp_erase_le hp
  have hsa' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl a.kind) a.arg) ⊆ n := by
    rw [ActSig.supp_act] at hsa ⊢
    exact hsa
  have hsb' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl b.kind) b.arg) ⊆ n := by
    rw [ActSig.supp_act] at hsb ⊢
    exact hsb
  have jab' := erase_join jab
  have jr' := erase_join jr
  refine Over.agreeAt_of_agreeNom (R := overT 𝔸) (p := p)
    (SC.Std.agreeNom_commute a b hf hsa hsb hh h0a h0b jab' jr') hc ?_ ?_ ?_ ?_ hV hp
  · exact Machine.not_faults_two
      (a := ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl a.kind) a.arg)
      (b := ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl b.kind) b.arg)
      (k := fun x y => Tree.ret (f x y)) (fun _ _ _ => (SC.Std.model 𝔸).Mt.not_faults_ret)
      ((overT 𝔸).sc_localAct _) ((overT 𝔸).sc_localAct _) (proof_mt_ne_none h0a) (proof_mt_ne_none h0b)
      jab' jr'
  · exact Machine.not_faults_two
      (a := ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl b.kind) b.arg)
      (b := ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl a.kind) a.arg)
      (k := fun y x => Tree.ret (f x y)) (fun _ _ _ => (SC.Std.model 𝔸).Mt.not_faults_ret)
      ((overT 𝔸).sc_localAct _) ((overT 𝔸).sc_localAct _) (proof_mt_ne_none h0b) (proof_mt_ne_none h0a)
      (join_comm jab') jr'
  · exact (Machine.supports_two
      (a := ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl a.kind) a.arg)
      (b := ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl b.kind) b.arg) (f := f) hf).mono
      (Finset.coe_subset.2 (Finset.union_subset hsa' hsb'))
  · exact (Machine.supports_two
      (a := ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl b.kind) b.arg)
      (b := ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl a.kind) a.arg)
      (f := fun y x => f x y) (fun π y x => hf π x y)).mono
      (Finset.coe_subset.2 (Finset.union_subset hsb' hsa'))

end Std

end RAV

end SSA.Designated
