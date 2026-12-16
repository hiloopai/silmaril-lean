module

public import Silmaril.SSA.Krishnaswami9BA.RA.LawsAlong.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/LawsAlong.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem proof_not_faults_bind_op {a : S.Act} {k : S.R a → Tree S.R X} {w : W} (h0 : M.step a w ≠ none)
    (hk : ∀ B x w', M.Step (Tree.op a) w B (Tree.ret x) w' → ¬ M.Faults (k x) w') :
    ¬ M.Faults (Tree.bind (Tree.op a) k) w := by
  rw [← Tree.node_eq_bind]
  intro hf
  rcases faults_node hf with e | ⟨B, c₁, w₁, hs, hf₁⟩
  · exact h0 e
  · obtain ⟨O, b, hstep, hmem, hsub, hav, hdw, rfl⟩ := hs.node_inv
    obtain ⟨s, hs', hd⟩ := hav
    exact hk B b w₁ (step_op_iff.2 ⟨O, b, hstep, hmem, hsub,
      hd.mono_right (supp_subset (Tree.supports_node_act hs')), hdw, rfl⟩) hf₁

theorem proof_not_faults_two {a b : S.Act} {k : S.R a → S.R b → Tree S.R X}
    (hk : ∀ x y w, ¬ M.Faults (k x y) w) (la : M.LocalAct a) (lb : M.LocalAct b)
    {h_a h_b hab r h : W} (h0a : M.step a h_a ≠ none) (h0b : M.step b h_b ≠ none)
    (jab : Join h_a h_b hab) (jr : Join hab r h) :
    ¬ M.Faults (Tree.bind (Tree.op a) fun x => Tree.bind (Tree.op b) fun y => k x y) h := by
  obtain ⟨g, hg, hj⟩ := join_assoc jab jr
  refine proof_not_faults_bind_op (la.safe h0a hj) fun B x w' hs => ?_
  obtain ⟨O, x', hstep, hmem, hsub, hda, hdw, e⟩ := step_op_iff.1 hs
  obtain rfl := Tree.ret_inj e
  obtain ⟨h_a', hj'⟩ := la.frame h0a hj hstep hmem hsub hda hdw
  obtain ⟨u', -, hju⟩ := join_assoc hg (join_comm hj')
  exact proof_not_faults_bind_op (lb.safe h0b hju) fun _ y w'' _ => hk x y w''

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_supports_bind_self {n : Finset 𝔸} {c : Tree S.R X} {d : X → Tree S.R Y}
    (hc : Supports (↑n : Set 𝔸) c) (hd : FunSupports (↑n : Set 𝔸) d) :
    Supports (↑n : Set 𝔸) (Tree.bind c d) := by
  have := Tree.supports_bind hc hd
  rwa [Set.union_self] at this

end Machine

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {X : Type} [Nominal 𝔸 X]

variable {R}

theorem AgreeAt.proof_symm {s : Finset 𝔸} {V : RA.View 𝔸} {c c' : Tree S.R X} {p : Mem}
    (h : R.AgreeAt s V c c' p) : R.AgreeAt s V c' c p :=
  ⟨fun E _ D q hs hN hq hf N q'' o => (h.exits E D q hs hN hq hf N q'' o).symm,
    fun E _ D q hs hN hq hf q' => (h.covers E D q hs hN hq hf q').symm,
    fun E _ D q hs hN hq hf q' => (h.divAt E D q hs hN hq hf q').symm,
    fun E _ D q hs hN hq hf => (h.infs E D q hs hN hq hf).symm⟩

theorem proof_agreeAt_of_agreeNom {s : Finset 𝔸} {V : RA.View 𝔸} {c c' : Tree S.R X} {p : Mem}
    (h : M.AgreeNom s c c' (R.erase p)) (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p))
    (hnf' : ¬ M.Faults c' (R.erase p)) (hsc : Supports (↑s : Set 𝔸) c)
    (hsc' : Supports (↑s : Set 𝔸) c') (hV : supp V ⊆ s) (hp : supp p ⊆ s) :
    R.AgreeAt s V c c' p := by
  have k : ∀ (E : Env 𝔸 Mem) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q →
      RKnown E D V c p q ∧ RKnown E D V c' p q := fun E _ D q hs hN hq =>
    ⟨⟨namesIn_of_named hN, hsc.mono (Finset.coe_subset.2 hs), hV.trans hs, hp.trans hs, hq⟩,
      ⟨namesIn_of_named hN, hsc'.mono (Finset.coe_subset.2 hs), hV.trans hs, hp.trans hs, hq⟩⟩
  refine ⟨fun E _ D q hs hN hq hf N q'' o => ?_, fun E _ D q hs hN hq hf q' => ?_,
    fun E _ D q hs hN hq hf q' => ?_, fun E _ D q hs hN hq hf => ?_⟩
  · exact (aExitsTo_iff hc hnf (k E D q hs hN hq).1).trans
      ((h.exits (R.eraseEnv E) D q hs (R.eraseEnv_named hN) hq (R.eraseEnv_fits hf) N q'' o).trans
        (aExitsTo_iff hc hnf' (k E D q hs hN hq).2).symm)
  · exact (aCovers_iff hc hnf (k E D q hs hN hq).1).trans
      ((h.covers (R.eraseEnv E) D q hs (R.eraseEnv_named hN) hq (R.eraseEnv_fits hf) q').trans
        (aCovers_iff hc hnf' (k E D q hs hN hq).2).symm)
  · exact (aDivAt_iff hc hnf (k E D q hs hN hq).1).trans
      ((h.divAt (R.eraseEnv E) D q hs (R.eraseEnv_named hN) hq (R.eraseEnv_fits hf) q').trans
        (aDivAt_iff hc hnf' (k E D q hs hN hq).2).symm)
  · exact (aInfs_iff hc hnf (k E D q hs hN hq).1).trans
      ((h.infs (R.eraseEnv E) D q hs (R.eraseEnv_named hN) hq (R.eraseEnv_fits hf)).trans
        (aInfs_iff hc hnf' (k E D q hs hN hq).2).symm)

end Over

open _root_.SSA.Std (SEOpD16)

section Std

variable {V : RA.View 𝔸} {p : Mem 𝔸} {n : Finset 𝔸} {l : 𝔸}

theorem proof_supp_erase_le (hp : supp p ⊆ n) : supp (𝔸 := 𝔸) (erase p) ⊆ n :=
  (supp_erase_subset p).trans hp

theorem proof_mt_ne_none {f : SEOpD16} {v : (Std.asigD16 𝔸).Arg f} {w : Heap 𝔸}
    (h : (Std.machD16 𝔸).step ⟨f, v⟩ w ≠ none) :
    (Std.modelD16 𝔸).Mt.step (ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl f) v) w ≠ none :=
  fun e => h ((Std.mt_stepD16 f v w).symm.trans e)

theorem proof_supports_unit (n : Finset 𝔸) :
    Supports (↑n : Set 𝔸) (Tree.ret PUnit.unit : (Std.modelD16 𝔸).T PUnit) :=
  Machine.supports_ret_of_supp (by rw [Std.supp_punit]; exact Finset.empty_subset _)

theorem proof_supports_readT (hl : l ∈ n) :
    Supports (↑n : Set 𝔸) (Tree.op (Std.readAD16 l) : (Std.modelD16 𝔸).T (Val 𝔸)) :=
  Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 (by
    rw [Std.supp_readAD16]
    exact Finset.singleton_subset_iff.2 hl)))

theorem proof_supports_allocT {v : Val 𝔸} (hv : supp v ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.op (Std.allocAD16 v) : (Std.modelD16 𝔸).T 𝔸) :=
  Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 (by
    rw [Std.supp_allocAD16]
    exact hv)))

theorem proof_along_read {v : Val 𝔸} (hc : Cur V p) (hv : (erase p).val l = some v) (hV : supp V ⊆ n)
    (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V ((Std.modelD16 𝔸).act SEOpD16.read l) (Tree.ret v) p := by
  have hh := proof_supp_erase_le hp
  have hl : l ∈ n := hh (Heap.dom_subset_supp _ (Heap.mem_dom_of_eq_some hv))
  exact Over.proof_agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (Std.agreeNom_readD16 hv n) hc
    (Machine.not_faults_op (a := Std.readAD16 l) (proof_mt_ne_none (Std.read_ne_none_ofD16 hv)))
    ((Std.modelD16 𝔸).Mt.not_faults_ret) (proof_supports_readT hl)
    (Machine.supports_ret_of_supp ((Heap.supp_val_subset hv).trans hh)) hV hp

theorem proof_along_write_same {v : Val 𝔸} (hc : Cur V p) (hv : (erase p).val l = some v)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V ((Std.modelD16 𝔸).act SEOpD16.write (l, v)) (Tree.ret PUnit.unit) p := by
  have hh := proof_supp_erase_le hp
  have hl : l ∈ n := hh (Heap.dom_subset_supp _ (Heap.mem_dom_of_eq_some hv))
  exact Over.proof_agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (Std.agreeNom_write_sameD16 hv n) hc
    (Machine.not_faults_op (a := Std.writeAD16 l v)
      (proof_mt_ne_none (Std.write_ne_none_ofD16 (Heap.mem_dom_of_eq_some hv) v)))
    ((Std.modelD16 𝔸).Mt.not_faults_ret)
    (Std.supports_writeTD16 hl ((Heap.supp_val_subset hv).trans hh)) (proof_supports_unit n) hV hp

theorem proof_along_write_write {v v' : Val 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (hv : supp v ⊆ n)
    (hv' : supp v' ⊆ n) (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((Std.modelD16 𝔸).act SEOpD16.write (l, v)) fun _ => (Std.modelD16 𝔸).act SEOpD16.write (l, v'))
      ((Std.modelD16 𝔸).act SEOpD16.write (l, v')) p := by
  have hh := proof_supp_erase_le hp
  have hle : l ∈ (erase p).dom := hl
  have hln : l ∈ n := hh (Heap.dom_subset_supp _ hle)
  refine Over.proof_agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (Std.agreeNom_write_writeD16 hle hh hv') hc
    ?_ (Machine.not_faults_op (a := Std.writeAD16 l v') (proof_mt_ne_none (Std.write_ne_none_ofD16 hle v')))
    (Machine.proof_supports_bind_self (Std.supports_writeTD16 hln hv)
      fun π hπ _ => Std.supports_writeTD16 hln hv' π hπ)
    (Std.supports_writeTD16 hln hv') hV hp
  refine Machine.proof_not_faults_bind_op (a := Std.writeAD16 l v)
    (proof_mt_ne_none (Std.write_ne_none_ofD16 hle v)) fun B x w' hs => ?_
  obtain ⟨-, -, rfl⟩ := Std.step_write_iffD16.1 hs
  exact Machine.not_faults_op (a := Std.writeAD16 l v')
    (proof_mt_ne_none (Std.write_ne_none_ofD16 (by simp) v'))

theorem proof_along_write_free {v : Val 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (hv : supp v ⊆ n)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((Std.modelD16 𝔸).act SEOpD16.write (l, v)) fun _ => (Std.modelD16 𝔸).act SEOpD16.free l)
      ((Std.modelD16 𝔸).act SEOpD16.free l) p := by
  have hh := proof_supp_erase_le hp
  have hle : l ∈ (erase p).dom := hl
  have hln : l ∈ n := hh (Heap.dom_subset_supp _ hle)
  refine Over.proof_agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (Std.agreeNom_write_freeD16 hln hv hh) hc
    ?_ (Machine.not_faults_op (a := Std.freeAD16 l) (proof_mt_ne_none (Std.free_ne_none_ofD16 hle)))
    (Machine.proof_supports_bind_self (Std.supports_writeTD16 hln hv)
      fun π hπ _ => Std.supports_freeTD16 hln π hπ)
    (Std.supports_freeTD16 hln) hV hp
  refine Machine.proof_not_faults_bind_op (a := Std.writeAD16 l v)
    (proof_mt_ne_none (Std.write_ne_none_ofD16 hle v)) fun B x w' hs => ?_
  obtain ⟨-, -, rfl⟩ := Std.step_write_iffD16.1 hs
  exact Machine.not_faults_op (a := Std.freeAD16 l) (proof_mt_ne_none (Std.free_ne_none_ofD16 (by simp)))

theorem proof_along_alloc_write {v v' : Val 𝔸} (hc : Cur V p) (hv : supp v ⊆ n) (hv' : supp v' ⊆ n)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((Std.modelD16 𝔸).act SEOpD16.alloc v) fun x =>
        Tree.bind ((Std.modelD16 𝔸).act SEOpD16.write (x, v')) fun _ => Tree.ret x)
      ((Std.modelD16 𝔸).act SEOpD16.alloc v') p := by
  have hh := proof_supp_erase_le hp
  refine Over.proof_agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (Std.agreeNom_alloc_writeD16 hv hv' hh) hc
    ?_ (Machine.not_faults_op (a := Std.allocAD16 v') (proof_mt_ne_none (Std.alloc_ne_noneD16 v' _)))
    (Machine.proof_supports_bind_self (proof_supports_allocT hv) fun π hπ (x : 𝔸) => ?_)
    (proof_supports_allocT hv') hV hp
  · refine Machine.proof_not_faults_bind_op (a := Std.allocAD16 v)
      (proof_mt_ne_none (Std.alloc_ne_noneD16 v _)) fun B (x : 𝔸) w' hs => ?_
    obtain ⟨-, -, -, rfl⟩ := Std.step_alloc_iffD16.1 hs
    exact Machine.proof_not_faults_bind_op (a := Std.writeAD16 x v')
      (proof_mt_ne_none (Std.write_ne_none_ofD16 (by simp) v')) fun _ _ _ _ =>
        (Std.modelD16 𝔸).Mt.not_faults_ret
  · have hvπ : π • v' = v' :=
      smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hv' ha))
    have e : π • Std.writeTD16 x v' = Std.writeTD16 (π • x) v' := by
      have e0 : π • Std.writeTD16 x v' = Std.writeTD16 (π • x) (π • v') :=
        Tree.smul_op π (Std.writeAD16 x v')
      rw [e0, hvπ]
    show π • Tree.bind (Std.writeTD16 x v') (fun _ => Tree.ret x) =
      Tree.bind (Std.writeTD16 (π • x) v') fun _ => Tree.ret (π • x)
    rw [Tree.smul_bind, e]
    congr 1
    funext _
    exact Tree.smul_ret π x

theorem proof_along_alloc_free {v : Val 𝔸} (hc : Cur V p) (hv : supp v ⊆ n) (hV : supp V ⊆ n)
    (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((Std.modelD16 𝔸).act SEOpD16.alloc v) fun x => (Std.modelD16 𝔸).act SEOpD16.free x)
      (Tree.ret PUnit.unit) p := by
  have hh := proof_supp_erase_le hp
  refine Over.proof_agreeAt_of_agreeNom (R := overT 𝔸) (p := p) (Std.agreeNom_alloc_freeD16 hh) hc
    ?_ ((Std.modelD16 𝔸).Mt.not_faults_ret)
    (Machine.proof_supports_bind_self (proof_supports_allocT hv)
      fun π _ (x : 𝔸) => Tree.smul_op π (Std.freeAD16 x))
    (proof_supports_unit n) hV hp
  refine Machine.proof_not_faults_bind_op (a := Std.allocAD16 v)
    (proof_mt_ne_none (Std.alloc_ne_noneD16 v _)) fun B (x : 𝔸) w' hs => ?_
  obtain ⟨-, -, -, rfl⟩ := Std.step_alloc_iffD16.1 hs
  exact Machine.not_faults_op (a := Std.freeAD16 x) (proof_mt_ne_none (Std.free_ne_none_ofD16 (by simp)))

theorem proof_along_commute {Z : Type} [Nominal 𝔸 Z] (a b : (Std.asigD16 𝔸).Act)
    {f : (Std.asigD16 𝔸).R a → (Std.asigD16 𝔸).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {p_a p_b pab r : Mem 𝔸}
    (hc : Cur V p) (hsa : supp a ⊆ n) (hsb : supp b ⊆ n) (hV : supp V ⊆ n) (hp : supp p ⊆ n)
    (h0a : (Std.machD16 𝔸).step a (erase p_a) ≠ none) (h0b : (Std.machD16 𝔸).step b (erase p_b) ≠ none)
    (jab : Join p_a p_b pab) (jr : Join pab r p) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((Std.modelD16 𝔸).act a.kind a.arg) fun x =>
        Tree.bind ((Std.modelD16 𝔸).act b.kind b.arg) fun y => Tree.ret (f x y))
      (Tree.bind ((Std.modelD16 𝔸).act b.kind b.arg) fun y =>
        Tree.bind ((Std.modelD16 𝔸).act a.kind a.arg) fun x => Tree.ret (f x y)) p := by
  have hh := proof_supp_erase_le hp
  have hsa' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl a.kind) a.arg) ⊆ n := by
    rw [ActSig.supp_act] at hsa ⊢
    exact hsa
  have hsb' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl b.kind) b.arg) ⊆ n := by
    rw [ActSig.supp_act] at hsb ⊢
    exact hsb
  have jab' := erase_join jab
  have jr' := erase_join jr
  refine Over.proof_agreeAt_of_agreeNom (R := overT 𝔸) (p := p)
    (Std.agreeNom_commuteD16 a b hf hsa hsb hh h0a h0b jab' jr') hc ?_ ?_ ?_ ?_ hV hp
  · exact Machine.proof_not_faults_two
      (a := ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl a.kind) a.arg)
      (b := ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl b.kind) b.arg)
      (k := fun x y => Tree.ret (f x y)) (fun _ _ _ => (Std.modelD16 𝔸).Mt.not_faults_ret)
      ((overT 𝔸).sc_localAct _) ((overT 𝔸).sc_localAct _) (proof_mt_ne_none h0a) (proof_mt_ne_none h0b)
      jab' jr'
  · exact Machine.proof_not_faults_two
      (a := ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl b.kind) b.arg)
      (b := ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl a.kind) a.arg)
      (k := fun y x => Tree.ret (f x y)) (fun _ _ _ => (Std.modelD16 𝔸).Mt.not_faults_ret)
      ((overT 𝔸).sc_localAct _) ((overT 𝔸).sc_localAct _) (proof_mt_ne_none h0b) (proof_mt_ne_none h0a)
      (join_comm jab') jr'
  · exact (Machine.supports_two
      (a := ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl a.kind) a.arg)
      (b := ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl b.kind) b.arg) (f := f) hf).mono
      (Finset.coe_subset.2 (Finset.union_subset hsa' hsb'))
  · exact (Machine.supports_two
      (a := ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl b.kind) b.arg)
      (b := ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl a.kind) a.arg)
      (f := fun y x => f x y) (fun π y x => hf π x y)).mono
      (Finset.coe_subset.2 (Finset.union_subset hsb' hsa'))

end Std

end RAV

end SSA
