module

public import Silmaril.Proofs.SSA.Refinement.StopTransfer.Handle

/-! Single-step replay with a fresh principal id in Neel Krishnaswami's pool model.
Independent proof for *ssa-v2*, invariant-safety §§1.1, 4, 5. -/

@[expose] public section

namespace SSA.Refinement.StopTransfer.Proofs

open Nom SepAlg Pool Filter
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] {S : ActSig.{u}}

variable [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {t a i : A} {φ : F} {p r g z : Part A W F}
  {c : Tree (thrSigF A F S).R X}

variable {T U : Tbl A W F} {l : Lbl A W F}

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem ins_comm (h : i ≠ a) (y : F × ThrE (Part A W F)) :
    (T.thIns i y).thIns a (φ, .running) = (T.thIns a (φ, .running)).thIns i y := by
  simp only [Tbl.thIns, FMap.insert_comm _ h]

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem del_comm (h : a ≠ i) :
    (T.thDel i).thIns a (φ, .running) = (T.thIns a (φ, .running)).thDel i := by
  simp only [Tbl.thIns, Tbl.thDel, fmap_erase_insert_comm _ h]

private theorem act (h : TAct sem T p l U r) (φ : F) :
    ∀ᶠ a in cofinite, TAct sem (T.thIns a (φ, .running)) p l (U.thIns a (φ, .running)) r := by
  cases h with
  | fork i Q ht hj =>
    filter_upwards [eventually_cofinite_ne i] with a ha
    rw [ins_comm ha.symm]
    exact .fork i Q (by simpa [Tbl.thIns, ha.symm] using ht) hj
  | stop i Q pq ht hm hj =>
    filter_upwards [eventually_cofinite_ne i] with a ha
    rw [ins_comm ha.symm]
    exact .stop i Q pq (by simpa [Tbl.thIns, ha.symm] using ht) hm hj
  | join i Q pq hj ht hk =>
    filter_upwards [eventually_cofinite_ne i] with a ha
    rw [del_comm ha]
    exact .join i Q pq hj (by simpa [Tbl.thIns, ha.symm] using ht) hk
  | detach i Q e hj he ht hm =>
    filter_upwards [eventually_cofinite_ne i] with a ha
    rw [del_comm ha]
    exact .detach i Q e hj he (by simpa [Tbl.thIns, ha.symm] using ht) hm
  | newlock i Q p h₁ h₂ h₃ h₄ h₅ => exact .of_forall fun _ => .newlock i Q p h₁ h₂ h₃ h₄ h₅
  | acquire i cl p h₁ h₂ h₃ h₄ h₅ => exact .of_forall fun _ => .acquire i cl p h₁ h₂ h₃ h₄ h₅
  | release i cl p h₁ h₂ h₃ h₄ h₅ h₆ => exact .of_forall fun _ => .release i cl p h₁ h₂ h₃ h₄ h₅ h₆
  | destroy i Q p h₁ h₂ h₃ => exact .of_forall fun _ => .destroy i Q p h₁ h₂ h₃

private theorem envAct (h : EAct sem T p l U r) (φ : F) :
    ∀ᶠ a in cofinite, EAct sem (T.thIns a (φ, .running)) p l (U.thIns a (φ, .running)) r := by
  cases h with
  | fork i Q h hj => exact (act h φ).mono fun _ ha => .fork i Q ha hj
  | node hp h => exact (act h φ).mono fun _ ha => .node hp ha
  | gone i Q pq hj ht hm =>
    filter_upwards [eventually_cofinite_ne i] with a ha
    exact .gone i Q pq hj (by simpa [Tbl.thIns, ha.symm] using ht) hm
  | stop i Q pq hj ht h =>
    filter_upwards [eventually_cofinite_ne i, act h φ] with a ha hh
    exact .stop i Q pq hj (by simpa [Tbl.thIns, ha.symm] using ht) hh

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
theorem here (h : σ.pool.val i = some (c, p)) (t a : A) (φ : F) :
    (relay t a φ σ).pool.val (Equiv.swap t a i) = some (c, p) :=
  (rekey_val ..).trans h

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem setThr (t a : A) (φ : F) (σ : Cfg A S W F X) (i : A)
    (c : Tree (thrSigF A F S).R X) (p : Part A W F) :
    relay t a φ (σ.setThr i c p) = (relay t a φ σ).setThr (Equiv.swap t a i) c p := by
  simp only [relay, Cfg.setThr, rekey_insert]

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem withTbl (t a : A) (φ : F) (σ : Cfg A S W F X) (T : Tbl A W F) :
    relay t a φ (σ.withTbl T) = (relay t a φ σ).withTbl (T.thIns a (φ, .running)) := rfl

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {B N : Finset A}

/-- Until the principal disappears, every step carries over with exactly the
same binders and learned names. Even a base step sees the old whole world. -/
theorem step (h : Step M sem σ g i B N τ) (hf : FitsAt sem σ g z)
    (ht : t ∈ σ.pool.dom) (hk : σ.tok.val t = some φ) (live : t ∈ τ.pool.dom) :
    ∀ᶠ a in cofinite,
      Step M sem (relay t a φ σ) (pad t a φ g) (Equiv.swap t a i) B N (relay t a φ τ) := by
  cases h with
  | base hi he hj hs hw =>
    filter_upwards [relay_fit hf ht hk] with a hfit
    rw [setThr]
    have hit := here hi t a φ
    obtain ⟨b, hb, hp⟩ := hfit.1.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hit))
    rw [Cfg.part_thr_of hit] at hp
    have eq := BigJoin.func hf.prod (BigJoin.of_take
      (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hi)) he (by rwa [Cfg.part_thr_of hi]))
    subst z
    have same := join_cancel (join_comm hp.1) (join_comm hj.1)
    rw [← same] at hw
    exact Step.base (z := pad a a φ _) hit hb hp hs hw
  | @fork _ _ _ _ _ _ _ w j _ hi prec hm hj hn ho ha hb no =>
    have ne : j ≠ t := fun eq => hn (eq.symm ▸ ht)
    have eq := BigJoin.func hf.prod hb
    subst w
    filter_upwards [eventually_cofinite_ne j, act ha φ, relay_fit hf ht hk] with a hne hact hfit
    have he := Equiv.swap_apply_of_ne_of_ne ne hne.symm
    have fresh : j ∉ (relay t a φ σ).pool.dom := by
      apply FMap.not_mem_dom_iff.mpr
      rw [← he, show (relay t a φ σ).pool = rekey (Equiv.swap t a) σ.pool from rfl, rekey_val]
      exact FMap.val_eq_none hn
    have st := Step.fork (M := M) (here hi t a φ) prec hm hj fresh ho hact hfit.1.prod
      (by simpa [pad, hne.symm] using no)
    simpa only [relay, Cfg.setThr, Cfg.setTok, Cfg.withTbl, rekey_insert, he] using st
  | stop hi ho he hm =>
    have ne : i ≠ t := (Finset.ne_of_mem_erase live).symm
    filter_upwards [eventually_cofinite_ne i] with a ha
    have eq := Equiv.swap_apply_of_ne_of_ne ne ha.symm
    have ht' := here hi t a φ
    rw [eq] at ht' ⊢
    have tok : (relay t a φ σ).tok.val i = σ.tok.val i := by simp [relay, rekey, eq]
    have tab : (relay t a φ σ).th.val i = σ.th.val i := by simp [relay, Tbl.thIns, ha.symm]
    have st := Step.stop (M := M) (g := pad t a φ g) ht' (tok.trans ho) (tab.trans he) hm
    simpa only [relay, Cfg.dropTok, Cfg.dropThr, Cfg.withTbl, rekey_erase, eq, ins_comm ha.symm]
      using st
  | stopRest hi ho hm he hj =>
    have ne : i ≠ t := (Finset.ne_of_mem_erase live).symm
    filter_upwards [eventually_cofinite_ne i] with a ha
    have eq := Equiv.swap_apply_of_ne_of_ne ne ha.symm
    have ht' := here hi t a φ
    rw [eq] at ht' ⊢
    have tok : (relay t a φ σ).tok.val i = σ.tok.val i := by simp [relay, rekey, eq]
    have tab : (relay t a φ σ).th.val i = σ.th.val i := by simp [relay, Tbl.thIns, ha.symm]
    have st := Step.stopRest (M := M) (g := pad t a φ g) ht' (tok.trans ho) hm (tab.trans he) hj
    simpa only [relay, Cfg.dropTok, Cfg.dropThr, Cfg.setRest, rekey_erase, eq] using st
  | ret hi =>
    have ne : i ≠ t := (Finset.ne_of_mem_erase live).symm
    filter_upwards [eventually_cofinite_ne i] with a ha
    have eq := Equiv.swap_apply_of_ne_of_ne ne ha.symm
    have st := Step.ret (M := M) (sem := sem) (g := pad t a φ g) (here hi t a φ)
    simpa only [relay, Cfg.dropThr, Cfg.putOut, rekey_erase, eq] using st
  | join hi ha =>
    filter_upwards [act ha φ] with a hact
    rw [setThr, withTbl]
    exact .join (here hi t a φ) hact
  | detach hi ha =>
    filter_upwards [act ha φ] with a hact
    rw [setThr, withTbl]
    exact .detach (here hi t a φ) hact
  | newlock hi ha =>
    filter_upwards [act ha φ] with a hact
    rw [setThr, withTbl]
    exact .newlock (here hi t a φ) hact
  | acquire hi ha =>
    filter_upwards [act ha φ] with a hact
    rw [setThr, withTbl]
    exact .acquire (here hi t a φ) hact
  | release hi ha =>
    filter_upwards [act ha φ] with a hact
    rw [setThr, withTbl]
    exact .release (here hi t a φ) hact
  | destroy hi ha =>
    filter_upwards [act ha φ] with a hact
    rw [setThr, withTbl]
    exact .destroy (here hi t a φ) hact

variable {m : MvLbl A W F X} {g' z' : Part A W F}

omit [∀ k, Nominal A (S.Ret k)] in
private theorem move_keys (mv : Move sem σ g m τ g') (hf : FitsAt sem σ g z)
    (ht : t ∈ σ.pool.dom) (φ : F) :
    ∀ᶠ a in cofinite, Move sem (relay t a φ σ) g m (relay t a φ τ) g' := by
  cases mv with
  | quiet h => exact .of_forall fun _ => .quiet h
  | @node _ l T ha hd =>
    filter_upwards [envAct ha φ, l.new.eventually_cofinite_notMem] with a hact hn
    rw [withTbl]
    refine .node hact (Finset.disjoint_left.mpr ?_)
    intro j hj
    have notin := Finset.disjoint_left.mp hd hj
    have h₁ : j ≠ t := fun eq => notin (Finset.mem_union_left _ (eq.symm ▸ ht))
    have h₂ : j ≠ a := fun eq => hn (eq ▸ hj)
    simpa [relay, rekey, Equiv.swap_apply_of_ne_of_ne h₁ h₂] using notin
  | @cont _ j _ _ _ hj hp hg =>
    have h₁ : j ≠ t := fun eq =>
      Finset.disjoint_left.mp hf.out ht (eq ▸ FMap.mem_dom_of_eq_some hj)
    filter_upwards [eventually_cofinite_ne j] with a ha
    have eq := Equiv.swap_apply_of_ne_of_ne h₁ ha.symm
    have tok : (relay t a φ σ).tok.val j = σ.tok.val j := by simp [relay, rekey, eq]
    have mv := Move.cont (sem := sem) (σ := relay t a φ σ) hj (by simpa [Cfg.tokPart, tok] using hp) hg
    rw [tok] at mv
    simpa only [relay, Cfg.dropOut, Cfg.dropTok, rekey_erase, eq] using mv

omit [∀ k, Nominal A (S.Ret k)] in
/-- Both extra tokens can be framed across any move of the original observer. -/
theorem move (mv : Move sem σ g m τ g') (hf : FitsAt sem σ g z) (hf' : FitsAt sem τ g' z')
    (ht : t ∈ σ.pool.dom) (hk : σ.tok.val t = some φ) :
    ∀ᶠ a in cofinite,
      Move sem (relay t a φ σ) (pad t a φ g) m (relay t a φ τ) (pad t a φ g') := by
  filter_upwards [move_keys mv hf ht φ, relay_fit hf ht hk,
    relay_fit hf' (mv.pool_eq.symm ▸ ht) ((mv.tok_of hf.out ht).trans hk)] with a h ha hb
  obtain ⟨_, ha₁, ha₂⟩ := ha.2
  obtain ⟨_, hb₁, hb₂⟩ := hb.2
  exact (h.frame ha₁ hb₁).frame ha₂ hb₂

end SSA.Refinement.StopTransfer.Proofs
