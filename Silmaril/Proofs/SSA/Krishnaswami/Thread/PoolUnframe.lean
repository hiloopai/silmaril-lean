module

public import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnframe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Cfg.proof_setThr_self {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : σ.pool.val t = some (c, p)) : σ.setThr t c p = σ := by
  simp [Cfg.setThr, fmap_insert_eq_self h]

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_ret_inv {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {x : X} {p : Part 𝔸 W Fml} (h : Step M sem σ g t B N σ')
    (ht : σ.pool.val t = some (Tree.ret x, p)) :
    B = ∅ ∧ N = ∅ ∧ σ' = (σ.dropThr t).putOut t x p := by
  cases h with
  | ret ht' =>
    obtain ⟨hx, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain rfl := Tree.ret_inj hx
    exact ⟨rfl, rfl, rfl⟩
  | base ht' _ _ _ _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | fork ht' _ _ _ _ _ _ _ _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | stop ht' _ _ _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | stopRest ht' _ _ _ _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | join ht' _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | detach ht' _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | newlock ht' _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | acquire ht' _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | release ht' _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | destroy ht' _ =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim

theorem Step.proof_unframe {σ τ' : Cfg 𝔸 S W Fml X} {g gf f p pf z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} (h : Step M sem (σ.setThr t c pf) g t B N τ')
    (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf) (hgf : Join g f gf)
    (hF : FitsAt sem σ gf z) (hs : M.SafeD sem Q Sp D c p) (hd : Disjoint B D)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ σ' c' p' pf', Step M sem σ gf t B N σ' ∧ σ'.pool.val t = some (c', p') ∧ Join p' f pf' ∧
      τ' = σ'.setThr t c' pf' ∧ M.SafeD sem Q Sp (D ∪ N) c' p' := by
  have htf : (σ.setThr t c pf).pool.val t = some (c, pf) := FMap.val_insert_self _ _ _
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  cases h with
  | @base k v κ p₁ e z₀ B b w' h' ht' he hpe hact hj' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hts, Cfg.part_setThr] at he
    have he₀ : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e :=
      he.congr fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    have henv : Slot.env ∈ σ.slots.erase (.thr t) :=
      Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩
    obtain ⟨e₂, he₂, hge⟩ := he₀.take henv
    obtain ⟨fe, hfe, hpfe⟩ := join_assoc hpf hpe
    obtain ⟨fg, hfg, hfge⟩ := join_assoc' hfe hge
    obtain rfl := join_func hgf (join_comm hfg)
    have hBJ : BigJoin (σ.part gf) (σ.slots.erase (.thr t)) fe := by
      rw [Cfg.part_env σ g gf]
      exact BigJoin.replace henv he₂ hfge
    obtain ⟨-, hst⟩ := hs.unfold.base k v κ rfl fe.1 z₀.1 hpfe.1
    obtain ⟨h'', hj'', hsafe⟩ := hst B b w' hact hd
    obtain ⟨x, hx, hxe⟩ := join_assoc' hj'' hfe.1
    obtain rfl := join_cancel hj' hxe
    refine ⟨σ.setThr t (κ b) (h'', p.2), κ b, (h'', p.2), (h', pf.2),
      Step.base ht hBJ hpfe hact hj'', FMap.val_insert_self _ _ _, ⟨hx, hpf.2⟩, ?_, ?_⟩
    · rw [Cfg.setThr_setThr, Cfg.setThr_setThr]
    · rw [← Finset.union_assoc]
      exact hsafe
  | @fork P Qf κ p₁ pc pp pp' z₀ a T' ht' hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    obtain rfl := hz₀.func (Cfg.bigJoin_frame ht hpf hgf hF.prod _)
    obtain ⟨hth, hjh, rfl⟩ := hact.fork_inv
    obtain ⟨-, pc', pp₀, hpc', hsplit', hall⟩ := hs.unfold.fork P Qf κ rfl
    obtain rfl : pc = pc' := hP _ _ _ hpc hpc' (Sub.of_join_left hsplit)
      (Sub.trans (Sub.of_join_left hsplit') (Sub.of_join_left hpf))
    obtain ⟨x, hx, hpcx⟩ := join_assoc hsplit' hpf
    obtain rfl : pp = x := join_cancel (join_comm hsplit) (join_comm hpcx)
    obtain ⟨y, hy, hyf⟩ := join_xchg hx hjh
    have haD : a ∉ D := Finset.disjoint_singleton_left.1 hd
    have hap₀ : a ∉ σ.pool.dom := fun h => hap (by
      show a ∈ (σ.pool.insert t _).dom
      rw [FMap.dom_insert]
      exact Finset.mem_insert_of_mem h)
    refine ⟨_, κ (Sum.inl a), y, pp',
      Step.fork ht hP hpc hsplit' hap₀ hao (TAct.fork a Qf hth hy) hF.prod haz,
      FMap.val_insert_self _ _ _, hyf, ?_, ?_⟩
    · exact congrArg (fun ρ : Cfg 𝔸 S W Fml X => ρ.setTok a Qf)
        (Cfg.frame_eq_fork σ _ t a _ (κ (Sum.inl a)) _ pf pc y pp').symm
    · rw [Finset.union_comm, ← Finset.insert_eq]
      exact (hall a haD).2 y hy
  | stop ht' _ _ _ =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    exact (hstop _ rfl).elim
  | stopRest ht' _ _ _ _ =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    exact (hstop _ rfl).elim
  | ret ht' =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    exact (hret _ rfl).elim
  | @join a κ p₁ pq p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    obtain ⟨Qj, p₀f, hj, ha, hj', rfl⟩ := hact.join_inv
    obtain ⟨Qf, p₀, hj₀, hall⟩ := hs.unfold.join a κ rfl
    obtain rfl : Qj = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans
        (hdl_sub (Sub.trans (Sub.of_join_right hj₀) (Sub.of_join_left hpf)))))
    obtain ⟨x, hx, hxh⟩ := join_xchg hj₀ hpf
    obtain rfl : p₀f = x := join_cancel hj hxh
    obtain ⟨y, hy, hyf⟩ := join_xchg hx hj'
    refine ⟨_, κ PUnit.unit, y, p', Step.join ht (TAct.join a Qj pq hj₀ ha hy),
      FMap.val_insert_self _ _ _, hyf, ?_, hall pq (hF.good.stopped a Qj pq ha) y hy⟩
    exact (Cfg.frame_eq σ _ t _ (κ PUnit.unit) pf y p').symm
  | @detach a κ p₁ p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    obtain ⟨Qj, e, hj, hQ, ha, he, rfl⟩ := hact.detach_inv
    obtain ⟨Qf, p₀, hj₀, hemp, hsafe⟩ := hs.unfold.detach a κ rfl
    obtain rfl : Qj = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans
        (hdl_sub (Sub.trans (Sub.of_join_right hj₀) (Sub.of_join_left hpf)))))
    obtain ⟨x, hx, hxh⟩ := join_xchg hj₀ hpf
    obtain rfl : p' = x := join_cancel hj hxh
    refine ⟨_, κ PUnit.unit, p₀, p', Step.detach ht (TAct.detach a Qj e hj₀ hQ ha he),
      FMap.val_insert_self _ _ _, hx, ?_, ?_⟩
    · exact (Cfg.frame_eq σ _ t _ (κ PUnit.unit) pf p₀ p').symm
    · rw [Finset.union_empty]
      exact hsafe
  | @newlock R κ p₁ r p' ℓ T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    obtain ⟨p₀f, hP, hl, hr, hj, hj', rfl⟩ := hact.newlock_inv
    obtain ⟨-, pR', p₀, hr', hj₀, hall⟩ := hs.unfold.newlock R κ rfl
    obtain rfl : r = pR' := hP _ _ _ hr hr' (Sub.of_join_left hj)
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hpf))
    obtain ⟨x, hx, hrx⟩ := join_assoc hj₀ hpf
    obtain rfl : p₀f = x := join_cancel (join_comm hj) (join_comm hrx)
    obtain ⟨y, hy, hyf⟩ := join_xchg hx hj'
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    refine ⟨_, κ ℓ, y, p', Step.newlock ht (TAct.newlock ℓ R r hP hl hr hj₀ hy),
      FMap.val_insert_self _ _ _, hyf, ?_, ?_⟩
    · exact (Cfg.frame_eq σ _ t _ (κ ℓ) pf y p').symm
    · rw [Finset.union_comm, ← Finset.insert_eq]
      exact hall ℓ hlD y hy
  | @acquire ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    obtain ⟨cl, p₀f, p₁f, hh, hj, hl, hj₁, hj', rfl⟩ := hact.acquire_inv
    obtain ⟨cl', p₀, hh', hj₀, hall⟩ := hs.unfold.acquire ℓ κ rfl
    obtain ⟨x, hx, hxc⟩ := join_xchg hj₀ hpf
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hj)
    have hch : cz.held = false := cell_plain_of_set hj hj₁ hcz hh
    obtain rfl := join_func hj₁ (cell_flip_part hj hcz (hh.trans hch.symm) true)
    have hxc' := cell_flip_part hxc hcz (hh'.trans hch.symm) true
    obtain ⟨p₁, hp₁, hp₁f⟩ := join_xchg hx hxc'
    obtain ⟨y, hy, hyf⟩ := join_xchg hp₁f hj'
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hcz).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hxc) hcz).1
    rw [hfml] at hl
    have hr : r ∈ sem cl'.fml := hF.good.free ℓ cl'.fml r hl
    refine ⟨_, κ PUnit.unit, y, p', Step.acquire ht (TAct.acquire ℓ cl' r hh' hj₀ hl hp₁ hy),
      FMap.val_insert_self _ _ _, hyf, ?_, hall r hr p₁ y hp₁ hy⟩
    rw [hfml]
    exact (Cfg.frame_eq σ _ t _ (κ PUnit.unit) pf y p').symm
  | @release ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    obtain ⟨cl, p₀f, p₁f, hh, hj, hl, hr, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨cl', q₀, pR', q₁, hh', hjq, hr', hjq₀, hall⟩ := hs.unfold.release ℓ κ rfl
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hj)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hcz).1.symm.trans
        (cell_sub_fml (Sub.trans (Sub.of_join_right hjq) (Sub.of_join_left hpf)) hcz).1
    have hP : Precise sem cl.fml := hF.good.precise ℓ _ hl
    obtain rfl : r = pR' := hP _ _ _ hr (hfml ▸ hr')
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hj))
      (Sub.trans (Sub.trans (Sub.of_join_left hjq₀) (Sub.of_join_left hjq))
        (Sub.of_join_left hpf))
    obtain ⟨yf, hyf, hryf⟩ := join_assoc hj₀ hj
    obtain ⟨yp, hyp, hryp⟩ := join_assoc hjq₀ hjq
    obtain ⟨w, hw, hrw⟩ := join_assoc hryp hpf
    obtain rfl : yf = w := join_cancel (join_comm hryf) (join_comm hrw)
    obtain ⟨x', hx', hx'c⟩ := join_xchg hyp hw
    obtain ⟨cx, hcx, -⟩ := cell_sub (Sub.of_join_right hyf)
    have hcxh : cx.held = true := (cell_sub_fml (Sub.of_join_right hyf) hcx).2 hh
    obtain rfl := join_func hj' (cell_flip_part hyf hcx (hh.trans hcxh.symm) false)
    have hx'c' := cell_flip_part hx'c hcx (hh'.trans hcxh.symm) false
    obtain ⟨y, hy, hyff⟩ := join_xchg hx' hx'c'
    rw [hfml] at hl
    refine ⟨_, κ PUnit.unit, y, _, Step.release ht (TAct.release ℓ cl' r hh' hjq hl hr' hjq₀ hy),
      FMap.val_insert_self _ _ _, hyff, ?_, ?_⟩
    · rw [hfml]
      exact (Cfg.frame_eq σ _ t _ (κ PUnit.unit) pf y _).symm
    · rw [Finset.union_empty]
      exact hall y hy
  | @destroy ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (htf.symm.trans ht'))
    obtain ⟨R, p₀f, hj, hl, hj', rfl⟩ := hact.destroy_inv
    obtain ⟨Rf, p₀, hj₀, hall⟩ := hs.unfold.destroy ℓ κ rfl
    obtain rfl : R = Rf := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right hj)).symm.trans
        (cell_full_sub (Sub.trans (Sub.of_join_right hj₀) (Sub.of_join_left hpf)))))
    obtain ⟨x, hx, hxc⟩ := join_xchg hj₀ hpf
    obtain rfl : p₀f = x := join_cancel hj hxc
    obtain ⟨y, hy, hyf⟩ := join_xchg hx hj'
    refine ⟨_, κ PUnit.unit, y, p', Step.destroy ht (TAct.destroy ℓ R r hj₀ hl hy),
      FMap.val_insert_self _ _ _, hyf, ?_, hall r (hF.good.free ℓ R r hl) y hy⟩
    exact (Cfg.frame_eq σ _ t _ (κ PUnit.unit) pf y p').symm

theorem Step.proof_safe_self {σ σ' : Cfg 𝔸 S W Fml X} {g p z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} (h : Step M sem σ g t B N σ') (ht : σ.pool.val t = some (c, p))
    (hF : FitsAt sem σ g z) (hs : M.SafeD sem Q Sp D c p) (hd : Disjoint B D)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml} (ht' : σ'.pool.val t = some (c', p')) :
    M.SafeD sem Q Sp (D ∪ N) c' p' := by
  have h₀ : Step M sem (σ.setThr t c p) g t B N σ' := by rw [Cfg.proof_setThr_self ht]; exact h
  obtain ⟨σ'', c'', p'', pf'', -, ht'', hj, rfl, hsafe⟩ :=
    h₀.proof_unframe ht (join_emp p) (join_emp g) hF hs hd hret hstop
  obtain rfl := join_func hj (join_emp p'')
  rw [Cfg.proof_setThr_self ht''] at ht'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht''.symm.trans ht'))
  exact hsafe

end Pool

end SSA
