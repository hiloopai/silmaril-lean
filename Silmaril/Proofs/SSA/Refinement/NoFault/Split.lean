module

public import Silmaril.SSA.Refinement.NoFault.Validity.Thms

/-!
# Splitting a pool on fault-free runs

Adaptation of **Neel Krishnaswami**'s `Step.split_right` and `split_sim`
(*ssa-v2*, `lean/SSA/Thread/PoolBeside.lean`, revised public port).
The slot and move arguments are his. The new base case and invariant
implement `notes/concurrent/refinement.md` §4.11 (O1), revision
`a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Refinement.NoFault.Proofs

open Nom SepAlg Pool Pool.LocalOutcomes
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

theorem split_right (hW : NomSepAlg.W1 𝔸 W) {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hf : ¬ ThreadFault M sem D (σ.tok.val s) c p)
    (hd : Disjoint B D) (hs₂ : σ₂.pool.val s = some (c, p)) :
    ∃ σ₂' g₁' l σ₁', BStep M sem σ₂ s B N l σ₂' ∧ BigJoin (σ₂'.part g) σ₂'.slots g₁' ∧
      Move sem σ₁ g₁ l σ₁' g₁' ∧ Split σ' σ₁' σ₂' := by
  have hs : σ.pool.val s = some (c, p) := hsp.pool.right hs₂
  have hn₁ : σ₁.pool.val s = none := hsp.pool.left_none hs₂
  have hsm₂ : s ∈ σ₂.pool.dom := FMap.mem_dom_of_eq_some hs₂
  have hk₁ : σ₁.tok.val s = none := hsp.tokL s (Finset.mem_union_left _ hsm₂)
  have hfit' : Fits sem σ' g := h.fits ⟨z, hF⟩
  cases h with
  | @base k v κ p₀ e z₀ B b w' h' ht he hpe hact hj' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have hsp' := hsp.setThr_right hn₁ hk₁ (κ b) (h', p.2)
    obtain ⟨z', hF'⟩ := hfit'
    obtain ⟨g₁', hside'⟩ := hsp'.side_exists hF'.prod
    have hsl : (σ₂.setThr s (κ b) (h', p.2)).slots = σ₂.slots := by
      rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 hsm₂)]
    have hsnd : g₁'.2 = g₁.2 := by
      have h1 := bigJoin_snd hside'
      rw [hsl] at h1
      exact h1.func ((bigJoin_snd hside).congr fun i _ =>
        (Cfg.part_snd_setThr (c' := κ b) (p' := (h', p.2)) hs₂ rfl g i).symm)
    have hnf : M.step ⟨k, v⟩ p.1 ≠ none :=
      fun bad => hf ⟨_, κ, rfl, fun ok => ok ⟨emp, p.1, join_emp p.1, .inl bad⟩⟩
    have hdv : Disjoint B (supp v) := hd.mono_right
      (supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := Sum.inl k) (v := v)
        (Tree.supports_node_act hc)))
    have hN : supp (𝔸 := 𝔸) b ∪ supp h' ⊆ supp z₀.1 ∪ supp (b, w') := by
      rw [supp_prod, hW _ _ _ hj']
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      tauto
    exact ⟨_, g₁', .quiet, σ₁, BStep.base hs₂ hnf hpe.1 hact hj' hdv hN, hside', .quiet hsnd, hsp'⟩
  | @fork P Qf κ p₀ pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have ha₁ : σ₁.pool.val a = none := FMap.not_mem_dom_iff.1 fun hm => hap (hsp.pool_sub_left hm)
    have ha₂ : a ∉ σ₂.pool.dom := fun hm => hap (hsp.pool_sub_right hm)
    have has : a ≠ s := fun e => ha₂ (e ▸ hsm₂)
    have hka₁ : σ₁.tok.val a = none := hsp.tok_left_none hz₀ haz
    have hka₂ : σ₂.tok.val a = none := hsp.tok_right_none hz₀ haz
    have hao₁ : σ₁.out.val a = none := FMap.not_mem_dom_iff.1 fun hm => hao (hsp.out_sub_left hm)
    have hsp' := (((hsp.setThr_right ha₁ hka₁ (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr_right
      hn₁ hk₁ (κ (Sum.inl a)) pp').setTok_right ha₁ hao₁ hka₁ Qf
    obtain ⟨z', hF'⟩ := hfit'
    obtain ⟨g₁', hside'⟩ := hsp'.side_exists hF'.prod
    -- the product of the second pool, without the run token of the child
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok a hside'
    rw [Cfg.tokPart_of (σ := ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a))
      pp').setTok a Qf) (FMap.val_insert_self _ _ _)] at hjr
    rw [Cfg.dropTok_setTok (σ := (σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s
      (κ (Sum.inl a)) pp') hka₂ Qf] at hr
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨fr, hfr, hppfr⟩ := join_assoc (join_comm hsplit) hpR
    obtain ⟨R', hR', hpR'⟩ := Cfg.take_thr hr (FMap.val_insert_self _ _ _)
    have hR'' := Cfg.setThr_others.1 hR'
    have hput : BigJoin ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).part g)
        ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).slots.erase (.thr s)) fr := by
      rw [Cfg.slots_setThr, Cfg.part_setThr,
        Finset.erase_insert_of_ne (fun e => has (Slot.thr.inj e))]
      exact BigJoin.put (fun hm => ha₂ (Cfg.thr_mem_slots.1 (Finset.mem_of_mem_erase hm))) hR hfr
    obtain rfl := hR''.func hput
    have hact' : TAct sem σ₁.toTbl g₁ (.fork a Qf) T' r := by
      rw [hsp.tbl]
      exact hact.frame hppfr hpR'
    refine ⟨_, g₁', .node (.fork a Qf), σ₁.withTbl T',
      BStep.fork hs₂ hP hpc hsplit ha₂ (fun hm => hao (hsp.out_sub_right hm)) hact, hside',
      .node (.fork a Qf hact' (join_comm hjr)) ?_, hsp'⟩
    exact Finset.disjoint_singleton_left.2 fun hm =>
      (Finset.mem_union.1 hm).elim (fun h => hap (hsp.pool_sub_left h))
        (fun h => hao (hsp.out_sub_left h))
  | @stop κ p₀ Qf ht htok hth hpQ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have htok₂ : σ₂.tok.val s = some Qf := (hsp.tok_right hsm₂).trans htok
    have hsp' := ((hsp.withTbl (σ.toTbl.thIns s (Qf, .stopped p))).dropThr_right hn₁).dropTok_right
      hk₁
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok s (Cfg.prod_dropThr.2 hR)
    rw [Cfg.tokPart_of (σ := σ₂.dropThr s) htok₂] at hjr
    obtain ⟨x, hx, hxr⟩ := join_assoc' hpR (join_comm hjr)
    have hth₁ : σ₁.th.val s = some (Qf, .running) := by rw [hsp.th_left]; exact hth
    have hact' : EAct sem σ₁.toTbl g₁ (.stop s p) (σ.toTbl.thIns s (Qf, .stopped p)) r := by
      refine .stop s Qf p hxr hth₁ ?_
      rw [hsp.tbl]
      exact .stop s Qf p hth hpQ hx
    exact ⟨_, r, .node (.stop s p), σ₁.withTbl _, BStep.stop hs₂ htok₂ hpQ, hr,
      .node hact' (Finset.disjoint_empty_left _), hsp'⟩
  | @stopRest κ p₀ r' Qf ht htok hpQ hth hr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have htok₂ : σ₂.tok.val s = some Qf := (hsp.tok_right hsm₂).trans htok
    obtain ⟨pr₂, hpr₂, hj⟩ := join_assoc' hr (join_comm hsp.rest)
    have hsp' := ((hsp.dropThr_right hn₁).setRest_right (join_comm hj)).dropTok_right hk₁
    have hside₀ : BigJoin (((σ₂.dropThr s).setRest pr₂).part g) ((σ₂.dropThr s).setRest pr₂).slots
        g₁ := by
      rw [Cfg.slots_setRest, Cfg.slots_dropThr, Cfg.part_setRest, Cfg.part_dropThr,
        Function.update_comm (by simp : Slot.thr s ≠ Slot.rest)]
      exact bigJoin_merge (i := Slot.thr s) (j := Slot.rest) (Cfg.thr_mem_slots.2 hsm₂)
        Cfg.rest_mem_slots (by simp) hside (by rw [Cfg.part_thr_of hs₂]; exact hpr₂)
    obtain ⟨r, hr', hjr⟩ := Cfg.bigJoin_dropTok s hside₀
    rw [Cfg.tokPart_of (σ := (σ₂.dropThr s).setRest pr₂) htok₂] at hjr
    exact ⟨_, r, .node (.stop s p), σ₁, BStep.stopRest hs₂ htok₂ hpQ hpr₂, hr',
      .node (.gone s Qf p (join_comm hjr) (by rw [hsp.th_left]; exact hth) hpQ)
        (Finset.disjoint_empty_left _), hsp'⟩
  | @ret x p₀ ht =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have hso : s ∉ σ.out.dom := fun hm =>
      Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hs) hm
    have ho₁ : σ₁.out.val s = none := FMap.not_mem_dom_iff.1 fun hm => hso (hsp.out_sub_left hm)
    have hsp' := (hsp.dropThr_right hn₁).putOut_right ho₁ hk₁ x p
    have hside' : BigJoin (((σ₂.dropThr s).putOut s x p).part g) ((σ₂.dropThr s).putOut s x p).slots
        g₁ := by
      rw [Cfg.slots_putOut, Cfg.slots_dropThr, Cfg.part_putOut, Cfg.part_dropThr]
      have h1 := BigJoin.move (k := Slot.out s) (Cfg.thr_mem_slots.2 hsm₂)
        (fun hm => hso (hsp.out_sub_right (Cfg.out_mem_slots.1 hm))) hside
      rwa [Cfg.part_thr_of hs₂] at h1
    exact ⟨_, g₁, .quiet, σ₁, BStep.ret hs₂, hside', .quiet rfl, hsp'⟩
  | @join a κ p₀ pq p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.join hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.join hact, hs', hm, hsp'⟩
  | @detach a κ p₀ p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.detach hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.detach hact, hs', hm, hsp'⟩
  | @newlock R κ p₀ r p' ℓ T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.newlock hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.newlock hact, hs', hm, hsp'⟩
  | @acquire ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.acquire hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.acquire hact, hs', hm, hsp'⟩
  | @release ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.release hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.release hact, hs', hm, hsp'⟩
  | @destroy ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.destroy hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.destroy hact, hs', hm, hsp'⟩

section Sims

variable {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem split_sim (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (W3 M sem E).joined
      (fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Known E u.1 u.2.1 u.2.2 ∧ Free M sem E u) where
  step := by
    rintro _ _ u' ⟨hJ, hD, hG⟩ hstep
    cases hJ with
    | @mk D D₁ σ σ₁ σ₂ g₁ q hsp hside hfit hsub hids =>
      obtain rfl : D = D₁ := hD
      have hG' := And.intro (Known.step hW hG.1 hstep) (hG.2.reach (.step hstep))
      cases hstep with
      | @mk _ _ σ' _ s B N z hF hs hd =>
        have hF₁ := hsp.fitsAt_left hside hF
        have hfit' : Fits sem σ' (E.part q) := hs.fits ⟨z, hF⟩
        obtain ⟨⟨c, p⟩, hsc⟩ := FMap.mem_dom_iff.1 hs.mem_pool
        rcases hsp.pool.cases hsc with ⟨hs₁, -⟩ | ⟨hs₂, -⟩
        · obtain ⟨σ₁', hs', hsp'⟩ := hs.split_left hsp hside hF hs₁
          exact ⟨(_, σ₁', (σ₂, g₁, q)),
            Or.inl (EStep.mk
              (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
              (q := (σ₂, g₁, q)) hF₁ hs' hd),
            JRel.mk hsp' hside hfit' (Finset.Subset.refl _)
              (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)), rfl, hG'⟩
        · obtain ⟨σ₂', g₁', l, σ₁', hb, hside', hmv, hsp'⟩ :=
            split_right hW hs hsp hside hF (Cfg.supports_thr hG.1.pool hsc).2.1
              (fun hf => hG.2.now ⟨s, c, p, hsc, hf⟩)
              (hd.mono_right Finset.subset_union_left) hs₂
          obtain ⟨z', hF'⟩ := hfit'
          refine ⟨(_, σ₁', (σ₂', g₁', q)),
            Or.inr (EMove.mk
              (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
              (q := (σ₂, g₁, q)) (q' := (σ₂', g₁', q)) hF₁ (BsThr.mk hb hside') hmv
              ⟨z', hsp'.fitsAt_left hside' hF'⟩ hd),
            JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) ?_, rfl, hG'⟩
          intro a ha
          have h1 := hb.ids ha
          have h2 := @hids a
          simp only [Finset.mem_union] at h1 h2 ⊢
          tauto
  move := by
    rintro _ _ acc u' ⟨hJ, hD, hG⟩ hmove
    cases hJ with
    | @mk D D₁ σ σ₁ σ₂ g₁ q hsp hside hfit hsub hids =>
      obtain rfl : D = D₁ := hD
      have hG' := And.intro (Known.move hG.1 hmove) (hG.2.reach (.move hmove))
      cases hmove with
      | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit' hd =>
        have hF₁ := hsp.fitsAt_left hside hF
        have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D ∪ N ∪ supp z.1 :=
          hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        rcases hmv.split_env hfit' hsp hside with
          ⟨σ₁', g₁', hsp', hside', hmv₁, hnew⟩ | ⟨s, x, r, r', rfl, ho₂, hr, hj, hsp', hside'⟩
        · obtain ⟨z', hF'⟩ := hfit'
          exact ⟨acc, (_, σ₁', (σ₂, g₁', q')),
            EMove.mk (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
              (q := (σ₂, g₁, q)) (q' := (σ₂, g₁', q')) hF₁ (BsEnv.env hmE hnew hmv.ok hside')
              hmv₁ ⟨z', hsp'.fitsAt_left hside' hF'⟩ hd,
            fun h => h, JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) hids', rfl, hG'⟩
        · refine ⟨acc, (_, σ₁, ((σ₂.dropOut s).dropTok s, g₁, q')),
            EMove.mk (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
              (q := (σ₂, g₁, q)) (q' := ((σ₂.dropOut s).dropTok s, g₁, q')) hF₁
              (BsEnv.take hmE ho₂ hr hj hside')
              (Move.quiet rfl) ⟨z, hF₁⟩ hd,
            fun h => h, JRel.mk hsp' hside' hfit' (Finset.Subset.refl _) ?_, rfl, hG'⟩
          exact (Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
            hids'
  bot := by
    rintro _ _ ⟨hJ, -, -⟩ hb
    cases hJ with
    | mk hsp _ _ _ _ => exact hsp.atBot_iff.1 hb

end Sims

end SSA.Refinement.NoFault.Proofs
