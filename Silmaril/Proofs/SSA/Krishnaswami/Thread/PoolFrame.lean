module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFrame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

theorem FMap.proof_insert_insert_mid {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] (m : FMap 𝔸 β) (t a : 𝔸)
    (b b' b'' : β) : ((m.insert t b).insert a b').insert t b'' = (m.insert a b').insert t b'' :=
  FMap.ext_val (funext fun x => by
    by_cases h : x = t
    · simp [h]
    · simp [FMap.val_insert, h])

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem TAct.proof_frame {T T' : Tbl 𝔸 W Fml} {p p' f pf pf' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hpf : Join p f pf) (hpf' : Join p' f pf') :
    TAct sem T pf l T' pf' := by
  cases h with
  | fork a Q ha hj =>
    obtain ⟨x, hx, hxh⟩ := join_xchg hj hpf'
    obtain rfl := join_func hpf hx
    exact .fork a Q ha hxh
  | stop a Q pq ha hpq hj =>
    obtain ⟨u, hu, hpu⟩ := join_assoc hj hpf
    obtain rfl := join_func hpf' hu
    exact .stop a Q pq ha hpq hpu
  | join a Q pq hj ha hj' =>
    obtain ⟨x, hx, hxh⟩ := join_xchg hj hpf
    obtain ⟨y, hy, hyq⟩ := join_xchg hj' hpf'
    obtain rfl := join_func hx hy
    exact .join a Q pq hxh ha hyq
  | detach a Q e hj hQ ha he =>
    obtain ⟨x, hx, hxh⟩ := join_xchg hj hpf
    obtain rfl := join_func hpf' hx
    exact .detach a Q e hxh hQ ha he
  | newlock ℓ R pR hP hl hpR hj hj' =>
    obtain ⟨x, hx, hxr⟩ := join_xchg (join_comm hj) hpf
    obtain ⟨y, hy, hyc⟩ := join_xchg hj' hpf'
    obtain rfl := join_func hx hy
    exact .newlock ℓ R pR hP hl hpR (join_comm hxr) hyc
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpf
    obtain ⟨y, hy, hyr⟩ := join_xchg hj' hpf'
    obtain ⟨x', hx', hxc'⟩ := join_xchg hj₁ hy
    obtain rfl := join_func hx hx'
    exact .acquire ℓ cl r hh hxc hl hxc' hyr
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpf
    obtain ⟨y, hy, hyc⟩ := join_xchg hj' hpf'
    obtain ⟨u, hu, hru⟩ := join_assoc hj₀ hx
    obtain rfl := join_func hy hu
    exact .release ℓ cl pR hh hxc hl hpR hru hyc
  | destroy ℓ R r hj hl hj' =>
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpf
    obtain ⟨y, hy, hyr⟩ := join_xchg hj' hpf'
    obtain rfl := join_func hx hy
    exact .destroy ℓ R r hxc hl hyr

theorem FitsAt.proof_join_env {σ : Cfg 𝔸 S W Fml X} {g f gf z : Part 𝔸 W Fml} (hF : FitsAt sem σ gf z)
    (hgf : Join g f gf) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) : ∃ pf, Join p f pf := by
  obtain ⟨e, E, -, hje, -, hiE⟩ :=
    BigJoin.take2 (i := Slot.thr t) (j := Slot.env)
      (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)) Cfg.env_mem_slots (by simp) hF.prod
  rw [Cfg.part_thr_of ht] at hiE
  obtain ⟨x, hx, -⟩ := join_assoc' hiE hje
  obtain ⟨pf, hpf, -⟩ := join_assoc' hx (join_comm hgf)
  exact ⟨pf, hpf⟩

theorem Cfg.proof_bigJoin_frame {σ : Cfg 𝔸 S W Fml X} {g f gf p pf z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) (hz : BigJoin (σ.part gf) σ.slots z)
    (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    BigJoin ((σ.setThr t c' pf).part g) (σ.setThr t c' pf).slots z := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨e, E, he, hje, -, hiE⟩ :=
    BigJoin.take2 (i := Slot.thr t) (j := Slot.env) hts Cfg.env_mem_slots (by simp) hz
  rw [Cfg.part_thr_of ht] at hiE
  have hje' : Join gf e E := hje
  obtain ⟨ef, hef, heff⟩ := join_xchg hgf hje'
  obtain ⟨x, hx, hxz⟩ := join_assoc' hiE (join_comm heff)
  obtain rfl := join_func hpf hx
  rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hts, Cfg.part_setThr, Cfg.part_env σ gf g]
  exact BigJoin.keep2 hts Cfg.env_mem_slots (by simp) he hef hxz

namespace Cfg

variable (σ : Cfg 𝔸 S W Fml X)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_frame_eq (T' : Tbl 𝔸 W Fml) (t : 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (pf p' pf' : Part 𝔸 W Fml) :
    ((σ.withTbl T').setThr t c' p').setThr t c' pf' =
      ((σ.setThr t c pf).withTbl T').setThr t c' pf' := by
  simp [setThr, withTbl, FMap.insert_insert]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_frame_eq_fork (T' : Tbl 𝔸 W Fml) (t a : 𝔸) (c c' cc : Tree (thrSigF 𝔸 Fml S).R X)
    (pf pc p' pf' : Part 𝔸 W Fml) :
    (((σ.setThr a cc pc).withTbl T').setThr t c' p').setThr t c' pf' =
      (((σ.setThr t c pf).setThr a cc pc).withTbl T').setThr t c' pf' := by
  simp [setThr, withTbl, FMap.insert_insert, FMap.proof_insert_insert_mid]

end Cfg

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_frame {σ σ' : Cfg 𝔸 S W Fml X} {g gf f p pf : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸} (h : Step M sem σ gf t B N σ')
    (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf) (hgf : Join g f gf)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hdef : ∀ c' p', σ'.pool.val t = some (c', p') → ∃ pf', Join p' f pf') :
    ∃ c' p' pf', σ'.pool.val t = some (c', p') ∧ Join p' f pf' ∧
      Step M sem (σ.setThr t c pf) g t B N (σ'.setThr t c' pf') := by
  have htf : (σ.setThr t c pf).pool.val t = some (c, pf) := FMap.val_insert_self _ _ _
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  cases h with
  | @base k v κ p₁ e z B b w' h' ht' he hpe hact hj' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    have henv : Slot.env ∈ σ.slots.erase (.thr t) :=
      Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩
    obtain ⟨e₂, he₂, hge⟩ := he.take henv
    obtain ⟨ef, hef, heff⟩ := join_xchg hgf hge
    have hBJ : BigJoin ((σ.setThr t (Tree.node ⟨.inl k, v⟩ κ) pf).part g)
        ((σ.setThr t (Tree.node ⟨.inl k, v⟩ κ) pf).slots.erase (.thr t)) ef := by
      rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hts, Cfg.part_setThr, Cfg.part_env σ gf g]
      exact (BigJoin.replace henv he₂ hef).congr fun i hi =>
        (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm
    obtain ⟨x, hx, hxz⟩ := join_assoc' hpe (join_comm heff)
    obtain rfl := join_func hpf hx
    obtain ⟨y, hy, hyw⟩ := join_assoc' hj' (join_comm heff).1
    refine ⟨κ b, (h', p.2), (y, pf.2), FMap.val_insert_self _ _ _, ⟨hy, hpf.2⟩, ?_⟩
    rw [Cfg.setThr_setThr, ← Cfg.setThr_setThr σ t (Tree.node ⟨.inl k, v⟩ κ) (κ b) pf]
    exact Step.base htf hBJ hxz hact hyw
  | @fork P Q κ p₁ pc pp pp' z₀ a T' ht' hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨ppf, hppf, hpcf⟩ := join_assoc hsplit hpf
    obtain ⟨ppf', hppf'⟩ := hdef _ _ (FMap.val_insert_self _ _ _)
    have hat : a ≠ t := fun e => hap (e ▸ htm)
    have hap' : a ∉ (σ.setThr t (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) pf).pool.dom := by
      show a ∉ (σ.pool.insert t _).dom
      rw [FMap.dom_insert, Finset.insert_eq_of_mem htm]
      exact hap
    refine ⟨κ (Sum.inl a), pp', ppf', FMap.val_insert_self _ _ _, hppf', ?_⟩
    show Step M sem _ g t {a} {a} (((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
      (κ (Sum.inl a)) pp').setThr t (κ (Sum.inl a)) ppf').setTok a Q)
    rw [Cfg.proof_frame_eq_fork σ T' t a (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) (κ (Sum.inl a)) _ pf]
    exact Step.fork htf hP hpc hpcf hap' hao (hact.proof_frame hppf hppf')
      (Cfg.proof_bigJoin_frame ht hpf hgf hz₀ _) haz
  | stop ht' _ _ _ =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    exact (hstop _ rfl).elim
  | stopRest ht' _ _ _ _ =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    exact (hstop _ rfl).elim
  | ret ht' =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    exact (hret _ rfl).elim
  | @join a κ p₁ pq p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨pf', hpf'⟩ := hdef _ _ (FMap.val_insert_self _ _ _)
    refine ⟨κ PUnit.unit, p', pf', FMap.val_insert_self _ _ _, hpf', ?_⟩
    rw [Cfg.proof_frame_eq σ T' t (Tree.node ⟨.inr .join, a⟩ κ) _ pf]
    exact Step.join htf (hact.proof_frame hpf hpf')
  | @detach a κ p₁ p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨pf', hpf'⟩ := hdef _ _ (FMap.val_insert_self _ _ _)
    refine ⟨κ PUnit.unit, p', pf', FMap.val_insert_self _ _ _, hpf', ?_⟩
    rw [Cfg.proof_frame_eq σ T' t (Tree.node ⟨.inr .detach, a⟩ κ) _ pf]
    exact Step.detach htf (hact.proof_frame hpf hpf')
  | @newlock R κ p₁ r p' ℓ T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨pf', hpf'⟩ := hdef _ _ (FMap.val_insert_self _ _ _)
    refine ⟨κ ℓ, p', pf', FMap.val_insert_self _ _ _, hpf', ?_⟩
    rw [Cfg.proof_frame_eq σ T' t (Tree.node ⟨.inr .newlock, R⟩ κ) _ pf]
    exact Step.newlock htf (hact.proof_frame hpf hpf')
  | @acquire ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨pf', hpf'⟩ := hdef _ _ (FMap.val_insert_self _ _ _)
    refine ⟨κ PUnit.unit, p', pf', FMap.val_insert_self _ _ _, hpf', ?_⟩
    rw [Cfg.proof_frame_eq σ T' t (Tree.node ⟨.inr .acquire, ℓ⟩ κ) _ pf]
    exact Step.acquire htf (hact.proof_frame hpf hpf')
  | @release ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨pf', hpf'⟩ := hdef _ _ (FMap.val_insert_self _ _ _)
    refine ⟨κ PUnit.unit, p', pf', FMap.val_insert_self _ _ _, hpf', ?_⟩
    rw [Cfg.proof_frame_eq σ T' t (Tree.node ⟨.inr .release, ℓ⟩ κ) _ pf]
    exact Step.release htf (hact.proof_frame hpf hpf')
  | @destroy ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨pf', hpf'⟩ := hdef _ _ (FMap.val_insert_self _ _ _)
    refine ⟨κ PUnit.unit, p', pf', FMap.val_insert_self _ _ _, hpf', ?_⟩
    rw [Cfg.proof_frame_eq σ T' t (Tree.node ⟨.inr .destroy, ℓ⟩ κ) _ pf]
    exact Step.destroy htf (hact.proof_frame hpf hpf')

end Pool

end SSA
