module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed.lean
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

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_fitsAt_base {σ : Cfg 𝔸 S W Fml X} {g z z₀ p e : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {h' w' : W} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e)
    (hpe : Join p e z₀) (hj' : Join h' e.1 w') (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    z₀ = z ∧ FitsAt sem (σ.setThr t c' (h', p.2)) g (w', z.2) := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain rfl := he.func hE
  obtain rfl := join_func hpe hpE
  refine ⟨rfl, ?_, ⟨hF.agree.hdls, hF.agree.cells, hF.agree.runs, hF.agree.stopped⟩, hF.good, ?_⟩
  · rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
    exact BigJoin.replace hts he ⟨hj', hpe.2⟩
  · show Disjoint (σ.pool.insert t _).dom σ.out.dom
    rw [FMap.dom_insert, Finset.insert_eq_of_mem htm]
    exact hF.out

section Can

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}

theorem proof_can_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {B : Finset 𝔸} {b : S.Ret k} {w' : W} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inl k, v⟩ κ) p)
    (hact : M.ActStep ⟨k, v⟩ z.1 B b w') (hd : Disjoint B D) :
    ∃ h' : W, Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨-, hst⟩ := hs.unfold.base k v κ rfl E.1 z.1 hpE.1
  obtain ⟨h', hj', -⟩ := hst B b w' hact hd
  exact ⟨h', Step.base ht hE hpE hact hj', (proof_fitsAt_base hF ht hE hpE hj' (κ b)).2⟩

theorem proof_can_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {a : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hap : a ∉ σ.pool.dom) (hao : a ∉ σ.out.dom) (hath : σ.th.val a = none)
    (haz : a ∉ z.2.2.2.dom) :
    ∃ pc pp' : Part 𝔸 W Fml, Step M sem σ g t {a} {a}
      ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl (σ.toTbl.thIns a (Qf, .running))).setThr t
        (κ (Sum.inl a)) pp').setTok a Qf) := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨hP, pc, pp, hpc, hsplit, -⟩ := hs.unfold.fork P Qf κ rfl
  have hz : a ∉ z.2.1.dom := FMap.not_mem_dom_iff.2 (by rw [hF.agree.hdls, hath]; rfl)
  obtain ⟨E', -, hpp⟩ := join_assoc (join_comm hsplit) hpE
  obtain ⟨pp', hpp', -⟩ := join_xchg hpp (join_hdl_of_not_mem Qf hz)
  exact ⟨pc, pp', Step.fork ht hP hpc hsplit hap hao (TAct.fork a Qf hath hpp') hF.prod haz⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_can_stopRest
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qf : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : σ.tok.val t = some Qf) (hp : p ∈ sem Qf) (hth : σ.th.val t = none) :
    ∃ r' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅ (((σ.dropThr t).setRest r').dropTok t) := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨e, E, -, hje, -, hiE⟩ :=
    BigJoin.take2 (i := Slot.rest) (j := Slot.thr t) Cfg.rest_mem_slots hts (by simp) hF.prod
  rw [Cfg.part_thr_of ht] at hje
  obtain ⟨u, hu, hpu⟩ := join_assoc hje (join_comm hiE)
  obtain ⟨r', hr, -⟩ := join_assoc' hpu (join_comm hu)
  exact ⟨r', Step.stopRest ht htok hp hth hr⟩

theorem proof_can_join {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pq : Part 𝔸 W Fml} {Qa : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .join, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, .stopped pq)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp pq)
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨Qf, p₀, hj, -⟩ := hs.unfold.join a κ rfl
  have hz : z.2.1.val a = some ⟨Qa⟩ := by rw [hF.agree.hdls, hth]; rfl
  obtain rfl : Qf = Qa := Excl.mk.inj (Option.some.inj
    ((hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))).symm.trans hz))
  have has : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hth)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, has⟩)
  rw [Cfg.part_ent_of hth] at hje
  obtain ⟨y, hy, -⟩ := join_xchg hj hpE
  obtain ⟨p', hp', -⟩ := join_assoc' hy hje
  exact ⟨p', Step.join ht (TAct.join a Qf pq hj hth hp')⟩

theorem proof_can_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qa : Fml} {e : ThrE (Part 𝔸 W Fml)} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .detach, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, e)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨Qf, p₀, hj, hQ, -⟩ := hs.unfold.detach a κ rfl
  have hz : z.2.1.val a = some ⟨Qa⟩ := by rw [hF.agree.hdls, hth]; rfl
  obtain rfl : Qf = Qa := Excl.mk.inj (Option.some.inj
    ((hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))).symm.trans hz))
  have he : e.part = emp := by
    cases e with
    | running => rfl
    | stopped pq => exact hQ pq (hF.good.stopped a Qf pq hth)
  exact ⟨p₀, Step.detach ht (TAct.detach a Qf e hj hQ hth he)⟩

theorem proof_can_newlock {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {ℓ : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .newlock, R⟩ κ) p)
    (hl : σ.lk.val ℓ = none) :
    ∃ r p' : Part 𝔸 W Fml, Step M sem σ g t {ℓ} {ℓ}
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨hP, pR, p₀, hpR, hj, -⟩ := hs.unfold.newlock R κ rfl
  have hz : ℓ ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.2 (by rw [hF.agree.cells, hl]; rfl)
  obtain ⟨E', -, hp₀⟩ := join_assoc (join_comm hj) hpE
  obtain ⟨p', hp', -⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz)
  exact ⟨pR, p', Step.newlock ht (TAct.newlock ℓ R pR hP hl hpR hj hp')⟩

theorem proof_can_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨cl, p₀, hh, hj, -⟩ := hs.unfold.acquire ℓ κ rfl
  have hz : z.2.2.1.val ℓ = some (LCell.full false R) := by rw [hF.agree.cells, hl]; rfl
  obtain rfl : cl.fml = R :=
    (cell_sub_full ((Sub.of_join_right hj).trans (Sub.of_join_left hpE)) hz).1
  have hls : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hls⟩)
  rw [Cfg.part_lock_of hl] at hje
  obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
  obtain ⟨p₁, hp₁, hyE⟩ := join_xchg hx (cell_flip hxc hz (Or.inr rfl) true)
  obtain ⟨p', hp', -⟩ := join_assoc' hyE hje
  exact ⟨p', Step.acquire ht (TAct.acquire ℓ cl r hh hj hl hp₁ hp')⟩

theorem proof_can_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .release, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .held)) :
    ∃ r p' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨cl, p₀, pR, p₁, hh, hj, hpR, hj₀, -⟩ := hs.unfold.release ℓ κ rfl
  have hz : z.2.2.1.val ℓ = some (LCell.full true R) := by rw [hF.agree.cells, hl]; rfl
  obtain rfl : cl.fml = R :=
    (cell_sub_full ((Sub.of_join_right hj).trans (Sub.of_join_left hpE)) hz).1
  obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
  obtain ⟨E', -, hp₁⟩ := join_assoc (join_comm hj₀) hx
  obtain ⟨p', hp', -⟩ := join_xchg hp₁ (cell_flip hxc hz (Or.inl hh) false)
  exact ⟨pR, p', Step.release ht (TAct.release ℓ cl pR hh hj hl hpR hj₀ hp')⟩

theorem proof_can_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨Rf, p₀, hj, -⟩ := hs.unfold.destroy ℓ κ rfl
  have hz : z.2.2.1.val ℓ = some (LCell.full false R) := by rw [hF.agree.cells, hl]; rfl
  obtain rfl : Rf = R := congrArg LCell.fml (Option.some.inj
    ((cell_full_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))).symm.trans hz))
  have hls : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hls⟩)
  rw [Cfg.part_lock_of hl] at hje
  obtain ⟨y, hy, -⟩ := join_xchg hj hpE
  obtain ⟨p', hp', -⟩ := join_assoc' hy hje
  exact ⟨p', Step.destroy ht (TAct.destroy ℓ Rf r hj hl hp')⟩

end Can

end Pool

end SSA
