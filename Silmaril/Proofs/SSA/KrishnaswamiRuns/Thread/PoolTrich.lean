module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTrich.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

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

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {D : Finset 𝔸} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {B : Finset 𝔸} {b : S.Ret k} {w' : W} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o)
    (hact : M.ActStep ⟨k, v⟩ z.1 B b w') (hd : Disjoint B D) :
    ∃ h' : W, Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨h', hj'⟩ := (not_thrFault_act hs hpE.1).2 B b w' hact hd
  exact ⟨h', Step.base ht hE hpE hact hj', (fitsAt_base hF ht hE hpE hj' (κ b)).2⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {a : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p o)
    (hap : a ∉ σ.pool.dom) (hao : a ∉ σ.out.dom) (hath : σ.th.val a = none)
    (haz : a ∉ z.2.2.2.dom) :
    ∃ pc pp' : Part 𝔸 W Fml, Step M sem σ g t {a} {a}
      ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl (σ.toTbl.thIns a (Qf, .running))).setThr t
        (κ (Sum.inl a)) pp').setTok a Qf) := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨hP, pc, pp, hpc, hsplit⟩ := not_thrFault_fork hs
  have hz : a ∉ z.2.1.dom := FMap.not_mem_dom_iff.2 (by rw [hF.agree.hdls, hath]; rfl)
  obtain ⟨E', -, hpp⟩ := join_assoc (join_comm hsplit) hpE
  obtain ⟨pp', hpp', -⟩ := join_xchg hpp (join_hdl_of_not_mem Qf hz)
  exact ⟨pc, pp', Step.fork ht hP hpc hsplit hap hao (TAct.fork a Qf hath hpp') hF.prod haz⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_stop {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p (σ.tok.val t)) :
    ∃ σ', Step M sem σ g t ∅ ∅ σ' := by
  obtain ⟨Q, htok, hp⟩ := not_thrFault_stop hs
  cases hth : σ.th.val t with
  | none =>
    obtain ⟨r', hst⟩ := can_stopRest (M := M) hF ht htok hp hth
    exact ⟨_, hst⟩
  | some e =>
    obtain ⟨Q', e⟩ := e
    have hw := Cfg.tok_whole hF.prod htok
    cases e with
    | running =>
      obtain rfl : Q' = Q := by
        have h1 := hF.agree.runs t Q' hth
        rw [hw] at h1
        exact (congrArg Excl.val (Option.some.inj h1)).symm
      exact ⟨_, can_stop (M := M) (g := g) ht htok hth hp⟩
    | stopped pq =>
      have h1 := hF.agree.stopped t Q' pq hth
      rw [hw] at h1
      exact absurd h1 (by simp)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_entry_of_join {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .join, a⟩ κ) p o) :
    ∃ (Qa : Fml) (e : ThrE (Part 𝔸 W Fml)), σ.th.val a = some (Qa, e) := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨Qf, p₀, hj⟩ := not_thrFault_join hs
  have hz := hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))
  rw [hF.agree.hdls] at hz
  cases hth : σ.th.val a with
  | none => rw [hth] at hz; exact absurd hz (by simp)
  | some e => exact ⟨e.1, e.2, rfl⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_join {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pq : Part 𝔸 W Fml} {Qa : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .join, a⟩ κ) p o)
    (hth : σ.th.val a = some (Qa, .stopped pq)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp pq)
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨Qf, p₀, hj⟩ := not_thrFault_join hs
  have hz : z.2.1.val a = some ⟨Qa⟩ := by rw [hF.agree.hdls, hth]; rfl
  obtain rfl : Qf = Qa := Excl.mk.inj (Option.some.inj
    ((hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))).symm.trans hz))
  have has : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hth)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, has⟩)
  rw [Cfg.part_ent_of hth] at hje
  obtain ⟨y, hy, -⟩ := join_xchg hj hpE
  obtain ⟨p', hp', -⟩ := join_assoc' hy hje
  exact ⟨p', Step.join ht (TAct.join a Qf pq hj hth hp')⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .detach, a⟩ κ) p o) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨Qf, p₀, hj, hQ⟩ := not_thrFault_detach hs
  have hz := hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))
  rw [hF.agree.hdls] at hz
  cases hth : σ.th.val a with
  | none => rw [hth] at hz; exact absurd hz (by simp)
  | some e₀ =>
    obtain ⟨Qa, e⟩ := e₀
    rw [hth] at hz
    obtain rfl : Qa = Qf := Excl.mk.inj (Option.some.inj hz)
    have he : e.part = emp := by
      cases e with
      | running => rfl
      | stopped pq => exact hQ pq (hF.good.stopped a Qa pq hth)
    exact ⟨p₀, Step.detach ht (TAct.detach a Qa e hj hQ hth he)⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_newlock {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {ℓ : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .newlock, R⟩ κ) p o)
    (hl : σ.lk.val ℓ = none) :
    ∃ r p' : Part 𝔸 W Fml, Step M sem σ g t {ℓ} {ℓ}
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨hP, pR, p₀, hpR, hj⟩ := not_thrFault_newlock hs
  have hz : ℓ ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.2 (by rw [hF.agree.cells, hl]; rfl)
  obtain ⟨E', -, hp₀⟩ := join_assoc (join_comm hj) hpE
  obtain ⟨p', hp', -⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz)
  exact ⟨pR, p', Step.newlock ht (TAct.newlock ℓ R pR hP hl hpR hj hp')⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_lock_of_cell {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml} {ℓ : 𝔸}
    {cl : LCell Fml} (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p₀ (cell W ℓ cl) p) :
    ∃ e : LockE (Part 𝔸 W Fml), σ.lk.val ℓ = some (cl.fml, e) ∧
      (cl.held = true → e.isHeld = true) := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  have hsub : Sub (cell W ℓ cl) z := (Sub.of_join_right hj).trans (Sub.of_join_left hpE)
  obtain ⟨cz, hcz, -⟩ := cell_sub hsub
  have hc := hF.agree.cells ℓ
  cases hl : σ.lk.val ℓ with
  | none => rw [hl, hcz] at hc; exact absurd hc (by simp)
  | some e₀ =>
    obtain ⟨R, e⟩ := e₀
    have hz : z.2.2.1.val ℓ = some (LCell.full e.isHeld R) := by rw [hc, hl]; rfl
    obtain ⟨rfl, hh⟩ := cell_sub_full hsub hz
    exact ⟨e, rfl, hh⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p o)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨cl, p₀, hh, hj⟩ := not_thrFault_acquire hs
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

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .release, ℓ⟩ κ) p o) :
    ∃ (R : Fml) (r p' : Part 𝔸 W Fml), Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨cl, p₀, pR, p₁, hh, hj, hpR, hj₀⟩ := not_thrFault_release hs
  obtain ⟨e, hl, hheld⟩ := proof_lock_of_cell hF ht hj
  obtain rfl : e = .held := by
    cases e with
    | held => rfl
    | free r => exact Bool.noConfusion (hheld hh)
  have hz : z.2.2.1.val ℓ = some (LCell.full true cl.fml) := by rw [hF.agree.cells, hl]; rfl
  obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
  obtain ⟨E', -, hp₁⟩ := join_assoc (join_comm hj₀) hx
  obtain ⟨p', hp', -⟩ := join_xchg hp₁ (cell_flip hxc hz (Or.inl hh) false)
  exact ⟨cl.fml, pR, p', Step.release ht (TAct.release ℓ cl pR hh hj hl hpR hj₀ hp')⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p o) :
    ∃ (r p' : Part 𝔸 W Fml), Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨Rf, p₀, hj⟩ := not_thrFault_destroy hs
  have hz := cell_full_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))
  have hc := hF.agree.cells ℓ
  cases hl : σ.lk.val ℓ with
  | none => rw [hl, hz] at hc; exact absurd hc (by simp)
  | some e₀ =>
    obtain ⟨R, e⟩ := e₀
    rw [hl, hz] at hc
    have hc' : LCell.full false Rf = LCell.full e.isHeld R := Option.some.inj hc
    obtain rfl : Rf = R := congrArg LCell.fml hc'
    cases e with
    | held => exact Bool.noConfusion (congrArg LCell.held hc')
    | free r =>
      have hls : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
      obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hls⟩)
      rw [Cfg.part_lock_of hl] at hje
      obtain ⟨y, hy, -⟩ := join_xchg hj hpE
      obtain ⟨p', hp', -⟩ := join_assoc' hy hje
      exact ⟨r, p', Step.destroy ht (TAct.destroy ℓ Rf r hj hl hp')⟩

theorem proof_safeDF_of_not_thrFault {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (hs : ¬ ThrFault M sem D c p o) (hsup : Supports (↑D : Set 𝔸) c)
    (hret : ∀ x, c = Tree.ret x → (x, p) ∈ Q D)
    (hstop : ∀ κ, c = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ → p ∈ Sp D) :
    M.SafeDFRev sem (fun _ _ _ _ _ => True) Q Sp D c p where
  sup := hsup
  ret := hret
  stop := hstop
  base k v κ e g' w hj := by
    subst e
    obtain ⟨h1, h2⟩ := not_thrFault_act hs hj
    refine ⟨h1, fun B b w' hst hd => ?_⟩
    obtain ⟨h', hj'⟩ := h2 B b w' hst hd
    exact ⟨h', hj', trivial⟩
  fork P Qf κ e := by
    subst e
    obtain ⟨hP, pc, pp, hpc, hj⟩ := not_thrFault_fork hs
    exact ⟨hP, pc, pp, hpc, hj, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩
  join a κ e := by
    subst e
    obtain ⟨Qf, p₀, hj⟩ := not_thrFault_join hs
    exact ⟨Qf, p₀, hj, fun _ _ _ _ => trivial⟩
  detach a κ e := by
    subst e
    obtain ⟨Qf, p₀, hj, hQ⟩ := not_thrFault_detach hs
    exact ⟨Qf, p₀, hj, hQ, trivial⟩
  newlock Rf κ e := by
    subst e
    obtain ⟨hP, pR, p₀, hpR, hj⟩ := not_thrFault_newlock hs
    exact ⟨hP, pR, p₀, hpR, hj, fun _ _ _ _ => trivial⟩
  acquire ℓ κ e := by
    subst e
    obtain ⟨cl, p₀, hh, hj⟩ := not_thrFault_acquire hs
    exact ⟨cl, p₀, hh, hj, fun _ _ _ _ _ _ => trivial⟩
  release ℓ κ e := by
    subst e
    obtain ⟨cl, p₀, pR, p₁, hh, hj, hpR, hj₀⟩ := not_thrFault_release hs
    obtain ⟨e, hl, -⟩ := proof_lock_of_cell hF ht hj
    exact ⟨cl, p₀, pR, p₁, hh, hF.good.precise ℓ _ hl, hj, hpR, hj₀, fun _ _ => trivial⟩
  destroy ℓ κ e := by
    subst e
    obtain ⟨Rf, p₀, hj⟩ := not_thrFault_destroy hs
    exact ⟨Rf, p₀, hj, fun _ _ _ _ => trivial⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_trichotomy (hF : FitsAt sem σ g z) {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (D : Finset 𝔸) :
    c = ⊥ ∨ ThrFault M sem D c p (σ.tok.val t) ∨ Waits M D σ z c ∨
      ∃ B N σ', Step M sem σ g t B N σ' ∧ Disjoint B (D ∪ supp z.1) := by
  by_cases hs : ThrFault M sem D c p (σ.tok.val t)
  · exact Or.inr (Or.inl hs)
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, v⟩, κ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr ⟨∅, ∅, _, Step.ret ht, Finset.disjoint_empty_left _⟩))
  · -- an action of the model
    by_cases hout : ∃ B b w', M.ActStep ⟨k, v⟩ z.1 B b w' ∧ Disjoint B D
    · obtain ⟨B, b, w', hact, hd⟩ := hout
      obtain ⟨h', hst, -⟩ := proof_step_base hF ht hs hact hd
      exact Or.inr (Or.inr (Or.inr ⟨B, _, _, hst,
        Finset.disjoint_union_right.2 ⟨hd, hact.choose_spec.2.2.2⟩⟩))
    · have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
      obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
      rw [Cfg.part_thr_of ht] at hpE
      exact Or.inr (Or.inr (Or.inl (.act rfl (not_thrFault_act hs hpE.1).1
        fun B b w' hact hd => hout ⟨B, b, w', hact, hd⟩)))
  · cases k with
    | fork =>
      obtain ⟨P, Qf⟩ := v
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
        (D ∪ supp z.1 ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom)
      simp only [Finset.mem_union, not_or] at ha
      obtain ⟨⟨⟨⟨⟨haD, haz⟩, hap⟩, hao⟩, hath⟩, hat⟩ := ha
      obtain ⟨pc, pp', hst⟩ := proof_step_fork hF ht hs hap hao (FMap.not_mem_dom_iff.1 hath) hat
      exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hst, Finset.disjoint_singleton_left.2
        (by simp only [Finset.mem_union, not_or]; exact ⟨haD, haz⟩)⟩))
    | stop =>
      obtain ⟨⟩ := v
      obtain ⟨σ', hst⟩ := proof_step_stop hF ht hs
      exact Or.inr (Or.inr (Or.inr ⟨∅, ∅, σ', hst, Finset.disjoint_empty_left _⟩))
    | join =>
      obtain ⟨Qa, e, hth⟩ := proof_entry_of_join hF ht hs
      cases e with
      | running => exact Or.inr (Or.inr (Or.inl (.join rfl hth)))
      | stopped pq =>
        obtain ⟨p', hst⟩ := proof_step_join hF ht hs hth
        exact Or.inr (Or.inr (Or.inr ⟨∅, _, _, hst, Finset.disjoint_empty_left _⟩))
    | detach =>
      obtain ⟨p', hst⟩ := proof_step_detach hF ht hs
      exact Or.inr (Or.inr (Or.inr ⟨∅, ∅, _, hst, Finset.disjoint_empty_left _⟩))
    | newlock =>
      obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ σ.lk.dom)
      simp only [Finset.mem_union, not_or] at hℓ
      obtain ⟨r, p', hst⟩ := proof_step_newlock hF ht hs (FMap.not_mem_dom_iff.1 hℓ.2)
      exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hst, Finset.disjoint_singleton_left.2
        (by simp only [Finset.mem_union, not_or]; exact hℓ.1)⟩))
    | acquire =>
      obtain ⟨cl, p₀, -, hj⟩ := not_thrFault_acquire hs
      obtain ⟨e, hl, -⟩ := proof_lock_of_cell hF ht hj
      cases e with
      | held => exact Or.inr (Or.inr (Or.inl (.acquire rfl hl)))
      | free r =>
        obtain ⟨p', hst⟩ := proof_step_acquire hF ht hs hl
        exact Or.inr (Or.inr (Or.inr ⟨∅, _, _, hst, Finset.disjoint_empty_left _⟩))
    | release =>
      obtain ⟨R, r, p', hst⟩ := proof_step_release hF ht hs
      exact Or.inr (Or.inr (Or.inr ⟨∅, ∅, _, hst, Finset.disjoint_empty_left _⟩))
    | destroy =>
      obtain ⟨r, p', hst⟩ := proof_step_destroy hF ht hs
      exact Or.inr (Or.inr (Or.inr ⟨∅, _, _, hst, Finset.disjoint_empty_left _⟩))

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Waits.proof_not_step {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {B N : Finset 𝔸}
    {σ' : Cfg 𝔸 S W Fml X} (hw : Waits M D σ z c) (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    False := by
  cases hw with
  | act hc hne hno =>
    subst hc
    cases hst with
    | base ht' he hpe hact hj' =>
      obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
      cases Tree.node_act_inj hc
      obtain ⟨rfl, -⟩ := fitsAt_base hF ht he hpe hj' ⊥
      exact hno _ _ _ hact hd
    | ret ht' =>
      exact Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1.symm
    | _ ht' => cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1
  | join hc hth =>
    subst hc
    cases hst with
    | join ht' ha =>
      obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
      cases Tree.node_act_inj hc
      cases ha with
      | join _ _ _ _ hth' _ =>
        cases (Prod.mk.inj (Option.some.inj (hth.symm.trans hth'))).2
    | ret ht' =>
      exact Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1.symm
    | _ ht' => cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1
  | acquire hc hl =>
    subst hc
    cases hst with
    | acquire ht' ha =>
      obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
      cases Tree.node_act_inj hc
      cases ha with
      | acquire _ _ _ _ _ hl' _ _ =>
        cases (Prod.mk.inj (Option.some.inj (hl.symm.trans hl'))).2
    | ret ht' =>
      exact Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1.symm
    | _ ht' => cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_waits_of_dead {q : E.Q} (hd : (sys M sem E).Dead (D, σ, q))
    (hF : FitsAt sem σ (E.part q) z) (hn : ¬ LFault M sem D σ)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    Waits M D σ z c := by
  rcases proof_trichotomy (M := M) hF ht D with rfl | hf | hw | ⟨B, N, σ', hst, hB⟩
  · exact (hd.1 ⟨t, p, ht⟩).elim
  · exact (hn ⟨t, c, p, ht, hf⟩).elim
  · exact hw
  · exact (hd.2 _ (Or.inl (EStep.mk hF hst hB))).elim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_step_thread {B N : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} (hst : Step M sem σ g t B N σ') :
    ∃ c p, σ.pool.val t = some (c, p) := by
  cases hst with
  | _ ht => exact ⟨_, _, ht⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_not_step_of_waits {q : E.Q} (hF : FitsAt sem σ (E.part q) z)
    (hw : ∀ t c p, σ.pool.val t = some (c, p) → Waits M D σ z c)
    (s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : ¬ (sys M sem E).step (D, σ, q) s' := by
  intro hs
  have hs' : EStep M sem E.part (D, σ, q) s' := hs
  cases hs' with
  | mk hF' hst hB =>
    obtain ⟨c, p, ht⟩ := proof_step_thread hst
    exact (hw _ c p ht).proof_not_step hF ht hst (Finset.disjoint_union_right.1 hB).1

end Pool

end SSA
