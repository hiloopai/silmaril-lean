module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEStepB.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

namespace PEStep

variable {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT PL₁ PT₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
  {g z : Part 𝔸 W Fml} {t : 𝔸}

theorem proof_thr_ptok
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {π : FinPerm 𝔸} {u : 𝔸} {u' : 𝔸} {PL : Finset 𝔸}
    {PT : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
    (hI : PEInv π u u' PL PT σ g) {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hpool : σ.pool.val t = some (c, p)) : PTokOk π u PL PT p := by
  have h := hI.pool (.thr t) (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hpool)) trivial
  rwa [Cfg.part_thr_of hpool] at h

theorem proof_tok_fix
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {π : FinPerm 𝔸} {u : 𝔸} {u' : 𝔸} {PL : Finset 𝔸}
    {PT : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
    (hI : PEInv π u u' PL PT σ g) {Q : Fml} (htk : σ.tok.val t = some Q)
    (ht : t ∉ PT) : t ≠ u ∧ π • Q = Q := by
  have h := hI.pool (.tok t) (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htk)) trivial
  rw [Cfg.part_tok_of htk] at h
  exact h.run t ⟨Q⟩ (FMap.val_single_self t _) ht

theorem proof_fix_of (hN : PENames π u u' D σ g) {y : 𝔸} (h1 : y ≠ u) (h2 : y ≠ u') : π y = y := by
  rw [hN.perm]
  exact FinPerm.swap_apply_of_ne_of_ne h1 h2

theorem proof_mem_supp_of_cell {p : Part 𝔸 W Fml} {y : 𝔸} {c : LCell Fml}
    (h : p.2.2.1.val y = some c) : y ∈ supp (𝔸 := 𝔸) p :=
  (supp_tok_sub p).2.1 (FMap.mem_supp.2 (Or.inl (FMap.mem_dom_of_eq_some h)))

theorem proof_mem_supp_of_hdl {p : Part 𝔸 W Fml} {y : 𝔸} {Q : Excl Fml}
    (h : p.2.1.val y = some Q) : y ∈ supp (𝔸 := 𝔸) p :=
  (supp_tok_sub p).1 (FMap.mem_supp.2 (Or.inl (FMap.mem_dom_of_eq_some h)))

theorem proof_touch_ok_lk (hN : PENames π u u' D σ g) (huL : u ∉ PL) {p : Part 𝔸 W Fml}
    (hp : PTokOk π u PL PT p) (hpD : supp (𝔸 := 𝔸) p ⊆ D) {B : Finset 𝔸} (hBD : Disjoint B D)
    (hu'B : u' ∉ B) {T : Tbl 𝔸 W Fml} {y : 𝔸}
    (hy : (∃ c : LCell Fml, p.2.2.1.val y = some c ∧ ∀ e, T.lk.val y = some e → e.1 = c.fml) ∨
      (T.lk.val y = none ∧ y ∈ B)) :
    y ≠ u ∧ y ≠ u' ∧ (y ∉ PL → ∀ e, T.lk.val y = some e → π • e.1 = e.1) := by
  rcases hy with ⟨c, hc, he⟩ | ⟨hn, hyB⟩
  · have hyD := hpD (proof_mem_supp_of_cell hc)
    refine ⟨fun h => ?_, fun h => hN.u'D (h ▸ hyD), fun hyL e he' => ?_⟩
    · subst h
      by_cases hyL : y ∈ PL
      · exact huL hyL
      · exact (hp.cell y c hc hyL).1 rfl
    · rw [he e he']
      exact (hp.cell y c hc hyL).2
  · refine ⟨fun h => Finset.disjoint_left.1 hBD hyB (h ▸ hN.uD), fun h => hu'B (h ▸ hyB),
      fun _ e he => ?_⟩
    rw [hn] at he
    cases he

theorem proof_touch_ok_th (hN : PENames π u u' D σ g) (huT : u ∉ PT) {p : Part 𝔸 W Fml}
    (hp : PTokOk π u PL PT p) (hpD : supp (𝔸 := 𝔸) p ⊆ D) {B : Finset 𝔸} (hBD : Disjoint B D)
    (hu'B : u' ∉ B) {T : Tbl 𝔸 W Fml} {y : 𝔸}
    (hy : (∃ Q : Excl Fml, p.2.1.val y = some Q ∧ ∀ e, T.th.val y = some e → e.1 = Q.val) ∨
      (T.th.val y = none ∧ y ∈ B)) :
    y ≠ u ∧ y ≠ u' ∧ (y ∉ PT → ∀ e, T.th.val y = some e → π • e.1 = e.1) := by
  rcases hy with ⟨Q, hc, he⟩ | ⟨hn, hyB⟩
  · have hyD := hpD (proof_mem_supp_of_hdl hc)
    refine ⟨fun h => ?_, fun h => hN.u'D (h ▸ hyD), fun hyT e he' => ?_⟩
    · subst h
      by_cases hyT : y ∈ PT
      · exact huT hyT
      · exact (hp.hdl y Q hc hyT).1 rfl
    · rw [he e he']
      exact (hp.hdl y Q hc hyT).2
  · refine ⟨fun h => Finset.disjoint_left.1 hBD hyB (h ▸ hN.uD), fun h => hu'B (h ▸ hyB),
      fun _ e he => ?_⟩
    rw [hn] at he
    cases he

theorem proof_lk_part_supp {T : Tbl 𝔸 W Fml} {ℓ : 𝔸} {e : Fml × LockE (Part 𝔸 W Fml)}
    (hT : Supports (↑D : Set 𝔸) T) (he : T.lk.val ℓ = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ D := by
  obtain ⟨R, st⟩ := e
  obtain ⟨-, -, hst⟩ := Tbl.supports_lk hT he
  cases st with
  | free r => exact LockE.supp_of_free hst
  | held => show supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ D; rw [supp_emp]; exact Finset.empty_subset _

theorem proof_th_part_supp {T : Tbl 𝔸 W Fml} {a : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)}
    (hT : Supports (↑D : Set 𝔸) T) (he : T.th.val a = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ D := by
  obtain ⟨R, st⟩ := e
  obtain ⟨-, -, hst⟩ := Tbl.supports_th hT he
  cases st with
  | stopped r => exact ThrE.supp_of_stopped hst
  | running =>
    show supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ D; rw [supp_emp]; exact Finset.empty_subset _

theorem proof_old_lk (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hL : PL ⊆ PL₁)
    (hT : PT ⊆ PT₁) {ℓ : 𝔸} {e : Fml × LockE (Part 𝔸 W Fml)}
    (hfix : ℓ ∉ PL → π • e.2.part = e.2.part) (he : σ.lk.val ℓ = some e) :
    PTokOk π u PL₁ PT₁ e.2.part := by
  by_cases hℓ : ℓ ∈ PL
  · have h := hI.pool (.lock ℓ) (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some he)) hℓ
    rw [Cfg.part_lock_of he] at h
    exact h.mono hL hT
  · exact PTokOk.of_fixed (hfix hℓ)
      (fun h => hN.u'D (proof_lk_part_supp (Cfg.supports_tbl hN.sup) he h)) hN.perm

theorem proof_old_th (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hL : PL ⊆ PL₁)
    (hT : PT ⊆ PT₁) {a : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)}
    (hfix : a ∉ PT → π • e.2.part = e.2.part) (he : σ.th.val a = some e) :
    PTokOk π u PL₁ PT₁ e.2.part := by
  by_cases ha : a ∈ PT
  · have h := hI.pool (.ent a) (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some he)) ha
    rw [Cfg.part_ent_of he] at h
    exact h.mono hL hT
  · exact PTokOk.of_fixed (hfix ha)
      (fun h => hN.u'D (proof_th_part_supp (Cfg.supports_tbl hN.sup) he h)) hN.perm

theorem proof_lkE_fix {e : Fml × LockE (Part 𝔸 W Fml)} (h1 : π • e.1 = e.1)
    (h2 : π • e.2.part = e.2.part) : π • e = e := by
  obtain ⟨R, st⟩ := e
  cases st with
  | free r =>
    show (π • R, π • LockE.free r) = (R, LockE.free r)
    rw [LockE.smul_free]
    simp only [LockE.part] at h2
    rw [show π • R = R from h1, h2]
  | held =>
    show (π • R, π • (LockE.held : LockE (Part 𝔸 W Fml))) = (R, LockE.held)
    rw [LockE.smul_held, show π • R = R from h1]

theorem proof_thE_fix {e : Fml × ThrE (Part 𝔸 W Fml)} (h1 : π • e.1 = e.1)
    (h2 : π • e.2.part = e.2.part) : π • e = e := by
  obtain ⟨R, st⟩ := e
  cases st with
  | stopped r =>
    show (π • R, π • ThrE.stopped r) = (R, ThrE.stopped r)
    rw [ThrE.smul_stopped]
    simp only [ThrE.part] at h2
    rw [show π • R = R from h1, h2]
  | running =>
    show (π • R, π • (ThrE.running : ThrE (Part 𝔸 W Fml))) = (R, ThrE.running)
    rw [ThrE.smul_running, show π • R = R from h1]

theorem proof_tact_case (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (hf : FitsAt sem σ g z) {c₀ c : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} {B : Finset 𝔸}
    (hpool : σ.pool.val t = some (c₀, p)) (hT : TAct sem σ.toTbl p l T' p')
    (hnf : ∀ a Q, l ≠ .fork a Q) (hns : ∀ a pq, l ≠ .stop a pq)
    (hmade : ∀ y R r, l = .newlock y R r → y ∈ B) (hBD : Disjoint B D) (hu'B : u' ∉ B)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ T'.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ T'.th.val a ≠ σ.th.val a)
    (hfL : ∀ ℓ, ℓ ∉ PL → T'.lk.val ℓ ≠ σ.lk.val ℓ →
      ∀ e, σ.lk.val ℓ = some e → π • e.2.part = e.2.part)
    (hfT : ∀ a, a ∉ PT → T'.th.val a ≠ σ.th.val a →
      ∀ e, σ.th.val a = some e → π • e.2.part = e.2.part) :
    PEInv π u u' PL₁ PT₁ ((σ.withTbl T').setThr t c p') g ∧
      TAct sem (mixTbl π PL PT σ.toTbl) p l (mixTbl π PL₁ PT₁ T') p' := by
  have hp := proof_thr_ptok hI hpool
  have hpD := (Cfg.supports_thr hN.sup hpool).2.2
  obtain ⟨tL, tT⟩ := tact_touch hT
  have kL : ∀ y, T'.lk.val y ≠ σ.lk.val y →
      y ≠ u ∧ y ≠ u' ∧ (y ∉ PL → ∀ e, σ.lk.val y = some e → π • e.1 = e.1) := by
    intro y hy
    refine proof_touch_ok_lk hN hI.uL hp hpD hBD hu'B ?_
    rcases tL y hy with h | ⟨hn, R, r, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn, hmade y R r hl⟩
  have kT' : ∀ y, T'.th.val y ≠ σ.th.val y → σ.th.val y ≠ none ∧
      ∃ Q : Excl Fml, p.2.1.val y = some Q ∧ ∀ e, σ.th.val y = some e → e.1 = Q.val := by
    intro y hy
    rcases tT y hy with ⟨Q, h1, h2, h3⟩ | ⟨-, Q, hl⟩ | ⟨pq, hl⟩
    · exact ⟨h3, Q, h1, h2⟩
    · exact (hnf _ _ hl).elim
    · exact (hns _ _ hl).elim
  have kT : ∀ y, T'.th.val y ≠ σ.th.val y →
      y ≠ u ∧ y ≠ u' ∧ (y ∉ PT → ∀ e, σ.th.val y = some e → π • e.1 = e.1) :=
    fun y hy => proof_touch_ok_th hN hI.uT hp hpD hBD hu'B (Or.inl (kT' y hy).2)
  have hL : PL ⊆ PL₁ := fun ℓ h => (hPL ℓ).2 (Or.inl h)
  have hTT : PT ⊆ PT₁ := fun a h => (hPT a).2 (Or.inl h)
  refine ⟨?_, tact_mix hT hPL hPT (fun ℓ hc => proof_fix_of hN (kL ℓ hc).1 (kL ℓ hc).2.1)
    (fun a hc => proof_fix_of hN (kT a hc).1 (kT a hc).2.1)
    (fun ℓ hc hn e he => proof_lkE_fix ((kL ℓ hc).2.2 hn e he) (hfL ℓ hn hc e he))
    (fun a hc hn e he => proof_thE_fix ((kT a hc).2.2 hn e he) (hfT a hn hc e he))⟩
  obtain ⟨hA, hBL, hBT⟩ := tact_ptok hT (hp.mono hL hTT)
    (fun ℓ hc => (hPL ℓ).2 (Or.inr hc)) (fun a hc => (hPT a).2 (Or.inr hc))
    (fun ℓ hc e he => proof_old_lk hN hI hL hTT (fun hn => hfL ℓ hn hc e he) he)
    (fun a hc e he => proof_old_th hN hI hL hTT (fun hn => hfT a hn hc e he) he)
  refine inv_of_changes hI hf hPL hPT (fun ℓ hc => ⟨(kL ℓ hc).1, (kL ℓ hc).2.1⟩)
    (fun a hc => ⟨(kT a hc).1, (kT a hc).2.1⟩) (fun ℓ hn hc => (kL ℓ hc).2.2 hn)
    (fun a hn hc => ⟨(kT a hc).2.2 hn, fun h => ((kT' a hc).1 h).elim⟩) ?_
  refine slot_cases hPL hPT (fun a ha => ?_) (fun a ha => (ha rfl).elim)
    (fun a ha => (ha rfl).elim) (fun ha => (ha rfl).elim) (fun ℓ hc => ?_) (fun a hc => ?_)
  · by_cases hat : a = t
    · subst hat
      rw [Cfg.part_setThr, Function.update_self]
      exact hA
    · exact (ha (by simp [Cfg.setThr, Cfg.withTbl, hat])).elim
  · show PTokOk π u PL₁ PT₁ (((T'.lk.val ℓ).map fun e => e.2.part).getD emp)
    cases he : T'.lk.val ℓ with
    | none => exact PTokOk.emp
    | some e => exact hBL ℓ hc e he
  · show PTokOk π u PL₁ PT₁ (((T'.th.val a).map fun e => e.2.part).getD emp)
    cases he : T'.th.val a with
    | none => exact PTokOk.emp
    | some e => exact hBT a hc e he

end PEStep

end SSA.V2d0080c6.SC.Pool
