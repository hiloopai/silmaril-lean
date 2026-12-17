module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepA.Tables

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEStepA.lean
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

variable {π : FinPerm 𝔸} {u u' : 𝔸}

variable {PL PT PL₁ PT₁ : Finset 𝔸} {T : Tbl 𝔸 W Fml} {x : 𝔸}

theorem proof_hdl_val
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    (a : 𝔸) (Q : Fml) : (hdl W a Q).2.1.val a = some ⟨Q⟩ :=
  FMap.val_single_self a _

theorem proof_cell_val
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    (ℓ : 𝔸) (c : LCell Fml) : (cell W ℓ c).2.2.1.val ℓ = some c :=
  FMap.val_single_self ℓ _

theorem proof_tact_touch {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') :
    (∀ y, T'.lk.val y ≠ T.lk.val y →
      (∃ c : LCell Fml, p.2.2.1.val y = some c ∧ ∀ e, T.lk.val y = some e → e.1 = c.fml) ∨
        (T.lk.val y = none ∧ ∃ R r, l = .newlock y R r)) ∧
    (∀ y, T'.th.val y ≠ T.th.val y →
      (∃ Q : Excl Fml, p.2.1.val y = some Q ∧ (∀ e, T.th.val y = some e → e.1 = Q.val) ∧
        T.th.val y ≠ none) ∨
        (T.th.val y = none ∧ ∃ Q, l = .fork y Q) ∨ (∃ pq, l = .stop y pq)) := by
  cases h with
  | fork a Q hn hj =>
    refine ⟨fun y hy => (hy rfl).elim, fun y hy => ?_⟩
    obtain rfl := proof_eq_of_ins hy
    exact Or.inr (Or.inl ⟨hn, Q, rfl⟩)
  | stop a Q pq hth hpq hj =>
    refine ⟨fun y hy => (hy rfl).elim, fun y hy => ?_⟩
    obtain rfl := proof_eq_of_ins hy
    exact Or.inr (Or.inr ⟨pq, rfl⟩)
  | join a Q pq hj hth hj2 =>
    refine ⟨fun y hy => (hy rfl).elim, fun y hy => ?_⟩
    obtain rfl := proof_eq_of_del hy
    refine Or.inl ⟨⟨Q⟩, excl_join_left (part_join_iff.1 (join_comm hj)).2.1 (proof_hdl_val y Q),
      fun e he => ?_, by rw [hth]; simp⟩
    rw [hth] at he
    cases he
    rfl
  | detach a Q e hj hemp hth hpart =>
    refine ⟨fun y hy => (hy rfl).elim, fun y hy => ?_⟩
    obtain rfl := proof_eq_of_del hy
    refine Or.inl ⟨⟨Q⟩, excl_join_left (part_join_iff.1 (join_comm hj)).2.1 (proof_hdl_val y Q),
      fun e' he => ?_, by rw [hth]; simp⟩
    rw [hth] at he
    cases he
    rfl
  | newlock ℓ R pR hpre hn hpR hj hj2 =>
    refine ⟨fun y hy => ?_, fun y hy => (hy rfl).elim⟩
    obtain rfl := proof_eq_of_ins hy
    exact Or.inr ⟨hn, R, pR, rfl⟩
  | acquire ℓ cl r hh hj hlk hj1 hj2 =>
    refine ⟨fun y hy => ?_, fun y hy => (hy rfl).elim⟩
    obtain rfl := proof_eq_of_ins hy
    obtain ⟨b', e', hf⟩ := cell_join_left (part_join_iff.1 (join_comm hj)).2.2.1 (proof_cell_val y cl)
    refine Or.inl ⟨b', e', fun e he => ?_⟩
    rw [hlk] at he
    cases he
    exact hf.symm
  | release ℓ cl pR hh hj hlk hpR hj1 hj2 =>
    refine ⟨fun y hy => ?_, fun y hy => (hy rfl).elim⟩
    obtain rfl := proof_eq_of_ins hy
    obtain ⟨b', e', hf⟩ := cell_join_left (part_join_iff.1 (join_comm hj)).2.2.1 (proof_cell_val y cl)
    refine Or.inl ⟨b', e', fun e he => ?_⟩
    rw [hlk] at he
    cases he
    exact hf.symm
  | destroy ℓ R r hj hlk hj2 =>
    refine ⟨fun y hy => ?_, fun y hy => (hy rfl).elim⟩
    obtain rfl := proof_eq_of_del hy
    obtain ⟨b', e', hf⟩ :=
      cell_join_left (part_join_iff.1 (join_comm hj)).2.2.1 (proof_cell_val y (LCell.full false R))
    refine Or.inl ⟨b', e', fun e he => ?_⟩
    rw [hlk] at he
    cases he
    exact hf.symm

theorem proof_ptok_hdl
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {u : 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {a : 𝔸} {Q : Fml} (ha : a ∈ PT) : PTokOk π u PL PT (hdl W a Q) := by
  refine ⟨fun b R e hb => ?_, fun b R e _ => ?_, fun b R e _ => ?_⟩
  · by_cases h : b = a
    · subst h; exact (hb ha).elim
    · simp [hdl, h] at e
  · simp [hdl] at e
  · simp [hdl] at e

theorem proof_ptok_cell
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {u : 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {ℓ : 𝔸} {c : LCell Fml} (hℓ : ℓ ∈ PL) : PTokOk π u PL PT (cell W ℓ c) := by
  refine ⟨fun b R e _ => ?_, fun b R e hb => ?_, fun b R e _ => ?_⟩
  · simp [cell] at e
  · by_cases h : b = ℓ
    · subst h; exact (hb hℓ).elim
    · simp [cell, h] at e
  · simp [cell] at e

theorem proof_ptok_runTok
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {u : 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {a : 𝔸} {Q : Fml} (ha : a ∈ PT) : PTokOk π u PL PT (runTok W a Q) := by
  refine ⟨fun b R e _ => ?_, fun b R e _ => ?_, fun b R e hb => ?_⟩
  · simp [runTok] at e
  · simp [runTok] at e
  · by_cases h : b = a
    · subst h; exact (hb ha).elim
    · simp [runTok, h] at e

theorem proof_tact_ptok {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hp : PTokOk π u PL₁ PT₁ p)
    (hPL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → ℓ ∈ PL₁)
    (hPT : ∀ a, T'.th.val a ≠ T.th.val a → a ∈ PT₁)
    (hoL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → ∀ e, T.lk.val ℓ = some e →
      PTokOk π u PL₁ PT₁ e.2.part)
    (hoT : ∀ a, T'.th.val a ≠ T.th.val a → ∀ e, T.th.val a = some e →
      PTokOk π u PL₁ PT₁ e.2.part) :
    PTokOk π u PL₁ PT₁ p' ∧
      (∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → ∀ e, T'.lk.val ℓ = some e →
        PTokOk π u PL₁ PT₁ e.2.part) ∧
      (∀ a, T'.th.val a ≠ T.th.val a → ∀ e, T'.th.val a = some e →
        PTokOk π u PL₁ PT₁ e.2.part) := by
  cases h with
  | fork a Q hn hj =>
    have hc : (T.thIns a (Q, .running)).th.val a ≠ T.th.val a := by simp [Tbl.thIns, hn]
    refine ⟨hp.join (proof_ptok_hdl (hPT a hc)) hj, fun y hy => (hy rfl).elim, fun y hy e he => ?_⟩
    obtain rfl := proof_eq_of_ins hy
    simp only [Tbl.thIns, FMap.val_insert_self, Option.some.injEq] at he
    subst he
    exact PTokOk.emp
  | stop a Q pq hth hpq hj =>
    refine ⟨hp.right hj, fun y hy => (hy rfl).elim, fun y hy e he => ?_⟩
    obtain rfl := proof_eq_of_ins hy
    simp only [Tbl.thIns, FMap.val_insert_self, Option.some.injEq] at he
    subst he
    exact hp.left hj
  | join a Q pq hj hth hj2 =>
    have hc : (T.thDel a).th.val a ≠ T.th.val a := by simp [Tbl.thDel, hth]
    refine ⟨(hp.left hj).join (hoT a hc _ hth) hj2, fun y hy => (hy rfl).elim,
      fun y hy e he => ?_⟩
    obtain rfl := proof_eq_of_del hy
    simp [Tbl.thDel] at he
  | detach a Q e hj hemp hth hpart =>
    refine ⟨hp.left hj, fun y hy => (hy rfl).elim, fun y hy e he => ?_⟩
    obtain rfl := proof_eq_of_del hy
    simp [Tbl.thDel] at he
  | newlock ℓ R pR hpre hn hpR hj hj2 =>
    have hc : (T.lkIns ℓ (R, .free pR)).lk.val ℓ ≠ T.lk.val ℓ := by simp [Tbl.lkIns, hn]
    refine ⟨(hp.right hj).join (proof_ptok_cell (hPL ℓ hc)) hj2, fun y hy e he => ?_,
      fun y hy => (hy rfl).elim⟩
    obtain rfl := proof_eq_of_ins hy
    simp only [Tbl.lkIns, FMap.val_insert_self, Option.some.injEq] at he
    subst he
    exact hp.left hj
  | acquire ℓ cl r hh hj hlk hj1 hj2 =>
    have hc : (T.lkIns ℓ (cl.fml, .held)).lk.val ℓ ≠ T.lk.val ℓ := by simp [Tbl.lkIns, hlk]
    refine ⟨((hp.left hj).join (proof_ptok_cell (hPL ℓ hc)) hj1).join (hoL ℓ hc _ hlk) hj2,
      fun y hy e he => ?_, fun y hy => (hy rfl).elim⟩
    obtain rfl := proof_eq_of_ins hy
    simp only [Tbl.lkIns, FMap.val_insert_self, Option.some.injEq] at he
    subst he
    exact PTokOk.emp
  | release ℓ cl pR hh hj hlk hpR hj1 hj2 =>
    have hc : (T.lkIns ℓ (cl.fml, .free pR)).lk.val ℓ ≠ T.lk.val ℓ := by simp [Tbl.lkIns, hlk]
    refine ⟨((hp.left hj).right hj1).join (proof_ptok_cell (hPL ℓ hc)) hj2, fun y hy e he => ?_,
      fun y hy => (hy rfl).elim⟩
    obtain rfl := proof_eq_of_ins hy
    simp only [Tbl.lkIns, FMap.val_insert_self, Option.some.injEq] at he
    subst he
    exact (hp.left hj).left hj1
  | destroy ℓ R r hj hlk hj2 =>
    have hc : (T.lkDel ℓ).lk.val ℓ ≠ T.lk.val ℓ := by simp [Tbl.lkDel, hlk]
    refine ⟨(hp.left hj).join (hoL ℓ hc _ hlk) hj2, fun y hy e he => ?_,
      fun y hy => (hy rfl).elim⟩
    obtain rfl := proof_eq_of_del hy
    simp [Tbl.lkDel] at he

theorem proof_etok_extend {q r z : Part 𝔸 W Fml}
    (hq : ETokOk π PL PT q) (hj : Join q r z) (hA : T.Agree z)
    (hfL : ∀ ℓ ∈ PL₁, ℓ ∉ PL → ∀ e, T.lk.val ℓ = some e → π • e.1 = e.1)
    (hfT : ∀ a ∈ PT₁, a ∉ PT → (∀ e, T.th.val a = some e → π • e.1 = e.1) ∧
      (T.th.val a = none → z.2.2.2.val a = none)) :
    ETokOk π PL₁ PT₁ q := by
  obtain ⟨-, j1, j2, j3⟩ := part_join_iff.1 hj
  refine ⟨fun a Q e ha => ?_, fun ℓ c e hℓ => ?_, fun a Q e ha => ?_⟩
  · by_cases ha' : a ∈ PT
    · exact hq.hdl a Q e ha'
    · have hz := excl_join_left j1 e
      rw [hA.hdls a] at hz
      cases ht : T.th.val a with
      | none => rw [ht] at hz; cases hz
      | some e' =>
        rw [ht] at hz
        obtain rfl := Option.some.inj hz
        exact (hfT a ha ha').1 e' ht
  · by_cases hℓ' : ℓ ∈ PL
    · exact hq.cell ℓ c e hℓ'
    · obtain ⟨b', e', hf⟩ := cell_join_left j2 e
      rw [hA.cells ℓ] at e'
      cases ht : T.lk.val ℓ with
      | none => rw [ht] at e'; cases e'
      | some e'' =>
        rw [ht] at e'
        obtain rfl := Option.some.inj e'
        rw [← hf]
        exact (hfL ℓ hℓ hℓ') e'' ht
  · by_cases ha' : a ∈ PT
    · exact hq.run a Q e ha'
    · have hz := excl_join_left j3 e
      cases ht : T.th.val a with
      | none => rw [(hfT a ha ha').2 ht] at hz; cases hz
      | some e' =>
        obtain ⟨R, st⟩ := e'
        cases st with
        | running =>
          rw [hA.runs a R ht] at hz
          obtain rfl := Option.some.inj hz
          exact (hfT a ha ha').1 _ ht
        | stopped p0 => rw [hA.stopped a R p0 ht] at hz; cases hz

theorem proof_slot_cases
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {π : FinPerm 𝔸} {u : 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {PL₁ : Finset 𝔸} {PT₁ : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ₁.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ₁.th.val a ≠ σ.th.val a)
    (hpool : ∀ a, σ₁.pool.val a ≠ σ.pool.val a → PTokOk π u PL₁ PT₁ (σ₁.part g (.thr a)))
    (htok : ∀ a, σ₁.tok.val a ≠ σ.tok.val a → PTokOk π u PL₁ PT₁ (σ₁.part g (.tok a)))
    (hout : ∀ a, σ₁.out.val a ≠ σ.out.val a → PTokOk π u PL₁ PT₁ (σ₁.part g (.out a)))
    (hrest : σ₁.rest ≠ σ.rest → PTokOk π u PL₁ PT₁ σ₁.rest)
    (hlk : ∀ ℓ, σ₁.lk.val ℓ ≠ σ.lk.val ℓ → PTokOk π u PL₁ PT₁ (σ₁.part g (.lock ℓ)))
    (hth : ∀ a, σ₁.th.val a ≠ σ.th.val a → PTokOk π u PL₁ PT₁ (σ₁.part g (.ent a))) :
    ∀ s ∈ σ₁.slots, (s ∈ σ.slots ∧ σ₁.part g s = σ.part g s ∧
        (Slot.PoolSide PL₁ PT₁ s → Slot.PoolSide PL PT s)) ∨
      (Slot.PoolSide PL₁ PT₁ s ∧ PTokOk π u PL₁ PT₁ (σ₁.part g s)) := by
  intro s hs
  cases s with
  | thr a =>
    by_cases h : σ₁.pool.val a = σ.pool.val a
    · refine Or.inl ⟨?_, by simp only [Cfg.part, h], fun _ => trivial⟩
      rw [Cfg.thr_mem_slots, FMap.mem_dom_iff] at hs ⊢
      rwa [← h]
    · exact Or.inr ⟨trivial, hpool a h⟩
  | tok a =>
    by_cases h : σ₁.tok.val a = σ.tok.val a
    · refine Or.inl ⟨?_, by simp only [Cfg.part, Cfg.tokPart, h], fun _ => trivial⟩
      rw [Cfg.tok_mem_slots, FMap.mem_dom_iff] at hs ⊢
      rwa [← h]
    · exact Or.inr ⟨trivial, htok a h⟩
  | lock ℓ =>
    by_cases h : σ₁.lk.val ℓ = σ.lk.val ℓ
    · refine Or.inl ⟨?_, by simp only [Cfg.part, h],
        fun h1 => ((hPL ℓ).1 h1).resolve_right (not_not.2 h)⟩
      rw [Cfg.lock_mem_slots, FMap.mem_dom_iff] at hs ⊢
      rwa [← h]
    · exact Or.inr ⟨(hPL ℓ).2 (Or.inr h), hlk ℓ h⟩
  | ent a =>
    by_cases h : σ₁.th.val a = σ.th.val a
    · refine Or.inl ⟨?_, by simp only [Cfg.part, h],
        fun h1 => ((hPT a).1 h1).resolve_right (not_not.2 h)⟩
      rw [Cfg.ent_mem_slots, FMap.mem_dom_iff] at hs ⊢
      rwa [← h]
    · exact Or.inr ⟨(hPT a).2 (Or.inr h), hth a h⟩
  | out a =>
    by_cases h : σ₁.out.val a = σ.out.val a
    · refine Or.inl ⟨?_, by simp only [Cfg.part, h], fun _ => trivial⟩
      rw [Cfg.out_mem_slots, FMap.mem_dom_iff] at hs ⊢
      rwa [← h]
    · exact Or.inr ⟨trivial, hout a h⟩
  | rest =>
    by_cases h : σ₁.rest = σ.rest
    · exact Or.inl ⟨Cfg.rest_mem_slots, h, fun _ => trivial⟩
    · exact Or.inr ⟨trivial, hrest h⟩
  | env => exact Or.inl ⟨Cfg.env_mem_slots, rfl, id⟩

theorem proof_nmem
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {P P₁ : Finset 𝔸} {ch : 𝔸 → Prop} (hP : ∀ y, y ∈ P₁ ↔ y ∈ P ∨ ch y) {y : 𝔸}
    (h1 : y ∉ P) (h2 : ¬ ch y) : y ∉ P₁ := fun h3 => ((hP y).1 h3).elim h1 h2

theorem proof_inv_of_changes
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {π : FinPerm 𝔸} {u : 𝔸}
    {u' : 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸} {PL₁ : Finset 𝔸} {PT₁ : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ₁.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ₁.th.val a ≠ σ.th.val a)
    (hcL : ∀ ℓ, σ₁.lk.val ℓ ≠ σ.lk.val ℓ → ℓ ≠ u ∧ ℓ ≠ u')
    (hcT : ∀ a, σ₁.th.val a ≠ σ.th.val a → a ≠ u ∧ a ≠ u')
    (hfL : ∀ ℓ, ℓ ∉ PL → σ₁.lk.val ℓ ≠ σ.lk.val ℓ → ∀ e, σ.lk.val ℓ = some e → π • e.1 = e.1)
    (hfT : ∀ a, a ∉ PT → σ₁.th.val a ≠ σ.th.val a →
      (∀ e, σ.th.val a = some e → π • e.1 = e.1) ∧ (σ.th.val a = none → z.2.2.2.val a = none))
    (hsl : ∀ s ∈ σ₁.slots, (s ∈ σ.slots ∧ σ₁.part g s = σ.part g s ∧
        (Slot.PoolSide PL₁ PT₁ s → Slot.PoolSide PL PT s)) ∨
      (Slot.PoolSide PL₁ PT₁ s ∧ PTokOk π u PL₁ PT₁ (σ₁.part g s))) :
    PEInv π u u' PL₁ PT₁ σ₁ g := by
  have hL : PL ⊆ PL₁ := fun ℓ h => (hPL ℓ).2 (Or.inl h)
  have hT : PT ⊆ PT₁ := fun a h => (hPT a).2 (Or.inl h)
  have hside : ∀ s : Slot 𝔸, Slot.PoolSide PL PT s → Slot.PoolSide PL₁ PT₁ s := by
    intro s hs
    cases s
    all_goals first | exact hL hs | exact hT hs | exact hs
  refine ⟨proof_nmem hPL hI.uL (fun h => (hcL u h).1 rfl), proof_nmem hPT hI.uT (fun h => (hcT u h).1 rfl),
    proof_nmem hPL hI.u'L (fun h => (hcL u' h).2 rfl), proof_nmem hPT hI.u'T (fun h => (hcT u' h).2 rfl),
    fun s hs hp => ?_, fun s hs hp => ?_⟩
  · rcases hsl s hs with ⟨hs0, he, hside1⟩ | ⟨-, hok⟩
    · rw [he]; exact (hI.pool s hs0 (hside1 hp)).mono hL hT
    · exact hok
  · rcases hsl s hs with ⟨hs0, he, -⟩ | ⟨hp', -⟩
    · rw [he]
      have hE := hI.env s hs0 (fun h => hp (hside s h))
      obtain ⟨r, -, hj⟩ := hf.prod.take hs0
      exact proof_etok_extend hE hj hf.agree
        (fun ℓ h1 h2 => hfL ℓ h2 (((hPL ℓ).1 h1).resolve_left h2))
        (fun a h1 h2 => hfT a h2 (((hPT a).1 h1).resolve_left h2))
    · exact (hp hp').elim

end PEStep

end SSA.V2d0080c6.SC.Pool
