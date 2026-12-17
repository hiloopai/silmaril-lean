module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Defs
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Tables

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEMove.lean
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

namespace PEMove

section Tok

variable {π : FinPerm 𝔸} {PL PT : Finset 𝔸}

theorem proof_etok_hdl
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {a : 𝔸} {Q : Fml} (ha : a ∉ PT) : ETokOk π PL PT (hdl W a Q) := by
  refine ⟨fun b R e hb => ?_, fun b c e _ => ?_, fun b R e _ => ?_⟩
  · by_cases h : b = a
    · subst h
      exact absurd hb ha
    · simp [hdl, FMap.val_single_of_ne h] at e
  · simp [hdl] at e
  · simp [hdl] at e

theorem proof_etok_run
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {a : 𝔸} {Q : Fml} (ha : a ∉ PT) : ETokOk π PL PT (runTok W a Q) := by
  refine ⟨fun b R e _ => ?_, fun b c e _ => ?_, fun b R e hb => ?_⟩
  · simp [runTok] at e
  · simp [runTok] at e
  · by_cases h : b = a
    · subst h
      exact absurd hb ha
    · simp [runTok, FMap.val_single_of_ne h] at e

theorem proof_etok_cell
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {ℓ : 𝔸} {c : LCell Fml} (hℓ : ℓ ∉ PL) : ETokOk π PL PT (cell W ℓ c) := by
  refine ⟨fun b R e _ => ?_, fun b c' e hb => ?_, fun b R e _ => ?_⟩
  · simp [cell] at e
  · by_cases h : b = ℓ
    · subst h
      exact absurd hb hℓ
    · simp [cell, FMap.val_single_of_ne h] at e
  · simp [cell] at e

theorem proof_etok_fixed
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {p : Part 𝔸 W Fml} (hp : π • p = p) (hL : ∀ a ∈ PL, π a = a)
    (hT : ∀ a ∈ PT, π a = a) : ETokOk π PL PT p := by
  have h1 : π • p.2.1 = p.2.1 := congrArg (fun x : Part 𝔸 W Fml => x.2.1) hp
  have h2 : π • p.2.2.1 = p.2.2.1 := congrArg (fun x : Part 𝔸 W Fml => x.2.2.1) hp
  have h3 : π • p.2.2.2 = p.2.2.2 := congrArg (fun x : Part 𝔸 W Fml => x.2.2.2) hp
  refine ⟨fun a Q e ha => ?_, fun ℓ c e hℓ => ?_, fun a Q e ha => ?_⟩
  · have k := FMap.smul_val_of_some π e
    rw [h1, hT a ha, e] at k
    rw [← Excl.smul_val, ← Option.some.inj k]
  · have k := FMap.smul_val_of_some π e
    rw [h2, hL ℓ hℓ, e] at k
    rw [← LCell.smul_fml, ← Option.some.inj k]
  · have k := FMap.smul_val_of_some π e
    rw [h3, hT a ha, e] at k
    rw [← Excl.smul_val, ← Option.some.inj k]

theorem proof_etok_of_snd
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {p q : Part 𝔸 W Fml} (h : p.2 = q.2) (hq : ETokOk π PL PT q) :
    ETokOk π PL PT p := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at h
  subst h
  exact ⟨hq.hdl, hq.cell, hq.run⟩

theorem proof_eact_etok {L P : Finset 𝔸} {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (h : EAct sem T g l T' g') (hg : ETokOk π L P g)
    (hL : ∀ y, T.lk.val y ≠ T'.lk.val y → y ∉ L ∧
      ∀ e, T.lk.val y = some e → ETokOk π L P e.2.part)
    (hT : ∀ y, T.th.val y ≠ T'.th.val y → y ∉ P ∧
      ∀ e, T.th.val y = some e → ETokOk π L P e.2.part) :
    ETokOk π L P g' ∧
      (∀ y e, T.lk.val y ≠ T'.lk.val y → T'.lk.val y = some e → ETokOk π L P e.2.part) ∧
      (∀ y e, T.th.val y ≠ T'.th.val y → T'.th.val y = some e → ETokOk π L P e.2.part) := by
  cases h with
  | fork a Q hact hj =>
    cases hact with
    | fork _ _ hn hj₀ =>
      have hc : T.th.val a ≠ (T.th.insert a (Q, .running)).val a :=
        proof_chg_ins (by rw [hn]; simp)
      have ha := (hT a hc).1
      refine ⟨ETokOk.join (ETokOk.join hg (proof_etok_hdl ha) hj₀) (proof_etok_run ha) hj,
        fun y e hy _ => absurd rfl hy, fun y e hy he => ?_⟩
      obtain rfl := proof_new_ins hy he
      exact ETokOk.emp
  | stop a Q pq hj ht hact =>
    cases hact with
    | stop _ _ _ _ _ hj₂ =>
      have hg₁ := hg.left hj
      refine ⟨hg₁.right hj₂, fun y e hy _ => absurd rfl hy, fun y e hy he => ?_⟩
      obtain rfl := proof_new_ins hy he
      exact hg₁.left hj₂
  | gone a Q pq hj ht hq =>
    exact ⟨hg.left hj, fun y e hy _ => absurd rfl hy, fun y e hy _ => absurd rfl hy⟩
  | node hl hact =>
    cases hact with
    | fork _ _ _ _ => exact hl.elim
    | stop _ _ _ _ _ _ => exact hl.elim
    | join a Q pq hj ht hj' =>
      have hc : T.th.val a ≠ (T.th.erase a).val a := proof_chg_del (by rw [ht]; simp)
      have hpq := (hT a hc).2 _ ht
      exact ⟨ETokOk.join (hg.left hj) hpq hj', fun y e hy _ => absurd rfl hy,
        fun y e hy he => (proof_new_del hy he).elim⟩
    | detach a Q e hj hemp ht he =>
      exact ⟨hg.left hj, fun y e hy _ => absurd rfl hy, fun y e hy he => (proof_new_del hy he).elim⟩
    | newlock ℓ R pR hP hn hR hj hj' =>
      have hc : T.lk.val ℓ ≠ (T.lk.insert ℓ (R, .free pR)).val ℓ := proof_chg_ins (by rw [hn]; simp)
      have hℓ := (hL ℓ hc).1
      refine ⟨ETokOk.join (hg.right hj) (proof_etok_cell hℓ) hj', fun y e hy he => ?_,
        fun y e hy _ => absurd rfl hy⟩
      obtain rfl := proof_new_ins hy he
      exact hg.left hj
    | acquire ℓ cl r hh hj ht hj₁ hj' =>
      have hc : T.lk.val ℓ ≠ (T.lk.insert ℓ (cl.fml, .held)).val ℓ := proof_chg_ins (by rw [ht]; simp)
      have hℓ := (hL ℓ hc).1
      have hr := (hL ℓ hc).2 _ ht
      refine ⟨ETokOk.join (ETokOk.join (hg.left hj) (proof_etok_cell hℓ) hj₁) hr hj',
        fun y e hy he => ?_, fun y e hy _ => absurd rfl hy⟩
      obtain rfl := proof_new_ins hy he
      exact ETokOk.emp
    | release ℓ cl pR hh hj ht hR hj₁ hj' =>
      have hc : T.lk.val ℓ ≠ (T.lk.insert ℓ (cl.fml, .free pR)).val ℓ :=
        proof_chg_ins (by rw [ht]; simp)
      have hℓ := (hL ℓ hc).1
      have h0 := hg.left hj
      refine ⟨ETokOk.join (h0.right hj₁) (proof_etok_cell hℓ) hj', fun y e hy he => ?_,
        fun y e hy _ => absurd rfl hy⟩
      obtain rfl := proof_new_ins hy he
      exact h0.left hj₁
    | destroy ℓ R r hj ht hj' =>
      have hc : T.lk.val ℓ ≠ (T.lk.erase ℓ).val ℓ := proof_chg_del (by rw [ht]; simp)
      have hr := (hL ℓ hc).2 _ ht
      exact ⟨ETokOk.join (hg.left hj) hr hj', fun y e hy he => (proof_new_del hy he).elim,
        fun y e hy _ => absurd rfl hy⟩

end Tok

section Fml

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}

theorem proof_fml_hdl
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} {z : Part 𝔸 W Fml}
    (hf : FitsAt sem σ g z) {s : Slot 𝔸} (hs : s ∈ σ.slots) {a : 𝔸} {Q : Excl Fml}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (hp : (σ.part g s).2.1.val a = some Q)
    (he : σ.th.val a = some e) : Q.val = e.1 := by
  obtain ⟨r, -, hj⟩ := hf.prod.take hs
  have h1 := excl_join_left (part_join_iff.1 hj).2.1 hp
  rw [hf.agree.hdls a, he] at h1
  rw [← Option.some.inj h1]

theorem proof_fml_cell
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} {z : Part 𝔸 W Fml}
    (hf : FitsAt sem σ g z) {s : Slot 𝔸} (hs : s ∈ σ.slots) {a : 𝔸}
    {c : LCell Fml} {e : Fml × LockE (Part 𝔸 W Fml)} (hp : (σ.part g s).2.2.1.val a = some c)
    (he : σ.lk.val a = some e) : c.fml = e.1 := by
  obtain ⟨r, -, hj⟩ := hf.prod.take hs
  obtain ⟨b, hb, hfb⟩ := cell_join_left (part_join_iff.1 hj).2.2.1 hp
  rw [hf.agree.cells a, he] at hb
  rw [← hfb, ← Option.some.inj hb]
  rfl

theorem proof_fml_run
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} {z : Part 𝔸 W Fml}
    (hf : FitsAt sem σ g z) {s : Slot 𝔸} (hs : s ∈ σ.slots) {a : 𝔸} {Q : Excl Fml}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (hp : (σ.part g s).2.2.2.val a = some Q)
    (he : σ.th.val a = some e) : Q.val = e.1 := by
  obtain ⟨r, -, hj⟩ := hf.prod.take hs
  have h1 := excl_join_left (part_join_iff.1 hj).2.2.2 hp
  obtain ⟨φ, st⟩ := e
  cases st with
  | running =>
    rw [hf.agree.runs a φ he] at h1
    rw [← Option.some.inj h1]
  | stopped q =>
    rw [hf.agree.stopped a φ q he] at h1
    cases h1

theorem proof_supp_slot {D : Finset 𝔸} (hD : Supports (↑D : Set 𝔸) σ) {s : Slot 𝔸}
    (hs : s ∈ σ.slots) (hne : s ≠ .env) : supp (𝔸 := 𝔸) (σ.part g s) ⊆ D := by
  obtain ⟨hT, hp, ho, -, htk⟩ := Cfg.supports_iff.1 hD
  obtain ⟨hl, hth⟩ := Tbl.supports_iff.1 hT
  have hs' : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑D : Set 𝔸), π a = a) → π • s = s := by
    intro π hπ
    cases s with
    | thr t =>
      rw [Slot.smul_thr, hπ t (Finset.mem_coe.2
        (FMap.dom_subset_of_supports hp (Cfg.thr_mem_slots.1 hs)))]
    | tok t =>
      rw [Slot.smul_tok, hπ t (Finset.mem_coe.2
        (FMap.dom_subset_of_supports htk (Cfg.tok_mem_slots.1 hs)))]
    | lock t =>
      rw [Slot.smul_lock, hπ t (Finset.mem_coe.2
        (FMap.dom_subset_of_supports hl (Cfg.lock_mem_slots.1 hs)))]
    | ent t =>
      rw [Slot.smul_ent, hπ t (Finset.mem_coe.2
        (FMap.dom_subset_of_supports hth (Cfg.ent_mem_slots.1 hs)))]
    | out t =>
      rw [Slot.smul_out, hπ t (Finset.mem_coe.2
        (FMap.dom_subset_of_supports ho (Cfg.out_mem_slots.1 hs)))]
    | rest => rfl
    | env => exact absurd rfl hne
  refine supp_subset fun π hπ => ?_
  have h1 := Cfg.part_smul π σ g s
  rw [hs' π hπ, hD π hπ] at h1
  rw [← h1]
  cases s <;> first | rfl | exact absurd rfl hne

theorem proof_mem_supp_hdl {p : Part 𝔸 W Fml} {a : 𝔸} {Q : Excl Fml} (e : p.2.1.val a = some Q) :
    a ∈ supp (𝔸 := 𝔸) p :=
  (supp_tok_sub p).1 (FMap.mem_supp.2 (Or.inl (FMap.mem_dom_of_eq_some e)))

theorem proof_mem_supp_cell {p : Part 𝔸 W Fml} {a : 𝔸} {c : LCell Fml} (e : p.2.2.1.val a = some c) :
    a ∈ supp (𝔸 := 𝔸) p :=
  (supp_tok_sub p).2.1 (FMap.mem_supp.2 (Or.inl (FMap.mem_dom_of_eq_some e)))

theorem proof_mem_supp_run {p : Part 𝔸 W Fml} {a : 𝔸} {Q : Excl Fml} (e : p.2.2.2.val a = some Q) :
    a ∈ supp (𝔸 := 𝔸) p :=
  (supp_tok_sub p).2.2 (FMap.mem_supp.2 (Or.inl (FMap.mem_dom_of_eq_some e)))

end Fml

theorem proof_lockE_fix {π : FinPerm 𝔸} {st : LockE (Part 𝔸 W Fml)} (h : π • st.part = st.part) :
    π • st = st := by
  cases st with
  | free r => exact congrArg LockE.free h
  | held => rfl

theorem proof_thrE_fix {π : FinPerm 𝔸} {st : ThrE (Part 𝔸 W Fml)} (h : π • st.part = st.part) :
    π • st = st := by
  cases st with
  | running => rfl
  | stopped r => exact congrArg ThrE.stopped h

theorem proof_lbl_new_made
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    (l : SSA.Pool.Lbl 𝔸 W Fml) : l.new ⊆ l.made := by
  cases l <;> first | exact Finset.Subset.refl _ | exact Finset.empty_subset _

theorem proof_lbl_made_names (l : SSA.Pool.Lbl 𝔸 W Fml) : l.made ⊆ l.names := by
  cases l <;> simp [Lbl.made, Lbl.names]

theorem proof_part_withTbl
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {T : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {s : Slot 𝔸} (h1 : ∀ ℓ, s ≠ .lock ℓ) (h2 : ∀ a, s ≠ .ent a) (h3 : s ≠ .env) :
    (σ.withTbl T).part g' s = σ.part g s := by
  cases s with
  | lock ℓ => exact absurd rfl (h1 ℓ)
  | ent a => exact absurd rfl (h2 a)
  | env => exact absurd rfl h3
  | _ => rfl

end PEMove

end SSA.V2d0080c6.SC.Pool
