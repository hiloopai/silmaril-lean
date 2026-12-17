module

public import Silmaril.SSA.KrishnaswamiForwardChain.Phase.PoolLazyFwd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdContLem.lean
   Revision 4e6bef02fc7818ad1ba39a0316a1411f8fb6bed8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4e6bef02.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk
open scoped Pointwise ProdAlg
open _root_.SSA.Vc44d1a9d.SC.Pool (FwdAt FwdMoveTo FwdStepOk FwdMoveThrOk FwdMoveContOk)

theorem proof_resume_start_prod {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {L w p r : Part 𝔸 W Fml} {s : 𝔸}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {o : Option Fml}
    (h : BigJoin ((((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
        Cfg 𝔸 S W Fml Y).setThr s u r).putTok s o).part L)
      (((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
        Cfg 𝔸 S W Fml Y).setThr s u r).putTok s o).slots w)
    (hp : Join r (optTok W s o) p) : Join L p w := by
  set σ₀ : Cfg 𝔸 S W Fml Y := ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
    Cfg 𝔸 S W Fml Y).setThr s u r).putTok s o with hσ₀
  obtain ⟨R, hR, hj⟩ := h.take Cfg.env_mem_slots
  have hR' : BigJoin (σ₀.part L) (σ₀.slots.erase Slot.env) p := by
    cases o with
    | none =>
      have e : σ₀.slots.erase Slot.env = insert Slot.rest {Slot.thr s} := by
        ext i
        cases i <;> simp [hσ₀, Cfg.slots, Cfg.setThr, Cfg.putTok, Tbl.nil, eq_comm]
      rw [e]
      refine BigJoin.insert (by simp) (BigJoin.singleton _ _) ?_
      have e1 : σ₀.part L Slot.rest = emp := rfl
      have e2 : σ₀.part L (Slot.thr s) = r := by
        simp [hσ₀, Cfg.part, Cfg.setThr, Cfg.putTok]
      rw [e1, e2]
      have : p = r := join_func hp (join_emp r)
      rw [this]
      exact join_comm (join_emp r)
    | some Q =>
      have e : σ₀.slots.erase Slot.env = insert Slot.rest (insert (Slot.thr s) {Slot.tok s}) := by
        ext i
        cases i <;> simp [hσ₀, Cfg.slots, Cfg.setThr, Cfg.putTok, Tbl.nil, eq_comm]
      rw [e]
      have e1 : σ₀.part L Slot.rest = emp := rfl
      have e2 : σ₀.part L (Slot.thr s) = r := by
        simp [hσ₀, Cfg.part, Cfg.setThr, Cfg.putTok]
      have e3 : σ₀.part L (Slot.tok s) = runTok W s Q := by
        simp [hσ₀, Cfg.part, Cfg.tokPart, Cfg.setThr, Cfg.putTok]
      refine BigJoin.insert (r := p) (by simp)
        (BigJoin.insert (x := p) (by simp) (BigJoin.singleton _ _) ?_) ?_
      · rw [e2, e3]
        exact hp
      · rw [e1]
        exact join_comm (join_emp p)
  rw [hR.func hR'] at hj
  exact hj

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

theorem proof_cont_start_part {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {g : Part 𝔸 W Fml} {q : E₁.Q} {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml}
    {tk : Option Fml} {x₁ : LzSt 𝔸 S W Fml Y E₁.Q} {σ σ' : Cfg 𝔸 S W Fml Z}
    (hm : LzThr M sem E₁ G Rs (LzSt.start S Y g q sn) B N (.cont s z r tk) x₁)
    (hmv : Move sem σ g (.cont s z r tk) σ' x₁.shown) : g = E₁.part q := by
  obtain ⟨-, u, -, hpool, -, -, hpriv, -, -, -, hprod, -⟩ := LzThr.cont_start hm
  have hsh : x₁.shown = x₁.prod := by
    unfold LzSt.shown
    rw [hpriv, hpool]
    show markHeld (FMap.empty.dom \ ∅) (stripTok ∅ x₁.prod) = x₁.prod
    rw [FMap.dom_empty, Finset.empty_sdiff, markHeld_empty, stripTok_empty]
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml Z) = l at hmv
  cases hmv with
  | quiet => cases hl
  | node => cases hl
  | cont ho hp hj =>
    cases hl
    rw [hpool] at hprod
    have h1 := proof_resume_start_prod hprod hp
    rw [hsh] at hj
    exact join_cancel hj h1

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_bdPerm_cons (b : 𝔸 × 𝔸) (L : List (𝔸 × 𝔸)) :
    bdPerm (b :: L) = FinPerm.swap b.1 b.2 * bdPerm L := by
  simp [bdPerm]

omit [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_exists_fresh_pairs (A X : Finset 𝔸) :
    ∃ L : List (𝔸 × 𝔸), (L.map Prod.snd).toFinset = A ∧ (L.map Prod.snd).Nodup ∧
      Disjoint (L.map Prod.fst).toFinset (X ∪ A) ∧ (L.map Prod.fst).Nodup ∧
      (∀ b ∈ L, bdPerm L b.2 = b.1) ∧ bdPerm L * bdPerm L = 1 := by
  induction A using Finset.induction_on generalizing X with
  | empty => exact ⟨[], rfl, List.nodup_nil, by simp, List.nodup_nil, by simp, rfl⟩
  | @insert a A ha ih =>
    obtain ⟨L, hs, hsn, hd, hfn, hb, hinv⟩ := ih (X ∪ {a})
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (X ∪ insert a A ∪ (L.map Prod.fst).toFinset)
    simp only [Finset.mem_union, Finset.mem_insert, not_or] at hw
    obtain ⟨⟨hwX, hwa, hwA⟩, hwL⟩ := hw
    have haL : a ∉ (L.map Prod.fst).toFinset := fun h =>
      Finset.disjoint_left.1 hd h (by simp)
    have haS : a ∉ (L.map Prod.snd).toFinset := by rw [hs]; exact ha
    have hwS : w ∉ (L.map Prod.snd).toFinset := by rw [hs]; exact hwA
    have hPa : bdPerm L a = a := bdPerm_apply_of
      (fun b hb e => haL (by rw [← e]; exact List.mem_toFinset.2 (List.mem_map_of_mem hb)))
      (fun b hb e => haS (by rw [← e]; exact List.mem_toFinset.2 (List.mem_map_of_mem hb)))
    have hPw : bdPerm L w = w := bdPerm_apply_of
      (fun b hb e => hwL (by rw [← e]; exact List.mem_toFinset.2 (List.mem_map_of_mem hb)))
      (fun b hb e => hwS (by rw [← e]; exact List.mem_toFinset.2 (List.mem_map_of_mem hb)))
    have hcomm : bdPerm L * FinPerm.swap w a = FinPerm.swap w a * bdPerm L := by
      rw [SSA.SC.Pool.FinPerm.mul_swap_conj, hPa, hPw]
    refine ⟨(w, a) :: L, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.toFinset_cons, hs]
    · rw [List.map_cons]
      exact List.nodup_cons.2 ⟨fun h => haS (List.mem_toFinset.2 h), hsn⟩
    · rw [List.map_cons, List.toFinset_cons, Finset.disjoint_insert_left]
      refine ⟨by simp [hwX, hwa, hwA], ?_⟩
      rw [Finset.disjoint_left] at hd ⊢
      intro c hc hc'
      have := hd hc
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at this hc'
      tauto
    · rw [List.map_cons]
      exact List.nodup_cons.2 ⟨fun h => hwL (List.mem_toFinset.2 h), hfn⟩
    · intro b hb'
      rw [proof_bdPerm_cons]
      rcases List.mem_cons.1 hb' with rfl | hb'
      · simp only [FinPerm.mul_apply, hPa, FinPerm.swap_apply_right]
      · rw [FinPerm.mul_apply, hb b hb']
        have h1 : b.1 ∈ (L.map Prod.fst).toFinset := List.mem_toFinset.2 (List.mem_map_of_mem hb')
        exact FinPerm.swap_apply_of_ne_of_ne (fun e => hwL (by simpa [e] using h1))
          (fun e => haL (by simpa [e] using h1))
    · rw [proof_bdPerm_cons]
      show FinPerm.swap w a * bdPerm L * (FinPerm.swap w a * bdPerm L) = 1
      have hss : FinPerm.swap w a * FinPerm.swap w a = 1 := by
        conv_lhs => rw [← FinPerm.swap_inv w a]
        exact mul_inv_cancel _
      rw [← mul_assoc, mul_assoc (FinPerm.swap w a), hcomm, ← mul_assoc, hss, one_mul, hinv]

end

theorem proof_part_setThr_putTok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} (σ : Cfg 𝔸 S W Fml X) (t : 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p g : Part 𝔸 W Fml) (o : Option Fml) :
    ((σ.setThr t c p).putTok t o).part g = ((σ.setThr t c' p).putTok t o).part g := by
  funext i
  cases o <;> cases i <;>
    simp [Cfg.part, Cfg.setThr, Cfg.putTok, Cfg.tokPart, FMap.val_insert] <;> split_ifs <;> rfl

theorem proof_slots_setThr_putTok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} (σ : Cfg 𝔸 S W Fml X) (t : 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml) :
    ((σ.setThr t c p).putTok t o).slots = ((σ.setThr t c' p).putTok t o).slots := by
  cases o <;> rfl

theorem RoundPool.proof_drop {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] {Zr : Type u} [Nominal 𝔸 Zr]
    {τz : Zr → Z} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    (h : RoundPool τz σr σ) (t : 𝔸) :
    RoundPool τz ((σr.dropOut t).dropTok t) ((σ.dropOut t).dropTok t) := by
  refine ⟨h.pool, fun a => ?_, ?_, h.rest⟩
  · show (σ.out.erase t).val a = ((σr.out.erase t).val a).map _
    by_cases hat : a = t
    · subst hat; simp
    · rw [FMap.val_erase_of_ne _ hat, FMap.val_erase_of_ne _ hat]; exact h.out a
  · show σ.tok.erase t = σr.tok.erase t
    rw [h.tok]

theorem RoundPool.proof_part_eq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] {Zr : Type u} [Nominal 𝔸 Zr]
    {τz : Zr → Z} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    (h : RoundPool τz σr σ) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : slotTblEnv i = false) :
    σr.part g i = σ.part g' i := by
  cases i with
  | thr t => simp only [Cfg.part, h.pool t]; cases σr.pool.val t <;> rfl
  | tok t => simp only [Cfg.part, Cfg.tokPart, h.tok]
  | out t => simp only [Cfg.part, h.out t]; cases σr.out.val t <;> rfl
  | rest => simp only [Cfg.part, h.rest]
  | _ => simp [slotTblEnv] at hi

theorem proof_filter_slots_drop {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    ((σ.dropOut t).dropTok t).slots.filter (fun i => slotTblEnv i) =
      σ.slots.filter (fun i => slotTblEnv i) := by
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  cases i <;> simp [slotTblEnv, Cfg.dropOut, Cfg.dropTok]

theorem proof_part_drop_tbl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (g : Part 𝔸 W Fml) {i : Slot 𝔸}
    (hi : slotTblEnv i = true) : ((σ.dropOut t).dropTok t).part g i = σ.part g i := by
  cases i <;> simp_all [slotTblEnv, Cfg.part, Cfg.dropOut, Cfg.dropTok]

theorem LzSt.proof_shown_of_empty {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} (hl : x.pool.lk = FMap.empty)
    (hp : x.priv = ∅) : x.shown = x.prod := by
  unfold LzSt.shown
  rw [hl, hp, FMap.dom_empty, Finset.empty_sdiff, markHeld_empty, stripTok_empty]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {Zr : Type u} [Nominal 𝔸 Zr]

theorem LzSt.proof_supports_noFree {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} (h : Supports (↑s : Set 𝔸) x) :
    Supports (↑s : Set 𝔸) (LzSt.noFree x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := LzSt.supports_iff.1 h
  obtain ⟨e1, e2, e3, -, e5⟩ := LibSt.supports_iff.1 h3
  exact LzSt.supports_iff.2 ⟨h1, h2, LibSt.supports_iff.2 ⟨e1, e2, e3, Finset.empty_subset _, e5⟩,
    h4, h5, h6, h7, h8⟩

theorem proof_supports_of_join {s : Set 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c) (ha : Supports s a)
    (hb : Supports s b) : Supports s c := fun π hπ => by
  have h1 := NomSepAlg.join_smul π h
  rw [ha π hπ, hb π hπ] at h1
  exact join_func h1 h

theorem proof_supports_opt_of_val {β : Type u} [MulAction (FinPerm 𝔸) β] {s : Finset 𝔸} {m : FMap 𝔸 β}
    {a : 𝔸} (h : Supports (↑s : Set 𝔸) m) : Supports (↑s : Set 𝔸) (m.val a) := by
  cases e : m.val a with
  | none => exact fun π _ => rfl
  | some b => exact fun π hπ => congrArg some (FMap.supports_val h e π hπ)

end

end SSA.V4e6bef02.SC.Pool
