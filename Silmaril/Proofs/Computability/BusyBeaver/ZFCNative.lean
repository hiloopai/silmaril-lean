module

public import Silmaril.Computability.BusyBeaver.ZFC.Native.Defs
import Silmaril.Logic.SetTheory.Coding.Thms
import Silmaril.Logic.SetTheory.Trace.Graph.Thms

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC.Native.Proofs

open Silmaril.Computability.BusyBeaver.ZFC.Native
open Silmaril.Logic.SetTheory.Inductive
open Silmaril.Logic.SetTheory.Inductive.Coding
open Silmaril.Logic.SetTheory (numeral)
open Formula

universe u

/-! ## Encodings -/

theorem pair_ne_empty (a b : ZFSet.{u}) : ZFSet.pair a b ≠ ∅ := by
  intro h
  have : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := by
    rw [ZFSet.pair, ZFSet.mem_pair]
    exact Or.inl rfl
  rw [h] at this
  exact ZFSet.notMem_empty _ this

theorem numeral_inj {i j : Nat} : numeral.{u} i = numeral j ↔ i = j :=
  Silmaril.Logic.SetTheory.numeral_injective.eq_iff

theorem encList_eq_empty {l : List Nat} : encList.{u} l = ∅ ↔ l = [] := by
  cases l with
  | nil => simp [encList]
  | cons a l => simp [encList, pair_ne_empty]

theorem pair_eq_encList {x y : ZFSet.{u}} {l : List Nat} :
    ZFSet.pair x y = encList l ↔ ∃ a l', l = a :: l' ∧ x = numeral a ∧ y = encList l' := by
  cases l with
  | nil => simp [encList, pair_ne_empty]
  | cons a l => simp [encList, ZFSet.pair_inj]

theorem encList_injective : Function.Injective encList.{u} := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => exact (encList_eq_empty.1 h.symm).symm
  | cons a l ih =>
    obtain ⟨b, l', rfl, hab, hl⟩ := pair_eq_encList.1 h
    rw [numeral_inj.1 hab, ih hl]

theorem encList_inj {l₁ l₂ : List Nat} : encList.{u} l₁ = encList l₂ ↔ l₁ = l₂ :=
  encList_injective.eq_iff

theorem cfg_eq_encCfg {q L a R : ZFSet.{u}} {c : TableCode.Cfg} :
    ZFSet.pair q (ZFSet.pair L (ZFSet.pair a R)) = encCfg c ↔
      q = numeral c.1 ∧ L = encList c.2.1 ∧ a = numeral c.2.2.1 ∧ R = encList c.2.2.2 := by
  simp only [encCfg, ZFSet.pair_inj]

/-! ## Formula semantics -/

variable {n : Nat} (E : Fin n → ZFSet.{u})

theorem empty_ne_pair (a b : ZFSet.{u}) : (∅ : ZFSet.{u}) ≠ ZFSet.pair a b :=
  (pair_ne_empty a b).symm

theorem eval_isNumeralAt (k : Nat) (x : Fin n) : (isNumeralAt k x).eval E ↔ E x = numeral k := by
  induction k generalizing n with
  | zero => simp [isNumeralAt, eval_isEmptyAt]
  | succ k ih =>
    simp only [isNumeralAt, eval, ih, eval_isSuccAt, Fin.cons_zero, Fin.cons_succ,
      exists_eq_left, Silmaril.Logic.SetTheory.numeral_succ]

theorem eval_isCfgAt (x q l a r : Fin n) : (isCfgAt x q l a r).eval E ↔
    E x = ZFSet.pair (E q) (ZFSet.pair (E l) (ZFSet.pair (E a) (E r))) := by
  simp only [isCfgAt, eval, eval_isPairAt, Fin.cons_zero, Fin.cons_succ, exists_eq_left]

theorem eval_isCfgQAt (k : Nat) (x l a r : Fin n) : (isCfgQAt k x l a r).eval E ↔
    E x = ZFSet.pair (numeral k) (ZFSet.pair (E l) (ZFSet.pair (E a) (E r))) := by
  simp only [isCfgQAt, eval, eval_isNumeralAt, eval_isCfgAt, Fin.cons_zero, Fin.cons_succ,
    exists_eq_left]

theorem eval_isCfgQAAt (q a : Nat) (x l r : Fin n) : (isCfgQAAt q a x l r).eval E ↔
    E x = ZFSet.pair (numeral q) (ZFSet.pair (E l) (ZFSet.pair (numeral a) (E r))) := by
  simp only [isCfgQAAt, eval, eval_isNumeralAt, eval_isCfgQAt, Fin.cons_zero, Fin.cons_succ,
    exists_eq_left]

theorem eval_isPushAt (w : Nat) (y l : Fin n) :
    (isPushAt w y l).eval E ↔ E y = ZFSet.pair (numeral w) (E l) := by
  simp only [isPushAt, eval, eval_isNumeralAt, eval_isPairAt, Fin.cons_zero, Fin.cons_succ,
    exists_eq_left]

theorem eval_rightNext (t w : Nat) (d L R : Fin n) (lt rt : List Nat)
    (hL : E L = encList lt) (hR : E R = encList rt) :
    (rightNext t w d L R).eval E ↔ E d = encCfg (t, w :: lt, rt.headD 0, rt.tail) := by
  simp only [rightNext, eval, eval_isPairAt, eval_isPushAt, eval_isCfgQAt, eval_isEmptyAt,
    eval_isNumeralAt, Fin.cons_zero, Fin.cons_succ, hL, hR, exists_eq_left]
  cases rt with
  | nil => simp [encList, encCfg, empty_ne_pair]
  | cons r rt =>
    simp [encList, encCfg, pair_ne_empty, ZFSet.pair_inj]

theorem eval_leftNext (t w : Nat) (d L R : Fin n) (lt rt : List Nat)
    (hL : E L = encList lt) (hR : E R = encList rt) :
    (leftNext t w d L R).eval E ↔ E d = encCfg (t, lt.tail, lt.headD 0, w :: rt) := by
  simp only [leftNext, eval, eval_isPairAt, eval_isPushAt, eval_isCfgQAt, eval_isEmptyAt,
    eval_isNumeralAt, Fin.cons_zero, Fin.cons_succ, hL, hR, exists_eq_left]
  cases lt with
  | nil => simp [encList, encCfg, empty_ne_pair]
  | cons l lt =>
    simp [encList, encCfg, pair_ne_empty, ZFSet.pair_inj]

theorem eval_next (p : TableCode) (i : InstructionCode) (d L R : Fin n) (q a : Nat)
    (lt rt : List Nat) (hL : E L = encList lt) (hR : E R = encList rt) :
    (cond i.2.1
      (rightNext (i.2.2 % (p.1 + 1)) (i.1 % (p.2.1 + 1)) d L R)
      (leftNext (i.2.2 % (p.1 + 1)) (i.1 % (p.2.1 + 1)) d L R)).eval E ↔
      E d = encCfg (p.advance (q, lt, a, rt) i) := by
  obtain ⟨w, b, t⟩ := i
  cases b
  · exact eval_leftNext E _ _ d L R lt rt hL hR
  · exact eval_rightNext E _ _ d L R lt rt hL hR

theorem eval_instrAt (p : TableCode) (q a : Nat) (i : InstructionCode) (c d : Fin n)
    (cfg : TableCode.Cfg) (hc : E c = encCfg cfg) :
    (instrAt p q a i c d).eval E ↔
      cfg.1 = q ∧ cfg.2.2.1 = a ∧ E d = encCfg (p.advance cfg i) := by
  obtain ⟨q₀, lt, a₀, rt⟩ := cfg
  simp only [instrAt, eval, eval_isCfgQAAt, Fin.cons_zero, Fin.cons_succ, hc]
  constructor
  · rintro ⟨L, R, h, hn⟩
    obtain ⟨hq, rfl, ha, rfl⟩ := cfg_eq_encCfg.1 h.symm
    have := (eval_next (Fin.cons (encList rt) (Fin.cons (encList lt) E)) p i d.succ.succ
      (Fin.succ 0) 0 q₀ a₀ lt rt rfl rfl).1 hn
    simp only [Fin.cons_succ] at this
    exact ⟨(numeral_inj.1 hq).symm, (numeral_inj.1 ha).symm, this⟩
  · rintro ⟨rfl, rfl, hd⟩
    refine ⟨encList lt, encList rt, rfl, (eval_next (Fin.cons (encList rt) (Fin.cons (encList lt) E))
      p i d.succ.succ (Fin.succ 0) 0 q₀ a₀ lt rt rfl rfl).2 ?_⟩
    simpa only [Fin.cons_succ] using hd

theorem eval_entryAt (p : TableCode) (q a : Nat) (c d : Fin n)
    (cfg : TableCode.Cfg) (hc : E c = encCfg cfg) :
    (entryAt p q a c d).eval E ↔ ∃ i, p.entry q a = some i ∧
      cfg.1 = q ∧ cfg.2.2.1 = a ∧ E d = encCfg (p.advance cfg i) := by
  unfold entryAt
  cases h : p.entry q a with
  | none => simp [eval]
  | some i => simp only [eval_instrAt E p q a i c d cfg hc, Option.some.injEq, exists_eq_left']

theorem eval_bigOr (l : List (Formula n)) : (bigOr l).eval E ↔ ∃ φ ∈ l, φ.eval E := by
  induction l with
  | nil => simp [bigOr, eval]
  | cons φ l ih => simp [bigOr, eval, ih]

theorem eval_stepFormula (p : TableCode) (c d : Fin n) (cfg : TableCode.Cfg)
    (hc : E c = encCfg cfg) (hq : cfg.1 ≤ p.1) (ha : cfg.2.2.1 ≤ p.2.1) :
    (stepFormula p c d).eval E ↔ ∃ c', p.step cfg = some c' ∧ E d = encCfg c' := by
  simp only [stepFormula, eval_bigOr, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨φ, ⟨q, -, a, -, rfl⟩, h⟩
    obtain ⟨i, hi, rfl, rfl, hd⟩ := (eval_entryAt E p q a c d cfg hc).1 h
    refine ⟨_, ?_, hd⟩
    simp [TableCode.step, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hq),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha), hi]
  · rintro ⟨c', hs, hd⟩
    simp only [TableCode.step, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hq),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha), Option.map_eq_some_iff] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    exact ⟨_, ⟨cfg.1, Nat.lt_succ_of_le hq, cfg.2.2.1, Nat.lt_succ_of_le ha, rfl⟩,
      (eval_entryAt E p _ _ c d cfg hc).2 ⟨i, hi, rfl, rfl, hd⟩⟩

/-! ## Runs -/

theorem mod_le (a m : Nat) : a % (m + 1) ≤ m := Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos m))

theorem valid_init (p : TableCode) : Valid p (TableCode.init 0 []) := by
  simp [Valid, TableCode.init]

theorem headD_le {l : List Nat} {m : Nat} (h : ∀ s ∈ l, s ≤ m) : l.headD 0 ≤ m := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l => exact h a (List.mem_cons_self ..)

theorem tail_le {l : List Nat} {m : Nat} (h : ∀ s ∈ l, s ≤ m) : ∀ s ∈ l.tail, s ≤ m :=
  fun s hs => h s (List.mem_of_mem_tail hs)

theorem valid_step {p : TableCode} {c c' : TableCode.Cfg} (hv : Valid p c)
    (hs : p.step c = some c') : Valid p c' := by
  obtain ⟨-, -, hL, hR⟩ := hv
  simp only [TableCode.step, Option.map_eq_some_iff] at hs
  obtain ⟨⟨w, b, t⟩, -, rfl⟩ := hs
  cases b
  · refine ⟨mod_le _ _, headD_le hL, tail_le hL, ?_⟩
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact mod_le _ _
    · exact hR s hs
  · refine ⟨mod_le _ _, headD_le hR, ?_, tail_le hR⟩
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact mod_le _ _
    · exact hL s hs

theorem valid_runFrom {p : TableCode} {i : Nat} {c : TableCode.Cfg}
    (h : p.runFrom (TableCode.init 0 []) i = some c) : Valid p c := by
  induction i generalizing c with
  | zero =>
    simp only [TableCode.runFrom, Option.some.injEq] at h
    exact h ▸ valid_init p
  | succ i ih =>
    simp only [TableCode.runFrom, Option.bind_eq_some_iff] at h
    obtain ⟨c₀, h₀, hs⟩ := h
    exact valid_step (ih h₀) hs

theorem holds_init (x : ZFSet.{u}) :
    Trace.Holds initFormula Fin.elim0 x ↔ x = encCfg (TableCode.init 0 []) := by
  simp only [Trace.Holds, initFormula, eval, eval_isEmptyAt, eval_isCfgAt, Fin.cons_zero,
    Fin.cons_succ, exists_eq_left]
  rfl

theorem step_encCfg (p : TableCode) {c : TableCode.Cfg} (hv : Valid p c) (y : ZFSet.{u}) :
    Trace.Step (stepFormula p (Fin.succ 0) 0) Fin.elim0 (encCfg c) y ↔
      ∃ c', p.step c = some c' ∧ y = encCfg c' :=
  eval_stepFormula _ p _ _ c rfl hv.1 hv.2.1

theorem blocked_encCfg (p : TableCode) {c : TableCode.Cfg} (hv : Valid p c) :
    Trace.Holds (blockedFormula p) Fin.elim0 (encCfg.{u} c) ↔ p.step c = none := by
  simp only [Trace.Holds, blockedFormula, eval]
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · intro h c' hc'
    exact h ⟨encCfg c', (eval_stepFormula _ p _ _ c rfl hv.1 hv.2.1).2 ⟨c', hc', rfl⟩⟩
  · rintro h ⟨y, hy⟩
    obtain ⟨c', hc', -⟩ := (eval_stepFormula _ p _ _ c rfl hv.1 hv.2.1).1 hy
    exact h c' hc'

theorem runFrom_none_add (p : TableCode) {j : Nat} (h : p.runFrom (TableCode.init 0 []) j = none)
    (k : Nat) : p.runFrom (TableCode.init 0 []) (j + k) = none := by
  induction k with
  | zero => exact h
  | succ k ih => simp [TableCode.runFrom, ih]

theorem runFrom_some_of_le (p : TableCode) {i m : Nat} (hm : (p.runFrom (TableCode.init 0 []) m).isSome)
    (him : i ≤ m) : ∃ c, p.runFrom (TableCode.init 0 []) i = some c := by
  cases h : p.runFrom (TableCode.init 0 []) i with
  | some c => exact ⟨c, rfl⟩
  | none =>
    have := runFrom_none_add p h (m - i)
    rw [Nat.add_sub_cancel' him] at this
    simp [this] at hm

theorem run_iff (p : TableCode) (m : Nat) :
    (∃ x : ZFSet.{u}, Trace.Holds initFormula Fin.elim0 x ∧
      Trace.Run (Trace.Step (stepFormula p (Fin.succ 0) 0) Fin.elim0)
        (Trace.Holds (blockedFormula p) Fin.elim0) m x) ↔
      ∃ c, p.runFrom (TableCode.init 0 []) m = some c ∧ p.step c = none := by
  constructor
  · rintro ⟨x, hx, t, rfl, hs, hF⟩
    rw [holds_init] at hx
    have key : ∀ i ≤ m, ∃ c, p.runFrom (TableCode.init 0 []) i = some c ∧ t i = encCfg c := by
      intro i hi
      induction i with
      | zero => exact ⟨_, rfl, hx⟩
      | succ i ih =>
        obtain ⟨c, hc, hti⟩ := ih (Nat.le_of_succ_le hi)
        have hstep := hs i hi
        rw [hti, step_encCfg p (valid_runFrom hc)] at hstep
        obtain ⟨c', hc', ht'⟩ := hstep
        exact ⟨c', by simp [TableCode.runFrom, hc, hc'], ht'⟩
    obtain ⟨c, hc, htm⟩ := key m le_rfl
    rw [htm, blocked_encCfg p (valid_runFrom hc)] at hF
    exact ⟨c, hc, hF⟩
  · rintro ⟨c, hc, hb⟩
    refine ⟨_, (holds_init _).2 rfl,
      fun i => encCfg ((p.runFrom (TableCode.init 0 []) i).getD (TableCode.init 0 [])), rfl,
      fun i hi => ?_, ?_⟩
    · obtain ⟨ci, hci⟩ := runFrom_some_of_le p (by simp [hc]) (Nat.le_of_lt hi)
      obtain ⟨cj, hcj⟩ := runFrom_some_of_le p (by simp [hc]) (Nat.succ_le_of_lt hi)
      have hs : p.step ci = some cj := by
        simpa [TableCode.runFrom, hci] using hcj
      simp only [hci, hcj, Option.getD_some]
      exact (step_encCfg p (valid_runFrom hci) _).2 ⟨cj, hs, rfl⟩
    · simp only [hc, Option.getD_some]
      exact (blocked_encCfg p (valid_runFrom hc)).2 hb

theorem blocked_iff (p : TableCode) :
    (∃ m c, p.runFrom (TableCode.init 0 []) m = some c ∧ p.step c = none) ↔
      ∃ n, p.runFrom (TableCode.init 0 []) n = none := by
  constructor
  · rintro ⟨m, c, hc, hb⟩
    exact ⟨m + 1, by simp [TableCode.runFrom, hc, hb]⟩
  · intro h
    classical
    let n := Nat.find h
    have hn : p.runFrom (TableCode.init 0 []) n = none := Nat.find_spec h
    cases hn0 : n with
    | zero => simp [hn0, TableCode.runFrom] at hn
    | succ m =>
      have hm : p.runFrom (TableCode.init 0 []) m ≠ none :=
        Nat.find_min h (by omega)
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hm
      refine ⟨m, c, hc, ?_⟩
      rw [hn0] at hn
      simpa [TableCode.runFrom, hc] using hn

theorem holds_haltingSentence (p : TableCode) :
    Formula.holds (M := ZFSet.{u}) (haltingSentence p) ↔
      ∃ n, p.runFrom (TableCode.init 0 []) n = none := by
  rw [haltingSentence, Trace.Graph.holds_graphTrace, ← blocked_iff]
  exact exists_congr fun m => run_iff p m

end Silmaril.Computability.BusyBeaver.ZFC.Native.Proofs
