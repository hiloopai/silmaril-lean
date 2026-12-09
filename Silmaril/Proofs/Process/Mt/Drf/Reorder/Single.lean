module

public import Silmaril.Process.Mt.Drf.Reorder.Single.Defs
public import Silmaril.Proofs.Process.Mt.Drf.Reorder

/-!
# Reordering TSO runs: one pending entry (proofs)

The header is `Silmaril/Process/Mt/Drf/Reorder/Single/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Reorder.Single

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own
open Silmaril.Process.Mt.Reorder
open Silmaril.Proofs.Process.Mt.Own
open Silmaril.Proofs.Process.Mt.Reorder
open Silmaril.X86.MemEvent (Event Agree Patched readSet writeSet)

variable {γ : Type}

/-! ## Thread tables -/

section
variable {σ : Type}

theorem setTh_swap {th : Nat → Option (TRec σ)} {t u : Nat} (h : t ≠ u) (x y : TRec σ) :
    setTh (setTh th u x) t y = setTh (setTh th t y) u x :=
  upd_comm th (Ne.symm h) (some x) (some y)

theorem wakeAll_setTh {th : Nat → Option (TRec σ)} {ws : List Nat} {u : Nat} (h : u ∉ ws)
    (x : TRec σ) : wakeAll (setTh th u x) ws = setTh (wakeAll th ws) u x := by
  funext w
  simp only [wakeAll, setTh, upd]
  by_cases hw : w = u
  · subst hw; simp [h]
  · simp [hw]

theorem wakes_ne {th : Nat → Option (TRec σ)} {a n : Nat} {ws : List Nat} {u : Nat}
    (hu : Run th u) (h : Wakes th a n ws) : u ∉ ws := fun hm => by
  obtain ⟨r, s, hr, hs⟩ := hu
  obtain ⟨r', k, hr', hs'⟩ := h.2.2 u hm
  rw [hr] at hr'; cases hr'; rw [hs] at hs'; cases hs'

theorem wakes_setTh {th : Nat → Option (TRec σ)} {a n : Nat} {ws : List Nat} {u : Nat}
    (hu : u ∉ ws) (x : TRec σ) (h : Wakes (setTh th u x) a n ws) : Wakes th a n ws :=
  ⟨h.1, h.2.1, fun w hw => by
    have hne : w ≠ u := fun e => hu (e ▸ hw)
    obtain ⟨r, k, hr, hs⟩ := h.2.2 w hw
    exact ⟨r, k, by rw [setTh_ne hne] at hr; exact hr, hs⟩⟩

theorem liveT_of_run {th : Nat → Option (TRec σ)} {u : Nat} (h : Run th u) : LiveT th u := by
  obtain ⟨r, s, hr, hs⟩ := h
  exact ⟨r, hr, by rw [hs]; rfl⟩

open Classical in
theorem lastExit_run {th : Nat → Option (TRec σ)} {u : Nat} (h : Run th u) (code : Nat) :
    lastExit th code = none := by
  unfold lastExit
  split
  · rfl
  · next hn => exact absurd ⟨u, liveT_of_run h⟩ hn

end

/-! ## Memories -/

/-- An access list whose writes list is empty has no store event. -/
theorem writeSet_of_nil {es : List Event} {m : Memory} (h : writesOf es m = []) (a : Nat) :
    ¬ writeSet es a := by
  rintro ⟨ev, hev, hw, -⟩
  have := List.filterMap_eq_nil_iff.1 h ev hev
  simp [hw] at this

/-- `writeBytes` keeps the mapping list and every byte outside the written span. -/
theorem writeBytes_out {m m' : Memory} {a : Nat} {bs : List Silmaril.Process.Byte}
    (h : m.writeBytes a bs = some m') :
    m'.regions = m.regions ∧ ∀ x, ¬ (a ≤ x ∧ x < a + bs.length) → m'.bytes[x]? = m.bytes[x]? := by
  unfold Memory.writeBytes at h
  split at h
  · cases h; exact ⟨rfl, fun x hx => install_out hx⟩
  · cases h

/-! ## The lagging configuration -/

theorem fresh_buf_ne {σ : Type} {B : MtCfg σ γ sc.S} {u t : Nat} {r : TRec σ} {s' : σ}
    {W : List BufEntry} (h : t ≠ u) : (freshCfg B u r s' W).ms.buf t = [] :=
  upd_ne (f := fun _ => ([] : List BufEntry)) h

theorem fresh_buf_self {σ : Type} {B : MtCfg σ γ sc.S} {u : Nat} {r : TRec σ} {s' : σ}
    {W : List BufEntry} : (freshCfg B u r s' W).ms.buf u = W :=
  upd_self (fun _ : Nat => ([] : List BufEntry)) u W

theorem fresh_th_self {σ : Type} {B : MtCfg σ γ sc.S} {u : Nat} {r : TRec σ} {s' : σ}
    {W : List BufEntry} : (freshCfg B u r s' W).th u = some { r with st := .run s' } :=
  upd_self B.th u _

theorem fresh_view_ne {σ : Type} {B : MtCfg σ γ sc.S} {u t : Nat} {r : TRec σ} {s' : σ}
    {W : List BufEntry} (h : t ≠ u) : tso.view (freshCfg B u r s' W).ms t = B.ms := by
  show overlay B.ms (upd (fun _ => []) u W t) = B.ms
  rw [upd_ne h]; rfl

theorem fresh_th_ne {σ : Type} {B : MtCfg σ γ sc.S} {u t : Nat} {r : TRec σ} {s' : σ}
    {W : List BufEntry} (h : t ≠ u) : (freshCfg B u r s' W).th t = B.th t := setTh_ne h

/-- A configuration equal, field by field, to a lagging configuration is it. -/
theorem fresh_ext {σ : Type} {B : MtCfg σ γ sc.S} {u : Nat} {r : TRec σ} {s' : σ} {e : BufEntry}
    {c : MtCfg σ γ tso.S} (hth : c.th = setTh B.th u { r with st := .run s' })
    (hm : c.ms.mem = B.ms) (hb : c.ms.buf = oneBuf u e) (hps : c.ps = B.ps) (hg : c.g = B.g)
    (hmt : c.mt = B.mt) (hst : c.status = B.status) : c = freshCfg B u r s' [e] := by
  obtain ⟨th, ⟨mem, buf⟩, ps, g, mt, status⟩ := c
  simp only at hth hm hb hps hg hmt hst
  subst hth hm hb hps hg hmt hst
  rfl

/-- In a one-entry configuration no flush keeps the entry pending. -/
theorem oneBuf_no_flush {s ms' : TsoS} {u : Nat} {e : BufEntry} (hb : s.buf = oneBuf u e)
    (hf : tso.silent s ms') (hb' : ms'.buf = oneBuf u e) : False := by
  obtain ⟨t, e', rest, hbt, rfl⟩ := hf
  by_cases htu : t = u
  · subst htu
    rw [hb, oneBuf, upd_self] at hbt
    cases hbt
    have := congrFun hb' t
    simp only [upd_self, oneBuf] at this
    cases this
  · rw [hb, oneBuf, upd_ne htu] at hbt
    cases hbt

/-! ## Kernel writes -/

section
variable {σ : Type} {P : PrimTable γ} {r : TRec σ}

theorem writes_clone {fl sp ptid : Silmaril.X86.Word} {rest : List Silmaril.X86.Word}
    {k : Silmaril.X86.Word → σ} {ch : σ} {x : Nat} (h : word4 ptid.toNat x) :
    (UOut.sys nrClone (fl :: sp :: ptid :: rest) k ch : UOut σ γ).Writes P r x := by
  simp only [UOut.Writes, nrClone, nrFutex, nrGettid, nrSetTid, nrExitGroup]; simpa using h

theorem writes_exit {code : Silmaril.X86.Word} {rest : List Silmaril.X86.Word}
    {k : Silmaril.X86.Word → σ} {ch : σ} {c x : Nat} (hc : r.ctid = some c) (h : word4 c x) :
    (UOut.sys nrExit (code :: rest) k ch : UOut σ γ).Writes P r x := by
  simp only [UOut.Writes, nrClone, nrExit, nrFutex, nrGettid, nrSetTid, nrExitGroup]
  simpa using ⟨c, hc, h⟩

end

/-! ## One step of the window -/

section
variable {U : UIsa γ} {P : PrimTable γ} {base : Base γ}

/-- In a race-free configuration, no action of another thread writes a byte `u`'s buffered
step touches. -/
theorem noW_of_noRace {B : MtCfg U.St γ sc.S} (hnr : ¬ Race U P B) {u : Nat} {r : TRec U.St}
    {s s' : U.St} {es : List Event} {n : Memory} (ht : B.th u = some r) (hr : r.st = .run s)
    (hs : U.step u s B.ms B.g (.step s' (some es) n)) (hbar : barrier es = false) {v : Nat}
    {rv : TRec U.St} {sv : U.St} {o : UOut U.St γ} (hv : v ≠ u) (htv : B.th v = some rv)
    (hrv : rv.st = .run sv) (hsv : U.step v sv B.ms B.g o) (a : Nat) (hw : o.Writes P rv a) :
    ¬ (readSet es a ∨ writeSet es a) := fun ha =>
  hnr ⟨u, v, r, rv, s, sv, _, o, Ne.symm hv, ht, hr, htv, hrv, hs, hsv, .inl hbar, a,
    .inr ⟨hw, ha.elim (fun h => .inr h) (fun h => .inl h)⟩⟩

/-- A memory that differs from `m` only on bytes `u`'s step does not touch agrees with `m` on
its read set. -/
theorem agree_of_out {es : List Event} {m m' : Memory} {W : Nat → Prop}
    (hreg : m'.regions = m.regions) (hout : ∀ a, ¬ W a → m'.bytes[a]? = m.bytes[a]?)
    (hd : ∀ a, W a → ¬ (readSet es a ∨ writeSet es a)) : Agree (readSet es) m m' :=
  ⟨hreg.symm, fun a ha => (hout a fun hw => hd a hw (.inl ha)).symm⟩

/-- `u`'s step stays offered, with the same entry, on a memory that agrees on its read set. -/
theorem keep_offer (hE : EvLocal U) {B : MtCfg U.St γ sc.S} {u : Nat} {s s' : U.St}
    {es : List Event} {n : Memory} {e : BufEntry} (hs : U.step u s B.ms B.g (.step s' (some es) n))
    (h1 : writesOf es n = [e]) {m' : Memory} (hag : Agree (readSet es) B.ms m') :
    ∃ n', U.step u s m' B.g (.step s' (some es) n') ∧ writesOf es n' = [e] := by
  obtain ⟨n', hs', hp⟩ := hE u s B.ms B.g s' es n hs m' hag
  exact ⟨n', hs', (writesOf_congr fun a ha => hp.inside a ha).trans h1⟩

/-- **One step of the window, mirrored.** Let `B` be race free, with `u`'s buffered step offered
and buffering the single entry `e`. A window step from the lagging configuration
`freshCfg B u r s' [e]` either changes nothing, or is mirrored by one SC step `B → B'` of the same
thread and arm, after which `u` still has record `r`, its step is still offered with the same
entry, and the window configuration lags `B'`. -/
theorem lag_step (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    {B : MtCfg U.St γ sc.S} (hnr : ¬ Race U P B) {u : Nat} {r : TRec U.St} {s s' : U.St}
    {es : List Event} {n : Memory} {e : BufEntry} (ht : B.th u = some r) (hr : r.st = .run s)
    (hs : U.step u s B.ms B.g (.step s' (some es) n)) (hbar : barrier es = false)
    (h1 : writesOf es n = [e]) (hT : ∃ a, readSet es a ∨ writeSet es a)
    {c' : MtCfg U.St γ tso.S} (hst : OneStep U P base u e (freshCfg B u r s' [e]) c') :
    c' = freshCfg B u r s' [e] ∨ ∃ B' n', MtStep U sc P base B B' ∧ B'.th u = some r ∧
      U.step u s B'.ms B'.g (.step s' (some es) n') ∧ writesOf es n' = [e] ∧
        c' = freshCfg B' u r s' [e] := by
  obtain ⟨hstep, hbuf, hthu⟩ := hst
  have hrun : Run (freshCfg B u r s' [e]).th u := ⟨_, s', fresh_th_self, rfl⟩
  have hrunB : Run B.th u := ⟨r, s, ht, hr⟩
  have hne : ∀ {t}, (freshCfg B u r s' [e]).ms.buf t = [] → t ≠ u := fun hy h => by
    subst h; rw [fresh_buf_self] at hy; cases hy
  have noW : ∀ {v rv sv} {o : UOut U.St γ}, v ≠ u → (freshCfg B u r s' [e]).th v = some rv →
      rv.st = .run sv → U.step v sv (tso.view (freshCfg B u r s' [e]).ms v) B.g o →
        ∀ a, o.Writes P rv a → ¬ (readSet es a ∨ writeSet es a) := fun hv htv hrv hsv =>
    noW_of_noRace hnr ht hr hs hbar hv (by rwa [fresh_th_ne hv] at htv) hrv
      (by rwa [fresh_view_ne hv] at hsv)
  have noAll : ∀ {v rv sv} {o : UOut U.St γ}, v ≠ u → (freshCfg B u r s' [e]).th v = some rv →
      rv.st = .run sv → U.step v sv (tso.view (freshCfg B u r s' [e]).ms v) B.g o →
        (∀ a, o.Writes P rv a) → False := fun hv htv hrv hsv hall => by
    obtain ⟨a, ha⟩ := hT
    exact noW hv htv hrv hsv a (hall a) ha
  cases hstep with
  | @user t rt st st' es2 m2 ms' hl ht2 hr2 hs2 hm =>
    obtain ⟨hreg, hm⟩ := hm
    by_cases htu : t = u
    · subst htu
      rcases es2 with _ | es2
      · obtain ⟨hy, -⟩ := hm
        exact absurd hy (by rw [fresh_buf_self]; exact List.cons_ne_nil _ _)
      by_cases hb2 : barrier es2 = true
      · simp only [hb2, ↓reduceIte] at hm
        exact absurd hm.1 (by rw [fresh_buf_self]; exact List.cons_ne_nil _ _)
      have hb2' : barrier es2 = false := by simpa using hb2
      simp only [hb2', Bool.false_eq_true, ↓reduceIte] at hm
      subst hm
      left
      refine fresh_ext (funext fun w => ?_) rfl hbuf rfl rfl rfl rfl
      by_cases hw : w = t
      · subst hw; exact hthu.trans (by rw [fresh_th_self, setTh, upd_self])
      · show setTh (freshCfg B t r s' [e]).th t _ w = setTh B.th t _ w
        rw [setTh_ne hw, setTh_ne hw, fresh_th_ne hw]
    have ht2' : B.th t = some rt := by rwa [fresh_th_ne htu] at ht2
    have hs2' : U.step t st B.ms B.g (.step st' es2 m2) := by rwa [fresh_view_ne htu] at hs2
    have hthB : (setTh B.th t { rt with st := .run st' }) u = some r := by rw [setTh_ne (Ne.symm htu), ht]
    have hthc : setTh (freshCfg B u r s' [e]).th t { rt with st := .run st' } =
        setTh (setTh B.th t { rt with st := .run st' }) u { r with st := .run s' } :=
      setTh_swap htu _ _
    rcases es2 with _ | es2
    · exact (noAll htu ht2 hr2 hs2 fun _ => trivial).elim
    obtain ⟨n2, -, hp2⟩ := hE t st B.ms B.g st' es2 m2 hs2' B.ms ⟨rfl, fun _ _ => rfl⟩
    by_cases hb2 : barrier es2 = true
    · simp only [hb2, ↓reduceIte] at hm
      obtain ⟨-, rfl⟩ := hm
      obtain ⟨n', hn', hw'⟩ := keep_offer hE hs h1
        (agree_of_out hp2.regions hp2.outside (noW htu ht2 hr2 hs2))
      right
      exact ⟨{ B with th := setTh B.th t { rt with st := .run st' }, ms := m2 }, n',
        MtStep.user (C := B) hl ht2' hr2 hs2' rfl, hthB, hn', hw',
        fresh_ext hthc rfl hbuf rfl rfl rfl rfl⟩
    · have hb2' : barrier es2 = false := by simpa using hb2
      simp only [hb2', Bool.false_eq_true, ↓reduceIte] at hm
      subst hm
      have hW : writesOf es2 m2 = [] := by
        have := congrFun hbuf t
        simpa [oneBuf, upd_self, upd_ne htu, fresh_buf_ne htu] using this
      have hm2 : m2 = B.ms := mem_ext hp2.regions fun a => hp2.outside a (writeSet_of_nil hW a)
      subst hm2
      right
      exact ⟨{ B with th := setTh B.th t { rt with st := .run st' }, ms := B.ms }, n,
        MtStep.user (C := B) hl ht2' hr2 hs2' rfl, hthB, hs, h1,
        fresh_ext hthc rfl hbuf rfl rfl rfl rfl⟩
  | @lib t rt st st' m2 g' hl ht2 hr2 hy hs2 =>
    exact (noAll (hne hy) ht2 hr2 hs2 fun _ => trivial).elim
  | @base t rt st nr args k ch ret m' g' hl ht2 hr2 hy hs2 hn hbs =>
    refine (noAll (hne hy) ht2 hr2 hs2 fun a => ?_).elim
    simp only [threadNr, not_or] at hn
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hn
    simp [UOut.Writes, h1, h2, h3, h4, h5, h6]
  | @prim t rt st p args k sp ret sh2 hl ht2 hr2 hy hs2 hp hpre hpost =>
    have htu := hne hy
    have ht2' : B.th t = some rt := by rwa [fresh_th_ne htu] at ht2
    have hs2' : U.step t st B.ms B.g (.prim p args k) := by rwa [fresh_view_ne htu] at hs2
    obtain ⟨hr1, ho1⟩ := (hF p sp hp).1.1 t args _ ret sh2 hpost
    have hg := hG p sp hp t args _ ret sh2 hpost
    obtain ⟨n', hn', hw'⟩ := keep_offer hE hs h1 (m' := sh2.mem) (agree_of_out hr1 ho1
      fun a ha => noW htu ht2 hr2 hs2 a (by
        show (match P p with | some sp => sp.fp 0 args a | none => True)
        rw [hp]; exact ((hF p sp hp).2 t args a).1 ha))
    have hst := MtStep.prim (P := P) (base := base) (C := B) hl ht2' hr2 trivial hs2' hp hpre hpost
    right
    refine ⟨_, n', hst,
      by show setTh B.th t _ u = _; rw [setTh_ne (Ne.symm htu), ht], by rw [show sh2.g = B.g from hg]; exact hn',
      hw', fresh_ext (setTh_swap htu _ _) rfl hbuf rfl rfl rfl rfl⟩
  | @gettid t rt st args k ch hl ht2 hr2 hy hs2 =>
    have htu := hne hy
    right
    exact ⟨_, n, MtStep.gettid (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2 trivial
      (by rwa [fresh_view_ne htu] at hs2), by show setTh B.th t _ u = _; rw [setTh_ne (Ne.symm htu), ht],
      hs, h1, fresh_ext (setTh_swap htu _ _) rfl hbuf rfl rfl rfl rfl⟩
  | @setTid t rt st a args k ch hl ht2 hr2 hy hs2 =>
    have htu := hne hy
    right
    exact ⟨_, n, MtStep.setTid (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2 trivial
      (by rwa [fresh_view_ne htu] at hs2), by show setTh B.th t _ u = _; rw [setTh_ne (Ne.symm htu), ht],
      hs, h1, fresh_ext (setTh_swap htu _ _) rfl hbuf rfl rfl rfl rfl⟩
  | @futexBlock t rt st a op v args k ch hl ht2 hr2 hy hs2 hop hal hw =>
    have htu := hne hy
    right
    exact ⟨_, n, MtStep.futexBlock (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2 trivial
      (by rwa [fresh_view_ne htu] at hs2) hop hal hw,
      by show setTh B.th t _ u = _; rw [setTh_ne (Ne.symm htu), ht],
      hs, h1, fresh_ext (setTh_swap htu _ _) rfl hbuf rfl rfl rfl rfl⟩
  | @futexAgain t rt st a op v args k ch w hl ht2 hr2 hy hs2 hop hal hw hne' =>
    have htu := hne hy
    right
    exact ⟨_, n, MtStep.futexAgain (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2 trivial
      (by rwa [fresh_view_ne htu] at hs2) hop hal hw hne',
      by show setTh B.th t _ u = _; rw [setTh_ne (Ne.symm htu), ht],
      hs, h1, fresh_ext (setTh_swap htu _ _) rfl hbuf rfl rfl rfl rfl⟩
  | @futexWake t rt st a op v args k ch ws hl ht2 hr2 hy hs2 hop hal hws =>
    have htu := hne hy
    have hu : u ∉ ws := wakes_ne hrun hws
    right
    refine ⟨_, n, MtStep.futexWake (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2 trivial
      (by rwa [fresh_view_ne htu] at hs2) hop hal (wakes_setTh hu _ hws),
      by show setTh (wakeAll B.th ws) t _ u = _; rw [setTh_ne (Ne.symm htu), wakeAll_run hrunB, ht],
      hs, h1, fresh_ext ?_ rfl hbuf rfl rfl rfl rfl⟩
    show setTh (wakeAll (setTh B.th u _) ws) t _ = _
    rw [wakeAll_setTh hu, setTh_swap htu]
  | @spurious t rt a k hl ht2 hr2 =>
    have htu : t ≠ u := fun h => by
      subst h; rw [fresh_th_self] at ht2; cases ht2; cases hr2
    right
    exact ⟨_, n, MtStep.spurious (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2,
      by show setTh B.th t _ u = _; rw [setTh_ne (Ne.symm htu), ht],
      hs, h1, fresh_ext (setTh_swap htu _ _) rfl hbuf rfl rfl rfl rfl⟩
  | @clone t rt st fl sp ptid ctid tls args k ch t' m' hl ht2 hr2 hy hs2 hf hfresh h0 hmax hpt =>
    have htu := hne hy
    have ht'u : t' ≠ u := fun h => by subst h; rw [fresh_th_self] at hfresh; cases hfresh
    obtain ⟨hreg, hout⟩ := writeBytes_out hpt
    obtain ⟨n', hn', hw'⟩ := keep_offer hE hs h1 (m' := m') (agree_of_out hreg hout
      fun a ha => noW htu ht2 hr2 hs2 a (writes_clone ⟨ha.1, by rw [le_length] at ha; exact ha.2⟩))
    right
    refine ⟨_, n', MtStep.clone (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2 trivial
      (by rwa [fresh_view_ne htu] at hs2) hf (by rwa [fresh_th_ne ht'u] at hfresh) h0 hmax hpt,
      by show setTh (setTh B.th t _) t' _ u = _; rw [setTh_ne (Ne.symm ht'u), setTh_ne (Ne.symm htu), ht],
      hn', hw', fresh_ext ?_ rfl hbuf rfl rfl rfl rfl⟩
    show setTh (setTh (setTh B.th u _) t _) t' _ = _
    rw [setTh_swap htu, setTh_swap ht'u]
  | @exitClear t rt st code args k ch a ws m' hl ht2 hr2 hy hs2 hct hmap hlive hws =>
    have htu := hne hy
    have hX : setTh (freshCfg B u r s' [e]).th t { rt with st := .exited } =
        setTh (setTh B.th t { rt with st := .exited }) u { r with st := .run s' } := setTh_swap htu _ _
    have hrun' : Run (setTh B.th t { rt with st := .exited }) u := run_setTh_ne (Ne.symm htu) hrunB
    have hu : u ∉ ws := wakes_ne (run_setTh_ne (Ne.symm htu) hrun) hws
    obtain ⟨hreg, hout⟩ := writeBytes_out hmap
    obtain ⟨n', hn', hw'⟩ := keep_offer hE hs h1 (m' := m') (agree_of_out hreg hout
      fun x hx => noW htu ht2 hr2 hs2 x (writes_exit hct ⟨hx.1, by rw [le_length] at hx; exact hx.2⟩))
    right
    refine ⟨_, n', MtStep.exitClear (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2 trivial
      (by rwa [fresh_view_ne htu] at hs2) hct hmap ⟨u, liveT_of_run hrun'⟩
      (wakes_setTh hu _ (hX ▸ hws)),
      by show wakeAll _ ws u = _; rw [wakeAll_run hrun', setTh_ne (Ne.symm htu), ht],
      hn', hw', fresh_ext ?_ rfl hbuf rfl rfl rfl rfl⟩
    show wakeAll (setTh (freshCfg B u r s' [e]).th t _) ws = _
    rw [hX, wakeAll_setTh hu]
  | @exitPlain t rt st code args k ch hl ht2 hr2 hy hs2 hnc =>
    have htu := hne hy
    have hrun' : Run (setTh B.th t { rt with st := .exited }) u := run_setTh_ne (Ne.symm htu) hrunB
    have hrunc : Run (setTh (freshCfg B u r s' [e]).th t { rt with st := .exited }) u :=
      run_setTh_ne (Ne.symm htu) hrun
    right
    refine ⟨_, n, MtStep.exitPlain (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2 trivial
      (by rwa [fresh_view_ne htu] at hs2)
      (fun a hc hw _ => hnc a hc hw ⟨u, liveT_of_run hrunc⟩),
      by show setTh B.th t _ u = _; rw [setTh_ne (Ne.symm htu), ht],
      hs, h1, fresh_ext (setTh_swap htu _ _) rfl hbuf rfl rfl rfl ?_⟩
    show lastExit _ _ = lastExit _ _
    rw [lastExit_run hrunc, lastExit_run hrun']
  | @exitGroup t rt st code args k ch hl ht2 hr2 hy hs2 =>
    have htu := hne hy
    right
    exact ⟨_, n, MtStep.exitGroup (C := B) hl (by rwa [fresh_th_ne htu] at ht2) hr2 trivial
      (by rwa [fresh_view_ne htu] at hs2), ht, hs, h1, fresh_ext rfl rfl hbuf rfl rfl rfl rfl⟩
  | @flush ms' hf =>
    exact (oneBuf_no_flush rfl hf hbuf).elim

end

/-! ## The window -/

section
variable {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {C0 A : MtCfg U.St γ sc.S} {u : Nat}
  {r : TRec U.St} {s s' : U.St} {es : List Event} {m : Memory} {e : BufEntry}

/-- **The lagging SC witness of a window**: every configuration of the window lags an
SC-reachable `B` by `u`'s one step, which is still offered at `B` with the same entry. -/
theorem one_lag (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (h1 : writesOf es m = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a) {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c) :
    ∃ B n, MtReach U sc P base C0 B ∧ MtReach U sc P base A B ∧ B.th u = some r ∧
      U.step u s B.ms B.g (.step s' (some es) n) ∧ writesOf es n = [e] ∧
        c = freshCfg B u r s' [e] := by
  induction h with
  | refl => exact ⟨A, m, hA, .refl, ht, hs, h1, rfl⟩
  | tail _ hst ih =>
    obtain ⟨B, n, hB, hAB, htB, hsB, h1B, rfl⟩ := ih
    rcases lag_step hE hF hG (hRF B hB) htB hr hsB hbar h1B hT hst with heq | ⟨B', n', hBB, htB', hsB', h1B', heq⟩
    · exact ⟨B, n, hB, hAB, htB, hsB, h1B, heq⟩
    · exact ⟨B', n', hB.tail hBB, hAB.tail hBB, htB', hsB', h1B', heq⟩

/-- **No hit in a window**: by `race_of_fresh_hit` at the lagging witness. -/
theorem one_noHit (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (h1 : writesOf es m = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a) {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c) :
    ¬ Hit U P c u e := by
  obtain ⟨B, n, hB, -, htB, hsB, h1B, rfl⟩ := one_lag hE hF hG hRF hA ht hr hs hbar h1 hT h
  intro hh
  exact hRF B hB (race_of_fresh_hit htB hr hsB hbar (by rw [h1B]; exact List.mem_singleton_self e)
    (by rw [h1B]; exact hh))

/-- The window's steps are `Movable`: no hit, and no flush. -/
theorem one_movable (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (h1 : writesOf es m = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a) {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c) :
    Relation.ReflTransGen (Movable U P base u e) (freshCfg A u r s' [e]) c := by
  induction h with
  | refl => exact .refl
  | @tail c1 c2 h12 hst ih =>
    refine ih.tail ⟨hst.1, one_noHit hE hF hG hRF hA ht hr hs hbar h1 hT h12, ?_⟩
    intro ms' hf heq
    obtain ⟨B, n, -, -, -, -, -, rfl⟩ := one_lag hE hF hG hRF hA ht hr hs hbar h1 hT h12
    exact (oneBuf_no_flush rfl hf (by rw [← hst.2.1, heq])).elim

/-- **The drained endpoint of a window is SC-reachable**, if the process is still live when the
entry is flushed. -/
theorem one_sc (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (h1 : writesOf es m = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a) {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c)
    (hl : c.Live U) :
    MtStep U tso P base c (flushCfg c u e []) ∧ (flushCfg c u e []).Drained ∧
      MtReach U sc P base C0 (flushCfg c u e []).ofTso := by
  obtain ⟨B, n, hB, -, htB, hsB, h1B, rfl⟩ := one_lag hE hF hG hRF hA ht hr hs hbar h1 hT h
  refine ⟨MtStep.flush (silent_flushAt fresh_buf_self), fun t => ?_, ?_⟩
  · show upd (oneBuf u e) u [] t = []
    by_cases htu : t = u
    · subst htu; exact upd_self _ _ _
    · rw [upd_ne htu, oneBuf, upd_ne htu]
  · obtain ⟨hst, heq⟩ := fresh_single_sc (base := base) hE hl htB hr hsB h1B
    rw [h1B] at heq
    rw [heq]
    exact hB.tail hst

/-- **The window, normalized**: the flush of `e` moves to right after `u`'s step
(`reach_flush_comm`), so the run is `u`'s SC step followed by a run from the drained image of its
result. This needs `reach_flush_comm`'s premises `SyncLocal` and `PrimRead` as well. -/
theorem one_normal (hE : EvLocal U) (hS : SyncLocal U P) (hF : PrimFp P) (hR : PrimRead P)
    (hG : PrimGhost P) (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A)
    (hl : A.Live U) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (h1 : writesOf es m = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a) {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c) :
    MtStep U sc P base A { A with th := setTh A.th u { r with st := .run s' }, ms := m } ∧
      MtReach U tso P base
        (MtCfg.toTso { A with th := setTh A.th u { r with st := .run s' }, ms := m })
        (flushCfg c u e []) := by
  obtain ⟨hst, heq⟩ := fresh_single_sc (base := base) hE hl ht hr hs h1
  refine ⟨hst, ?_⟩
  obtain ⟨L', hb', hrun⟩ := reach_flush_comm hE hS hF hR (L := []) fresh_buf_self
    (one_movable hE hF hG hRF hA ht hr hs hbar h1 hT h)
  obtain ⟨B, n, -, -, -, -, -, rfl⟩ := one_lag hE hF hG hRF hA ht hr hs hbar h1 hT h
  rw [fresh_buf_self] at hb'
  cases hb'
  rw [h1] at heq
  rw [← heq]
  exact hrun

end

end Silmaril.Proofs.Process.Mt.Reorder.Single
