module

public import Silmaril.Process.Mt.Drf.Reorder.Defs
public import Silmaril.Proofs.Process.Mt.Drf.Own.Dyn

/-!
# Reordering TSO runs: flushes past steps of other threads (proofs)

The header is `Silmaril/Process/Mt/Drf/Reorder/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Reorder

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own
open Silmaril.Process.Mt.Reorder
open Silmaril.Proofs.Process.Mt.Own
open Silmaril.X86.MemEvent (Event Agree Patched readSet writeSet)

variable {γ : Type}

/-! ## Installing one entry -/

/-- `m` with the entry `e` installed: the shared memory after `e` is flushed. -/
def ins (e : BufEntry) (m : Memory) : Memory := { m with bytes := Memory.install m.bytes e.1 e.2 }

theorem mem_ext {m n : Memory} (hr : m.regions = n.regions)
    (hb : ∀ a : Nat, m.bytes[a]? = n.bytes[a]?) : m = n := by
  cases m; cases n
  simp only at hr
  subst hr
  congr 1
  exact Std.ExtHashMap.ext_getElem? hb

theorem ins_out {e : BufEntry} {m : Memory} {a : Nat} (h : ¬ EntCovers e a) :
    (ins e m).bytes[a]? = m.bytes[a]? := install_out h

theorem ins_on {e : BufEntry} {m n : Memory} {a : Nat} (h : EntCovers e a) :
    (ins e m).bytes[a]? = (ins e n).bytes[a]? := install_congr (.inr h)

theorem agreeOff_ins (e : BufEntry) (m : Memory) : AgreeOff (EntCovers e) m (ins e m) :=
  ⟨rfl, fun _ h => ins_out h⟩

/-- An entry that covers no byte installs nothing. -/
theorem ins_nil {e : BufEntry} (h : ∀ a, ¬ EntCovers e a) (m : Memory) : ins e m = m :=
  mem_ext rfl fun a => ins_out (h a)

/-- **One entry's frame**: a memory with `m'`'s mapping list, `m'`'s bytes off `e`, and the
bytes `e` installs on `e`, is `m'` with `e` installed. -/
theorem ins_frame {e : BufEntry} {m m' n' : Memory} (hr : n'.regions = m'.regions)
    (hon : ∀ a, EntCovers e a → n'.bytes[a]? = (ins e m).bytes[a]?)
    (hoff : ∀ a, ¬ EntCovers e a → n'.bytes[a]? = m'.bytes[a]?) : n' = ins e m' :=
  mem_ext hr fun a => by
    by_cases h : EntCovers e a
    · rw [hon a h]; exact ins_on h
    · rw [hoff a h, ins_out h]

/-- The entries of a step depend only on the bytes of its write set. -/
theorem writesOf_congr {es : List Event} {m n : Memory}
    (h : ∀ a, writeSet es a → n.bytes[a]? = m.bytes[a]?) : writesOf es n = writesOf es m := by
  unfold writesOf
  apply List.filterMap_congr
  intro ev hev
  split
  · rename_i hw
    congr 2
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
      h _ ⟨ev, hev, hw, by omega, by omega⟩]
  · rfl

/-! ## Flushed states -/

section
variable {s : TsoS} {t u : Nat} {e : BufEntry} {L W : List BufEntry} {m : Memory}

theorem flushAt_mem : (flushAt s u e L).mem = ins e s.mem := rfl

theorem agree_flush {R : Nat → Prop} (h : t ≠ u) (hR : ∀ a, R a → ¬ EntCovers e a) :
    Agree R (tso.view s t) (tso.view (flushAt s u e L) t) :=
  ⟨view_flushAt_regions.symm, fun _ ha => (view_flushAt_other (Ne.symm h) (hR _ ha)).symm⟩

theorem view_flushAt_nil (h : t ≠ u) (hn : ∀ a, ¬ EntCovers e a) :
    tso.view (flushAt s u e L) t = tso.view s t := by
  show overlay (ins e s.mem) (upd s.buf u L t) = overlay s.mem (s.buf t)
  rw [upd_ne h, ins_nil hn]

theorem flushAt_put_nil (hn : ∀ a, ¬ EntCovers e a) :
    flushAt { s with mem := m } u e L = { flushAt s u e L with mem := m } := by
  show (⟨ins e m, upd s.buf u L⟩ : TsoS) = ⟨m, upd s.buf u L⟩
  rw [ins_nil hn]

theorem append_flushAt_self :
    flushAt { s with buf := upd s.buf t (s.buf t ++ W) } t e (L ++ W) =
      { flushAt s t e L with buf := upd (flushAt s t e L).buf t ((flushAt s t e L).buf t ++ W) } := by
  simp only [flushAt, TsoS.mk.injEq, true_and, upd_self]
  funext v; simp only [upd]; split <;> rfl

end

/-! ## One step -/

section
variable {U : UIsa γ} {P : PrimTable γ} {base : Base γ}

theorem step_flush_comm (hE : EvLocal U) (hS : SyncLocal U P) (hF : PrimFp P)
    (hR : PrimRead P) {c c' : MtCfg U.St γ tso.S} {u : Nat} {e : BufEntry} {L : List BufEntry}
    (hb : c.ms.buf u = e :: L) (hm : Movable U P base u e c c') :
    ∃ L', c'.ms.buf u = e :: L' ∧
      MtStep U tso P base (flushCfg c u e L) (flushCfg c' u e L') := by
  obtain ⟨hs, hh, hfl⟩ := hm
  have noHit : ∀ {v r s o}, v ≠ u → c.th v = some r → r.st = .run s →
      U.step v s (tso.view c.ms v) c.g o → ∀ a, o.Touches P r a → ¬ EntCovers e a :=
    fun hv ht hr hs' a ha hc => hh ⟨_, _, _, _, hv, ht, hr, hs', a, hc, ha⟩
  have hne : ∀ {t}, c.ms.buf t = [] → t ≠ u := fun hy h => by
    subst h; rw [hb] at hy; cases hy
  have hy' : ∀ {t}, c.ms.buf t = [] → (flushAt c.ms u e L).buf t = [] := fun hy =>
    (flushAt_buf_ne (hne hy)).trans hy
  have sync : ∀ {t r s o}, c.ms.buf t = [] → c.th t = some r → r.st = .run s →
      U.step t s (tso.view c.ms t) c.g o → o.Call →
        U.step t s (tso.view (flushAt c.ms u e L) t) c.g o := fun hy ht hr hs' hc =>
    hS _ _ _ _ _ _ hs' hc _ (agree_flush (hne hy) (noHit (hne hy) ht hr hs'))
  cases hs with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    obtain ⟨hreg, hm⟩ := hm
    by_cases htu : t = u
    · subst htu
      rcases es with _ | es
      · exact absurd (hb.symm.trans hm.1) (List.cons_ne_nil _ _)
      by_cases hbar : barrier es = true
      · simp only [hbar, ↓reduceIte] at hm
        exact absurd (hb.symm.trans hm.1) (List.cons_ne_nil _ _)
      have hbar' : barrier es = false := by simpa using hbar
      simp only [hbar', Bool.false_eq_true, ↓reduceIte] at hm
      subst hm
      refine ⟨L ++ writesOf es m, by show upd c.ms.buf t _ t = _; rw [upd_self, hb]; rfl, ?_⟩
      have hv : tso.view (flushAt c.ms t e L) t = tso.view c.ms t :=
        view_flushAt_self (s := c.ms) hb
      have he : flushAt { c.ms with buf := upd c.ms.buf t (c.ms.buf t ++ writesOf es m) } t e
          (L ++ writesOf es m) = { flushAt c.ms t e L with
            buf := upd (flushAt c.ms t e L).buf t ((flushAt c.ms t e L).buf t ++ writesOf es m) } :=
        append_flushAt_self (s := c.ms)
      exact MtStep.user (U := U) (M := tso) (P := P) (base := base) (C := flushCfg c t e L)
        (t := t) (r := r) (s := s) (s' := s') (es := some es) (m := m) hl ht hr (hv ▸ hs)
        ⟨hreg, by simp only [hbar', Bool.false_eq_true, ↓reduceIte]; exact he⟩
    · rcases es with _ | es
      · obtain ⟨hy, rfl⟩ := hm
        have hn := fun a => noHit htu ht hr hs a (.inl trivial)
        have hv : tso.view (flushAt c.ms u e L) t = tso.view c.ms t :=
          view_flushAt_nil (s := c.ms) htu hn
        have he : flushAt { c.ms with mem := m } u e L = { flushAt c.ms u e L with mem := m } :=
          flushAt_put_nil (s := c.ms) hn
        exact ⟨L, hb, MtStep.user (U := U) (M := tso) (P := P) (base := base)
          (C := flushCfg c u e L) (t := t) (r := r) (s := s) (s' := s') (es := none) (m := m)
          hl ht hr (hv ▸ hs) ⟨hreg, hy' hy, he⟩⟩
      have hT := noHit htu ht hr hs
      obtain ⟨n', hs', hp⟩ := hE t s _ c.g s' es m hs _
        (agree_flush (s := c.ms) (L := L) htu fun a ha => hT a (.inr ha))
      have hwr : ∀ a, writeSet es a → ¬ EntCovers e a := fun a ha => hT a (.inl ha)
      have hreg' : n'.regions = (flushAt c.ms u e L).mem.regions :=
        hp.regions'.trans (overlay_regions _ _)
      by_cases hbar : barrier es = true
      · simp only [hbar, ↓reduceIte] at hm
        obtain ⟨hy, rfl⟩ := hm
        have hv1 : tso.view (flushAt c.ms u e L) t = ins e c.ms.mem :=
          view_synced (s := flushAt c.ms u e L) (hy' hy)
        have ho : ∀ a, ¬ EntCovers e a →
            (tso.view (flushAt c.ms u e L) t).bytes[a]? = (tso.view c.ms t).bytes[a]? :=
          fun a ha => view_flushAt_other (s := c.ms) (L := L) (Ne.symm htu) ha
        have hn' : n' = ins e m := by
          refine ins_frame (m := c.ms.mem) (hp.regions'.trans
            ((view_flushAt_regions (s := c.ms) (L := L)).trans hp.regions.symm))
            (fun a ha => ?_) (fun a ha => ?_)
          · rw [hp.outside' a (fun hw => hwr a hw ha), hv1]
          · by_cases hw : writeSet es a
            · exact hp.inside a hw
            · rw [hp.outside' a hw, ho a ha, hp.outside a hw]
        subst hn'
        exact ⟨L, hb, MtStep.user (U := U) (M := tso) (P := P) (base := base)
          (C := flushCfg c u e L) (t := t) (r := r) (s := s) (s' := s') (es := some es)
          (m := ins e m) hl ht hr hs'
          (ms' := flushAt { c.ms with mem := m } u e L)
          ⟨hreg', by simp only [hbar, ↓reduceIte]; exact ⟨hy' hy, rfl⟩⟩⟩
      · have hbar' : barrier es = false := by simpa using hbar
        simp only [hbar', Bool.false_eq_true, ↓reduceIte] at hm
        subst hm
        have hw : writesOf es n' = writesOf es m := writesOf_congr fun a ha => hp.inside a ha
        have he : flushAt { c.ms with buf := upd c.ms.buf t (c.ms.buf t ++ writesOf es m) } u e L =
            { flushAt c.ms u e L with
              buf := upd (flushAt c.ms u e L).buf t ((flushAt c.ms u e L).buf t ++ writesOf es m) } :=
          append_flushAt_comm (s := c.ms) htu
        refine ⟨L, by show upd c.ms.buf t _ u = _; rw [upd_ne (Ne.symm htu)]; exact hb, ?_⟩
        exact MtStep.user (U := U) (M := tso) (P := P) (base := base) (C := flushCfg c u e L)
          (t := t) (r := r) (s := s) (s' := s') (es := some es) (m := n') hl ht hr hs'
          ⟨hreg', by simp only [hbar', Bool.false_eq_true, ↓reduceIte]; rw [hw]; exact he⟩
  | @lib t r s s' m g' hl ht hr hy hs =>
    have htu := hne hy
    have hn := fun a => noHit htu ht hr hs a (.inl trivial)
    have hv : tso.view (flushAt c.ms u e L) t = tso.view c.ms t :=
      view_flushAt_nil (s := c.ms) htu hn
    have he : flushAt (tso.put c.ms m) u e L = tso.put (flushAt c.ms u e L) m :=
      flushAt_put_nil (s := c.ms) hn
    refine ⟨L, hb, ?_⟩
    show MtStep U tso P base (flushCfg c u e L)
      { c with th := _, ms := flushAt (tso.put c.ms m) u e L, g := g' }
    rw [he]
    exact MtStep.lib (U := U) (M := tso) (P := P) (base := base) (C := flushCfg c u e L)
      (t := t) (r := r) (s := s) (s' := s') (m := m) (g' := g') hl ht hr (hy' hy) (hv ▸ hs)
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    have htu := hne hy
    have hT := noHit htu ht hr hs
    have hfp : ∀ a, sp.fp t args a → ¬ EntCovers e a := fun a ha => hT a (.inl (by
      show (match P p with | some sp => sp.fp 0 args a | none => True)
      rw [hp]; exact ((hF p sp hp).2 t args a).1 ha))
    let sh' : Sh γ := ⟨ins e c.ms.mem, c.ps, c.g, c.mt⟩
    have hag : ∀ a, sp.fp t args a → sh'.mem.bytes[a]? = (c.sh tso).mem.bytes[a]? :=
      fun a ha => ins_out (hfp a ha)
    have hpre' : sp.pre t args sh' :=
      ((hF p sp hp).1.2 t args (c.sh tso) sh' rfl rfl rfl rfl hag).1 hpre
    obtain ⟨sh2', hpost', hps, hg, hfb⟩ :=
      hR p sp hp t args (c.sh tso) sh' ret sh2 rfl rfl rfl rfl hag hpost
    obtain ⟨hr1, ho1⟩ := (hF p sp hp).1.1 t args _ ret sh2 hpost
    obtain ⟨hr2, ho2⟩ := (hF p sp hp).1.1 t args _ ret sh2' hpost'
    have hmem : sh2'.mem = ins e sh2.mem := by
      refine ins_frame (m := c.ms.mem) (hr2.trans hr1.symm) (fun a ha => ?_) (fun a ha => ?_)
      · exact ho2 a (fun hf => hfp a hf ha)
      · by_cases hf : sp.fp t args a
        · exact hfb a hf
        · rw [ho2 a hf, ho1 a hf]; exact ins_out ha
    refine ⟨L, hb, ?_⟩
    have := MtStep.prim (U := U) (M := tso) (P := P) (base := base) (C := flushCfg c u e L)
      (sh2 := sh2') hl ht hr (hy' hy) (sync hy ht hr hs trivial) hp hpre' hpost'
    rw [hps, hg, hmem] at this
    exact this
  | gettid hl ht hr hy hs =>
    exact ⟨L, hb, MtStep.gettid (C := flushCfg c u e L) hl ht hr (hy' hy) (sync hy ht hr hs trivial)⟩
  | setTid hl ht hr hy hs =>
    exact ⟨L, hb, MtStep.setTid (C := flushCfg c u e L) hl ht hr (hy' hy) (sync hy ht hr hs trivial)⟩
  | futexBlock hl ht hr hy hs hop hal hw =>
    refine ⟨L, hb, MtStep.futexBlock (C := flushCfg c u e L) hl ht hr (hy' hy)
      (sync hy ht hr hs trivial) hop hal ((readBytes_agree (agreeOff_ins e c.ms.mem)
        fun i hi => noHit (hne hy) ht hr hs _ (touches_futex (word4_add _ i hi))).trans hw)⟩
  | futexAgain hl ht hr hy hs hop hal hw hne' =>
    refine ⟨L, hb, MtStep.futexAgain (C := flushCfg c u e L) hl ht hr (hy' hy)
      (sync hy ht hr hs trivial) hop hal ((readBytes_agree (agreeOff_ins e c.ms.mem)
        fun i hi => noHit (hne hy) ht hr hs _ (touches_futex (word4_add _ i hi))).trans hw) hne'⟩
  | futexWake hl ht hr hy hs hop hal hws =>
    exact ⟨L, hb, MtStep.futexWake (C := flushCfg c u e L) hl ht hr (hy' hy)
      (sync hy ht hr hs trivial) hop hal hws⟩
  | spurious hl ht hr =>
    exact ⟨L, hb, MtStep.spurious (C := flushCfg c u e L) hl ht hr⟩
  | @clone t r s fl sp ptid ctid tls args k ch t' m' hl ht hr hy hs hf hfresh h0 hmax hpt =>
    obtain ⟨n', hpt', hfr⟩ := writeBytes_frame (agreeOff_ins e c.ms.mem) (fun i hi =>
      noHit (hne hy) ht hr hs _ (touches_clone (word4_add _ i (by rwa [le_length] at hi)))) hpt
    have hn' : n' = ins e m' := ins_frame (m := c.ms.mem) hfr.1.1 hfr.2.1 hfr.1.2
    refine ⟨L, hb, ?_⟩
    have := MtStep.clone (P := P) (base := base) (C := flushCfg c u e L) hl ht hr (hy' hy) (sync hy ht hr hs trivial) hf
      hfresh h0 hmax hpt'
    rw [hn'] at this
    exact this
  | @exitClear t r s code args k ch a ws m' hl ht hr hy hs hct hmap hlive hws =>
    obtain ⟨n', hmap', hfr⟩ := writeBytes_frame (agreeOff_ins e c.ms.mem) (fun i hi =>
      noHit (hne hy) ht hr hs _ (touches_exit hct (word4_add _ i (by rwa [le_length] at hi))))
      hmap
    have hn' : n' = ins e m' := ins_frame (m := c.ms.mem) hfr.1.1 hfr.2.1 hfr.1.2
    refine ⟨L, hb, ?_⟩
    have := MtStep.exitClear (P := P) (base := base) (C := flushCfg c u e L) hl ht hr (hy' hy)
      (sync hy ht hr hs trivial) hct hmap' hlive hws
    rw [hn'] at this
    exact this
  | exitPlain hl ht hr hy hs hnc =>
    refine ⟨L, hb, MtStep.exitPlain (C := flushCfg c u e L) hl ht hr (hy' hy)
      (sync hy ht hr hs trivial) fun a hc hw => hnc a hc ?_⟩
    have := writeBytes_isSome (agreeOff_ins e c.ms.mem) a (le 4 0)
    show (c.ms.mem.writeBytes a (le 4 0)).isSome = true
    rw [← this]; exact hw
  | exitGroup hl ht hr hy hs =>
    exact ⟨L, hb, MtStep.exitGroup (C := flushCfg c u e L) hl ht hr (hy' hy)
      (sync hy ht hr hs trivial)⟩
  | @base t r s nr args k ch ret m' g' hl ht hr hy hs hn hbs =>
    have htu := hne hy
    have hn' : ∀ a, ¬ EntCovers e a := fun a => noHit htu ht hr hs a (.inl (by
      simp only [threadNr, not_or] at hn
      obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hn
      simp [UOut.Writes, h1, h2, h3, h4, h5, h6]))
    have hv : tso.view (flushAt c.ms u e L) t = tso.view c.ms t :=
      view_flushAt_nil (s := c.ms) htu hn'
    have he : flushAt (tso.put c.ms m') u e L = tso.put (flushAt c.ms u e L) m' :=
      flushAt_put_nil (s := c.ms) hn'
    have hbs' : base nr t args (ins e c.ms.mem) c.g ret m' g' := by rw [ins_nil hn']; exact hbs
    refine ⟨L, hb, ?_⟩
    show MtStep U tso P base (flushCfg c u e L)
      { c with th := _, ms := flushAt (tso.put c.ms m') u e L, g := g' }
    rw [he]
    exact MtStep.base (U := U) (M := tso) (P := P) (base := base) (C := flushCfg c u e L)
      (t := t) (r := r) (s := s) (nr := nr) (args := args) (k := k) (ch := ch) (ret := ret)
      (m' := m') (g' := g') hl ht hr (hy' hy) (hv ▸ hs) hn hbs'
  | @flush ms' hf =>
    obtain ⟨w, e', L', hw, hbw, rfl, hd⟩ := hfl ms' hf rfl
    refine ⟨L, (flushAt_buf_ne (s := c.ms) (Ne.symm hw)).trans hb, ?_⟩
    have h1 := silent_flushAt (s := flushAt c.ms u e L) (t := w) (e := e') (L := L')
      ((flushAt_buf_ne (s := c.ms) hw).trans hbw)
    have h2 : flushAt (flushAt c.ms u e L) w e' L' = flushAt (flushAt c.ms w e' L') u e L :=
      flushAt_comm (s := c.ms) (Ne.symm hw) hd
    rw [h2] at h1
    exact MtStep.flush (U := U) (P := P) (base := base) (C := flushCfg c u e L) h1

end

/-! ## Runs -/

section
variable {U : UIsa γ} {P : PrimTable γ} {base : Base γ}

theorem reach_flush_comm (hE : EvLocal U) (hS : SyncLocal U P) (hF : PrimFp P)
    (hR : PrimRead P) {c d : MtCfg U.St γ tso.S} {u : Nat} {e : BufEntry} {L : List BufEntry}
    (hb : c.ms.buf u = e :: L) (h : Relation.ReflTransGen (Movable U P base u e) c d) :
    ∃ L', d.ms.buf u = e :: L' ∧
      MtReach U tso P base (flushCfg c u e L) (flushCfg d u e L') := by
  induction h with
  | refl => exact ⟨L, hb, .refl⟩
  | tail _ hm ih =>
    obtain ⟨L1, hb1, hr⟩ := ih
    obtain ⟨L2, hb2, hs⟩ := step_flush_comm hE hS hF hR hb1 hm
    exact ⟨L2, hb2, hr.tail hs⟩

/-! ## A fresh step from an SC configuration -/

section
variable {A : MtCfg U.St γ sc.S} {u : Nat} {r : TRec U.St} {s s' : U.St} {es : List Event}
  {m : Memory}

theorem fresh_buf : (freshCfg A u r s' (writesOf es m)).ms.buf u = writesOf es m :=
  upd_self (fun _ : Nat => ([] : List BufEntry)) u (writesOf es m)

/-- The fresh configuration is a TSO step from `A`'s image. -/
theorem fresh_step (hE : EvLocal U) (hl : A.Live U) (ht : A.th u = some r) (hr : r.st = .run s)
    (hs : U.step u s A.ms A.g (.step s' (some es) m)) (hbar : barrier es = false) :
    MtStep U tso P base A.toTso (freshCfg A u r s' (writesOf es m)) := by
  obtain ⟨_, -, hp⟩ := hE u s A.ms A.g s' es m hs A.ms ⟨rfl, fun _ _ => rfl⟩
  exact MtStep.user (U := U) (M := tso) (P := P) (base := base) (C := A.toTso) (t := u) (r := r)
    (s := s) (s' := s') (es := some es) (m := m) hl ht hr hs
    ⟨hp.regions, by simp only [hbar, Bool.false_eq_true, ↓reduceIte]; rfl⟩

/-- **A hit right after a fresh step is an SC race** at the configuration the step was taken
from: the other thread's view and record are those of `A`, and the step writes the hit byte. -/
theorem race_of_fresh_hit (ht : A.th u = some r) (hr : r.st = .run s)
    (hs : U.step u s A.ms A.g (.step s' (some es) m)) (hbar : barrier es = false)
    {e : BufEntry} (he : e ∈ writesOf es m)
    (hh : Hit U P (freshCfg A u r s' (writesOf es m)) u e) : Race U P A := by
  obtain ⟨v, r', s'', o, hv, htv, hrv, hsv, a, hc, ho⟩ := hh
  have hview : tso.view (freshCfg A u r s' (writesOf es m)).ms v = A.ms := by
    show overlay A.ms (upd (fun _ => []) u (writesOf es m) v) = A.ms
    rw [upd_ne hv]; rfl
  rw [hview] at hsv
  exact ⟨u, v, r, r', s, s'', _, o, Ne.symm hv, ht, hr, (setTh_ne hv).symm.trans htv, hrv, hs,
    hsv, .inl hbar, a, .inl ⟨inBuf_writesOf ⟨e, he, hc⟩, ho⟩⟩

/-- **The first flush of a fresh step moves before the next step**, in a race-free process:
the entries were buffered by `u` from an SC-reachable `A`, and any non-flush step from there
commutes with flushing the first one. -/
theorem fresh_flush_comm (hE : EvLocal U) (hS : SyncLocal U P) (hF : PrimFp P)
    (hR : PrimRead P) {C0 : MtCfg U.St γ sc.S} (hRF : RaceFree U P base C0)
    (hA : MtReach U sc P base C0 A) (ht : A.th u = some r) (hr : r.st = .run s)
    (hs : U.step u s A.ms A.g (.step s' (some es) m)) (hbar : barrier es = false)
    {e : BufEntry} {W : List BufEntry} (hW : writesOf es m = e :: W)
    {c₂ : MtCfg U.St γ tso.S} (h2 : MtStep U tso P base (freshCfg A u r s' (writesOf es m)) c₂)
    (hnf : ¬ IsFlush (freshCfg A u r s' (writesOf es m)) c₂) :
    ∃ L', c₂.ms.buf u = e :: L' ∧
      MtStep U tso P base (flushCfg (freshCfg A u r s' (writesOf es m)) u e W)
        (flushCfg c₂ u e L') :=
  step_flush_comm hE hS hF hR (fresh_buf.trans hW)
    ⟨h2, fun hh => hRF A hA (race_of_fresh_hit ht hr hs hbar (hW ▸ List.mem_cons_self ..) hh),
      fun ms' hf heq => absurd ⟨ms', hf, heq⟩ hnf⟩

/-- A step with a single store event, flushed: its entry installed on the memory it read is the
memory it wrote. -/
theorem ins_single (hp : Patched (writeSet es) A.ms m A.ms m) {e : BufEntry}
    (h1 : writesOf es m = [e]) : ins e A.ms = m := by
  have hmem : e ∈ writesOf es m := by rw [h1]; exact List.mem_singleton_self e
  simp only [writesOf, List.mem_filterMap] at hmem
  obtain ⟨ev, hev, hx⟩ := hmem
  split at hx
  · rename_i hw
    cases hx
    have hW : ∀ a, writeSet es a →
        EntCovers (ev.addr, List.map (fun i => m.bytes.getD (ev.addr + i) 0) (List.range ev.size)) a := by
      rintro a ⟨ev', hev', hw', hc'⟩
      have : (ev'.addr, List.map (fun i => m.bytes.getD (ev'.addr + i) 0) (List.range ev'.size))
          ∈ writesOf es m := by
        simp only [writesOf, List.mem_filterMap]
        exact ⟨ev', hev', by simp [hw']⟩
      rw [h1, List.mem_singleton] at this
      simp only [Prod.mk.injEq] at this
      obtain ⟨ha, hl⟩ := this
      have hl' := congrArg List.length hl
      simp only [List.length_map, List.length_range] at hl'
      simp only [EntCovers, List.length_map, List.length_range]
      obtain ⟨h1', h2'⟩ := hc'
      omega
    symm
    refine ins_frame (m := A.ms) hp.regions (fun a ha => ?_) (fun a ha => ?_)
    · simp only [EntCovers, List.length_map, List.length_range] at ha
      have hwa : writeSet es a := ⟨ev, hev, hw, ha.1, ha.2⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hp.wrote a hwa).2
      have hg := Memory.install_get A.ms.bytes ev.addr
        (List.map (fun i => m.bytes.getD (ev.addr + i) 0) (List.range ev.size)) (a - ev.addr)
        (by simp only [List.length_map, List.length_range]; omega)
      rw [show ev.addr + (a - ev.addr) = a by omega, Std.ExtHashMap.get?_eq_getElem?] at hg
      show m.bytes[a]? = (Memory.install A.ms.bytes ev.addr _)[a]?
      rw [hg, hx]
      simp only [List.getElem_map, List.getElem_range, Std.ExtHashMap.getD_eq_getD_getElem?,
        show ev.addr + (a - ev.addr) = a by omega, hx, Option.getD_some]
    · exact hp.outside a (fun hw' => ha (hW a hw'))
  · cases hx

/-- **A single-store fresh step, flushed at once, is the SC step**: the TSO configuration
after the step and its one flush is the image of the SC configuration after the step. -/
theorem fresh_single_sc (hE : EvLocal U) (hl : A.Live U) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m)) {e : BufEntry}
    (h1 : writesOf es m = [e]) :
    MtStep U sc P base A { A with th := setTh A.th u { r with st := .run s' }, ms := m } ∧
      flushCfg (freshCfg A u r s' (writesOf es m)) u e [] =
        MtCfg.toTso { A with th := setTh A.th u { r with st := .run s' }, ms := m } := by
  refine ⟨MtStep.user (U := U) (M := sc) (P := P) (base := base) (C := A) (t := u) (r := r)
    (s := s) (s' := s') (es := some es) (m := m) hl ht hr hs rfl, ?_⟩
  obtain ⟨n', hn, hp⟩ := hE u s A.ms A.g s' es m hs A.ms ⟨rfl, fun _ _ => rfl⟩
  have hp' : Patched (writeSet es) A.ms m A.ms m :=
    ⟨hp.regions, hp.regions, fun _ _ => rfl, hp.outside, hp.outside, hp.wrote⟩
  have hm := ins_single hp' h1
  unfold flushCfg freshCfg MtCfg.toTso
  congr 1
  show (⟨ins e A.ms, upd (upd (fun _ => []) u (writesOf es m)) u []⟩ : TsoS) = ⟨m, fun _ => []⟩
  rw [hm]
  congr 1
  funext v
  simp only [upd]
  split <;> rfl

end

end

end Silmaril.Proofs.Process.Mt.Reorder
