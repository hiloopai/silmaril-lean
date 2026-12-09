module

public import Silmaril.Process.Mt.Drf.Own.Dyn.Defs
public import Silmaril.Proofs.Process.Mt.Drf.Own

/-!
# Proofs: backward simulation of the TSO process by SC, dynamically owned fragment

The header is `Silmaril/Process/Mt/Drf/Own/Dyn/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Own

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own

variable {γ : Type}

/-! ## Thread-table frames -/

section
variable {σ : Type}

/-- Thread `u` is running in `th`. -/
def Run (th : Nat → Option (TRec σ)) (u : Nat) : Prop := ∃ r s, th u = some r ∧ r.st = .run s

theorem setTh_ne {th : Nat → Option (TRec σ)} {t u : Nat} {r : TRec σ} (h : u ≠ t) :
    setTh th t r u = th u := upd_ne h

/-- Waking leaves running threads alone. -/
theorem wakeAll_run {th : Nat → Option (TRec σ)} {ws : List Nat} {u : Nat} (h : Run th u) :
    wakeAll th ws u = th u := by
  obtain ⟨r, s, hu, hr⟩ := h
  unfold wakeAll; split
  · rw [hu]; simp [TRec.wake, hr]
  · rfl

theorem run_setTh_ne {th : Nat → Option (TRec σ)} {t u : Nat} {r : TRec σ} (h : u ≠ t)
    (hu : Run th u) : Run (setTh th t r) u := by
  rw [Run, setTh_ne h]; exact hu

theorem inBuf_ne {L : List BufEntry} {a : Nat} (h : InBuf L a) : L ≠ [] := by
  rintro rfl; exact inBuf_nil h

end

/-! ## Re-owning the installed memory -/

theorem absMem_reown {o o' : Owner} {s : TsoS} {n : Memory} (h : AbsMem o s n)
    (ho : ∀ u a, InBuf (s.buf u) a → o' u a) : AbsMem o' s n :=
  ⟨h.regions, ho, h.buf, h.mem⟩

section
variable {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {C0 : MtCfg U.St γ sc.S}
  {own : MtCfg U.St γ sc.S → Owner}

/-- **A synchronising step of `t`** (its buffer drained, buffers unchanged): every buffered
thread is another running thread whose record the step keeps, so it keeps its bytes. -/
theorem fin_sync (H : DDisc U P base C0 own) {A A' : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) (hst : MtStep U sc P base A A') {t : Nat} {s : TsoS}
    {n : Memory} (hRun : ∀ u, s.buf u ≠ [] → Run A.th u) (hy : s.buf t = [])
    (hfr : ∀ u, u ≠ t → Run A.th u → A'.th u = A.th u) (hM : AbsMem (own A) s n) :
    AbsMem (own A') s n ∧ ∀ u, s.buf u ≠ [] → Run A'.th u := by
  have hne : ∀ u, s.buf u ≠ [] → u ≠ t := fun u hu hut => hu (hut ▸ hy)
  refine ⟨absMem_reown hM fun u a hu => ?_, fun u hu => ?_⟩
  · have hb := inBuf_ne hu
    obtain ⟨r, s', hr, hrs⟩ := hRun u hb
    exact H.keep A A' hA hst u r s' hr hrs (hfr u (hne u hb) ⟨r, s', hr, hrs⟩) a (hM.owned u a hu)
  · rw [Run, hfr u (hne u hu) (hRun u hu)]; exact hRun u hu

end

/-! ## Commutation of TSO memory steps -/

section
variable {s : TsoS} {t u w : Nat} {e e' : BufEntry} {L L' W : List BufEntry}

theorem silent_flushAt (h : s.buf t = e :: L) : tso.silent s (flushAt s t e L) := ⟨t, e, L, h, rfl⟩

theorem view_flushAt_self (h : s.buf t = e :: L) : tso.view (flushAt s t e L) t = tso.view s t := by
  show overlay _ (upd s.buf t L t) = overlay s.mem (s.buf t)
  rw [upd_self, h]; rfl

theorem view_flushAt_other (hut : u ≠ t) {a : Nat} (ha : ¬ EntCovers e a) :
    (tso.view (flushAt s u e L) t).bytes[a]? = (tso.view s t).bytes[a]? := by
  show (overlay _ (upd s.buf u L t)).bytes[a]? = (overlay s.mem (s.buf t)).bytes[a]?
  rw [upd_ne (Ne.symm hut)]
  exact overlay_congr (.inl (install_out ha))

theorem view_flushAt_regions : (tso.view (flushAt s u e L) t).regions = (tso.view s t).regions := by
  show (overlay _ _).regions = (overlay _ _).regions
  rw [overlay_regions, overlay_regions]; rfl

theorem flushAt_buf_ne (h : w ≠ u) : (flushAt s u e L).buf w = s.buf w := upd_ne h

theorem upd_comm {α : Type} (f : Nat → α) (h : u ≠ w) (x y : α) :
    upd (upd f u x) w y = upd (upd f w y) u x := by
  funext v; simp only [upd]; split <;> split <;> simp_all

theorem flushAt_comm (h : u ≠ w) (hd : ∀ a, EntCovers e a → ¬ EntCovers e' a) :
    flushAt (flushAt s u e L) w e' L' = flushAt (flushAt s w e' L') u e L := by
  simp only [flushAt, TsoS.mk.injEq]
  refine ⟨?_, upd_comm _ h _ _⟩
  congr 1
  apply Std.ExtHashMap.ext_getElem?
  intro a
  by_cases ha : EntCovers e' a
  · rw [install_congr (b' := s.mem.bytes) (.inr ha), install_out (fun h' => hd a h' ha)]
  · rw [install_out ha, install_congr (b' := s.mem.bytes) (.inl (install_out ha))]

theorem append_flushAt_comm (h : t ≠ u) :
    flushAt { s with buf := upd s.buf t (s.buf t ++ W) } u e L =
      { flushAt s u e L with buf := upd (flushAt s u e L).buf t ((flushAt s u e L).buf t ++ W) } := by
  simp only [flushAt, TsoS.mk.injEq, true_and]
  rw [upd_ne h, upd_comm _ h]

end

/-! ## The backward simulation -/

section
variable {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {C0 : MtCfg U.St γ sc.S}
  {own : MtCfg U.St γ sc.S → Owner}

theorem dabs_init (C : MtCfg U.St γ sc.S) : DAbs own C C.toTso :=
  ⟨abs_init C, fun _ h => absurd rfl h⟩

theorem step_match_dyn (H : DDisc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c c' : MtCfg U.St γ tso.S} (hR : DAbs own A c)
    (hst : MtStep U tso P base c c') :
    ∃ A', DAbs own A' c' ∧ ((IsFlush c c' ∧ A' = A) ∨ MtStep U sc P base A A') := by
  obtain ⟨th, ms, ps, g, mt, st⟩ := c
  obtain ⟨⟨hth, hps, hg, hmt, hst0, hM⟩, hRun⟩ := hR
  simp only at hth hps hg hmt hst0 hM
  subst hth hps hg hmt hst0
  have hRun : ∀ u, ms.buf u ≠ [] → Run A.th u := hRun
  have hV := view_agree (H.disj A hA) hM
  have hS : ∀ t, ms.buf t = [] → AgreeOff (Others (own A) t) A.ms ms.mem := fun t hy => by
    have := hV t; rwa [view_synced hy] at this
  have ctl := fun {t r s} (ht : A.th t = some r) (hr : r.st = .run s) {o : UOut U.St γ}
    (hs : U.step t s (tso.view ms t) A.g o) (hc : UOut.Ctl o) =>
    H.ctl A hA t r s ht hr _ (hV t) o hc hs
  -- Close a synchronising arm: the SC step, the installed memory for `own A`, the frame.
  have fin : ∀ {A' : MtCfg U.St γ sc.S} {s' : TsoS} (t : Nat), MtStep U sc P base A A' →
      s'.buf = ms.buf → ms.buf t = [] → (∀ u, u ≠ t → Run A.th u → A'.th u = A.th u) →
      AbsMem (own A) s' A'.ms → DAbs own A' ⟨A'.th, s', A'.ps, A'.g, A'.mt, A'.status⟩ := by
    intro A' s' t hstep hb hy hfr hM'
    have hRun' : ∀ u, s'.buf u ≠ [] → Run A.th u := by rw [hb]; exact hRun
    have hy' : s'.buf t = [] := by rw [hb]; exact hy
    obtain ⟨hM'', hR''⟩ := fin_sync H hA hstep hRun' hy' hfr hM'
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, hM''⟩, hR''⟩
  cases hst with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    obtain ⟨n', hsA, hfr⟩ := H.step A hA t r s ht hr _ (hV t) s' es m hs
    have hstep : MtStep U sc P base A
        { A with th := setTh A.th t { r with st := .run s' }, ms := n' } :=
      MtStep.user (P := P) (base := base) (C := A) (ms' := n') ⟨hl.1, hl.2⟩ ht hr hsA rfl
    have hfrT : ∀ u, u ≠ t → Run A.th u →
        (setTh A.th t { r with st := .run s' }) u = A.th u := fun u hu _ => setTh_ne hu
    obtain ⟨-, hm⟩ := hm
    rcases es with _ | es
    · obtain ⟨hy, rfl⟩ := hm
      rw [view_synced hy] at hfr
      exact ⟨_, fin t hstep rfl hy hfrT (absMem_put hM hy hfr), .inr hstep⟩
    · by_cases hb : barrier es = true
      · simp only [hb, ↓reduceIte] at hm
        obtain ⟨hy, rfl⟩ := hm
        rw [view_synced hy] at hfr
        exact ⟨_, fin t hstep rfl hy hfrT (absMem_put hM hy hfr), .inr hstep⟩
      · have hb' : barrier es = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ↓reduceIte] at hm
        subst hm
        have hov := (H.plainOk t s _ A.g s' (some es) m hs).2 es rfl hb'
        have hM' := absMem_buf (H.disj A hA) hM hfr hov fun a ha =>
          H.wr A hA t r s ht hr _ (hV t) s' es m hs hb' a (inBuf_writesOf ha)
        refine ⟨{ A with th := setTh A.th t { r with st := .run s' }, ms := n' },
          ⟨⟨rfl, rfl, rfl, rfl, rfl, absMem_reown hM' fun u a hu => ?_⟩, ?_⟩, .inr hstep⟩
        · by_cases hut : u = t
          · subst hut
            exact H.plain A hA u r s ht hr s' es n' hsA hb' a (hM'.owned u a hu)
          · have hu' : InBuf (ms.buf u) a := by
              have := hu; simp only [upd_ne hut] at this; exact this
            obtain ⟨r', s'', hr', hrs⟩ := hRun u (inBuf_ne hu')
            exact H.keep A _ hA hstep u r' s'' hr' hrs (setTh_ne hut) a (hM.owned u a hu')
        · intro u hu
          by_cases hut : u = t
          · subst hut; exact ⟨_, s', upd_self .., rfl⟩
          · have hu' : ms.buf u ≠ [] := by
              have := hu; simp only [upd_ne hut] at this; exact this
            exact run_setTh_ne hut (hRun u hu')
  | @lib t r s s' m g' hl ht hr hy hs =>
    obtain ⟨n', hsA, hfr⟩ := H.lib A hA t r s ht hr _ (hV t) s' m g' hs
    rw [view_synced hy] at hfr
    have hstep := MtStep.lib (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA
    obtain ⟨hM'', hR''⟩ := fin_sync H hA hstep (s := { ms with mem := m }) hRun hy
      (fun u hu _ => setTh_ne hu) (absMem_put hM hy hfr)
    refine ⟨_, ?_, .inr hstep⟩
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, hM''⟩, hR''⟩
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    have hsA := ctl ht hr hs trivial
    have hpreA := (H.pre A hA t p sp hp args ms.mem (hS t hy)).1 hpre
    obtain ⟨sh2', hpostA, hps', hg', hfr⟩ :=
      H.post A hA t p sp hp args ms.mem (hS t hy) ret sh2 hpost
    have hstep := MtStep.prim (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hp hpreA hpostA
    obtain ⟨hM'', hR''⟩ := fin_sync H hA hstep (s := { ms with mem := sh2.mem }) hRun hy
      (fun u hu _ => setTh_ne hu) (absMem_put hM hy hfr)
    refine ⟨_, ?_, .inr hstep⟩
    exact ⟨⟨rfl, hps'.symm, hg'.symm, rfl, rfl, hM''⟩, hR''⟩
  | @gettid t r s args k ch hl ht hr hy hs =>
    have hstep := (MtStep.gettid (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial (ctl ht hr hs trivial))
    exact ⟨_, fin t hstep rfl hy
      (fun u hu _ => setTh_ne hu) hM, .inr hstep⟩
  | @setTid t r s a args k ch hl ht hr hy hs =>
    have hstep := (MtStep.setTid (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial (ctl ht hr hs trivial))
    exact ⟨_, fin t hstep rfl hy
      (fun u hu _ => setTh_ne hu) hM, .inr hstep⟩
  | @futexBlock t r s a op v args k ch hl ht hr hy hs hop hal hw =>
    have hsA := ctl ht hr hs trivial
    have hout : ∀ i < 4, ¬ Others (own A) t (a.toNat + i) := fun i hi =>
      H.kern A hA t r s ht hr _ _ k ch hsA (.inl rfl) _ (touches_futex (word4_add _ i hi))
    have hwA : A.ms.readBytes a.toNat 4 = some (le 4 v) :=
      (readBytes_agree (hS t hy) hout).symm.trans hw
    have hstep := (MtStep.futexBlock (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hop hal hwA)
    exact ⟨_, fin t hstep rfl hy
      (fun u hu _ => setTh_ne hu) hM, .inr hstep⟩
  | @futexAgain t r s a op v args k ch w hl ht hr hy hs hop hal hw hne =>
    have hsA := ctl ht hr hs trivial
    have hout : ∀ i < 4, ¬ Others (own A) t (a.toNat + i) := fun i hi =>
      H.kern A hA t r s ht hr _ _ k ch hsA (.inl rfl) _ (touches_futex (word4_add _ i hi))
    have hwA : A.ms.readBytes a.toNat 4 = some w :=
      (readBytes_agree (hS t hy) hout).symm.trans hw
    have hstep := (MtStep.futexAgain (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hop hal hwA hne)
    exact ⟨_, fin t hstep rfl hy (fun u hu _ => setTh_ne hu) hM, .inr hstep⟩
  | @futexWake t r s a op n args k ch ws hl ht hr hy hs hop hal hws =>
    have hstep := (MtStep.futexWake (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial (ctl ht hr hs trivial) hop
      hal hws)
    exact ⟨_, fin t hstep rfl hy (fun u hu hru => (setTh_ne hu).trans (wakeAll_run hru)) hM, .inr hstep⟩
  | @spurious t r a k hl ht hr =>
    have hy : ms.buf t = [] := by
      by_contra hne
      obtain ⟨r', s', hr', hrs⟩ := hRun t hne
      rw [ht] at hr'; cases hr'; rw [hr] at hrs; cases hrs
    have hstep := MtStep.spurious (U := U) (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr
    exact ⟨_, fin t hstep rfl hy (fun u hu _ => setTh_ne hu) hM, .inr hstep⟩
  | @clone t r s fl sp ptid ctid tls args k ch t' m' hl ht hr hy hs hf hfresh h0 hmax hpt =>
    have hsA := ctl ht hr hs trivial
    have hout : ∀ i < (le 4 (BitVec.ofNat 64 t')).length, ¬ Others (own A) t (ptid.toNat + i) :=
      fun i hi => H.kern A hA t r s ht hr _ _ k ch hsA (.inr (.inl rfl)) _
        (touches_clone (word4_add _ i (by rwa [le_length] at hi)))
    obtain ⟨n', hwA, hfr⟩ := writeBytes_frame (agreeOff_symm (hS t hy)) hout hpt
    have hstep := MtStep.clone (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hf hfresh h0 hmax hwA
    obtain ⟨hM'', hR''⟩ := fin_sync H hA hstep (s := { ms with mem := m' }) hRun hy
      (fun u hu ⟨r', s', hr', _⟩ => by
        have hut' : u ≠ t' := by rintro rfl; rw [hfresh] at hr'; cases hr'
        exact (setTh_ne hut').trans (setTh_ne hu)) (absMem_put hM hy hfr)
    refine ⟨_, ?_, .inr hstep⟩
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, hM''⟩, hR''⟩
  | @exitClear t r s code args k ch a ws m' hl ht hr hy hs hct hmap hlive hws =>
    have hsA := ctl ht hr hs trivial
    have hout : ∀ i < (le 4 (0 : Silmaril.X86.Word)).length, ¬ Others (own A) t (a + i) :=
      fun i hi => H.kern A hA t r s ht hr _ _ k ch hsA (.inr (.inr rfl)) _
        (touches_exit hct (word4_add _ i (by rwa [le_length] at hi)))
    obtain ⟨n', hwA, hfr⟩ := writeBytes_frame (agreeOff_symm (hS t hy)) hout hmap
    have hstep := MtStep.exitClear (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hct hwA hlive hws
    obtain ⟨hM'', hR''⟩ := fin_sync H hA hstep (s := { ms with mem := m' }) hRun hy
      (fun u hu hru => (wakeAll_run (run_setTh_ne hu hru)).trans (setTh_ne hu))
      (absMem_put hM hy hfr)
    refine ⟨_, ?_, .inr hstep⟩
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, hM''⟩, hR''⟩
  | @exitPlain t r s code args k ch hl ht hr hy hs hnc =>
    have hstep := MtStep.exitPlain (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial
      (ctl ht hr hs trivial) fun a hc hw => hnc a hc ((writeBytes_isSome (hS t hy) a _).trans hw)
    exact ⟨_, fin t hstep rfl hy
      (fun u hu _ => setTh_ne hu) hM, .inr hstep⟩
  | @exitGroup t r s code args k ch hl ht hr hy hs =>
    have hstep := (MtStep.exitGroup (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial (ctl ht hr hs trivial))
    exact ⟨_, fin t hstep rfl hy (fun _ _ _ => rfl) hM, .inr hstep⟩
  | @base t r s nr args k ch ret m' g' hl ht hr hy hs hn hb =>
    have hsA := ctl ht hr hs trivial
    obtain ⟨n', hbA, hfr⟩ := H.base A hA t nr args ms.mem (hS t hy) ret m' g' hb
    have hstep := MtStep.base (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hn hbA
    obtain ⟨hM'', hR''⟩ := fin_sync H hA hstep (s := { ms with mem := m' }) hRun hy
      (fun u hu _ => setTh_ne hu) (absMem_put hM hy hfr)
    refine ⟨_, ?_, .inr hstep⟩
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, hM''⟩, hR''⟩
  | @flush ms' hf =>
    refine ⟨A, ⟨⟨rfl, rfl, rfl, rfl, rfl, absMem_flush hM hf⟩, fun u hu => hRun u ?_⟩,
      .inl ⟨⟨ms', hf, rfl⟩, rfl⟩⟩
    obtain ⟨w, e, rest, hb, rfl⟩ := hf
    by_cases huw : u = w
    · subst huw; rw [hb]; exact List.cons_ne_nil _ _
    · have := hu; simp only [upd_ne huw] at this; exact this

theorem reach_match_dyn (H : DDisc U P base C0 own) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) : ∃ A, MtReach U sc P base C0 A ∧ DAbs own A c := by
  induction h with
  | refl => exact ⟨C0, .refl, dabs_init C0⟩
  | tail _ hs ih =>
    obtain ⟨A, hA, hR⟩ := ih
    obtain ⟨A', hR', hm⟩ := step_match_dyn H hA hR hs
    rcases hm with ⟨-, rfl⟩ | hm
    · exact ⟨A', hA, hR'⟩
    · exact ⟨A', hA.tail hm, hR'⟩

theorem fault_match_dyn (H : DDisc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c : MtCfg U.St γ tso.S} (hR : DAbs own A c)
    (hf : SyncFault U P c) : MtFault U sc P A := by
  obtain ⟨th, ms, ps, g, mt, st⟩ := c
  obtain ⟨⟨hth, hps, hg, hmt, hst0, hM⟩, -⟩ := hR
  simp only at hth hps hg hmt hst0 hM
  subst hth hps hg hmt hst0
  obtain ⟨hl, t, r, s, ht, hr, hk⟩ := hf
  have hV := view_agree (H.disj A hA) hM t
  refine ⟨⟨hl.1, hl.2⟩, t, r, s, ht, hr, ?_⟩
  rcases hk with hk | ⟨hy, p, args, k, hk, hpre⟩
  · exact .inl (H.ctl A hA t r s ht hr _ hV .stop trivial hk)
  · refine .inr ⟨p, args, k, H.ctl A hA t r s ht hr _ hV _ trivial hk,
      fun sp hp hpA => hpre sp hp ?_⟩
    rw [view_synced hy] at hV
    exact (H.pre A hA t p sp hp args ms.mem hV).2 hpA

theorem reflects_dyn (H : DDisc U P base C0 own) :
    Reflects (MtStep U sc P base) (MtFault U sc P) (MtStep U tso P base) (SyncFault U P)
      (fun A c => MtReach U sc P base C0 A ∧ DAbs own A c) where
  step := by
    rintro A c c' ⟨hA, hR⟩ hs
    obtain ⟨A', hR', hm⟩ := step_match_dyn H hA hR hs
    rcases hm with ⟨-, rfl⟩ | hm
    · exact ⟨A', .refl, hA, hR'⟩
    · exact ⟨A', .single hm, hA.tail hm, hR'⟩
  fault := fun ⟨hA, hR⟩ hf => fault_match_dyn H hA hR hf

/-- Static ownership is the constant case. -/
theorem disc_dyn {own : Owner} (H : Disc U P base C0 own) : DDisc U P base C0 (fun _ => own) where
  disj _ _ := H.disj
  keep _ _ _ _ _ _ _ _ _ _ _ h := h
  plain _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  plainOk := H.plainOk
  wr := H.wr
  step := H.step
  lib := H.lib
  ctl := H.ctl
  kern := H.kern
  pre := H.pre
  post := H.post
  base := H.base

end

end Silmaril.Proofs.Process.Mt.Own
