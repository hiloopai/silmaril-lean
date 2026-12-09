module

public import Silmaril.Process.Mt.Drf.Own.Defs

/-!
# Proofs: backward simulation of the TSO process by the SC process, privately buffered fragment

The header is `Silmaril/Process/Mt/Drf/Own/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Own

open Silmaril.Process (Memory ByteMemory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own
open Silmaril.X86.MemEvent (Event writeSet)

variable {γ : Type}

/-! ## Thread-indexed updates -/

theorem upd_self {α : Type} (f : Nat → α) (t : Nat) (x : α) : upd f t x t = x := by
  simp [upd]

theorem upd_ne {α : Type} {f : Nat → α} {t u : Nat} {x : α} (h : u ≠ t) : upd f t x u = f u := by
  simp [upd, h]

/-! ## Installing bytes -/

theorem install_out {b : ByteMemory} {base : Nat} {bs : List Silmaril.Process.Byte} {a : Nat}
    (h : ¬ (base ≤ a ∧ a < base + bs.length)) : (Memory.install b base bs)[a]? = b[a]? := by
  have := Memory.install_outside b base bs a (by omega)
  simpa only [Std.ExtHashMap.get?_eq_getElem?] using this

theorem install_congr {b b' : ByteMemory} {base : Nat} {bs : List Silmaril.Process.Byte} {a : Nat}
    (h : b[a]? = b'[a]? ∨ (base ≤ a ∧ a < base + bs.length)) :
    (Memory.install b base bs)[a]? = (Memory.install b' base bs)[a]? := by
  by_cases hin : base ≤ a ∧ a < base + bs.length
  · have h1 := Memory.install_get b base bs (a - base) (by omega)
    have h2 := Memory.install_get b' base bs (a - base) (by omega)
    rw [show base + (a - base) = a by omega] at h1 h2
    simp only [Std.ExtHashMap.get?_eq_getElem?] at h1 h2
    rw [h1, h2]
  · rw [install_out hin, install_out hin]; exact h.resolve_right hin

/-! ## Buffers and overlays -/

theorem inBuf_nil {a : Nat} : ¬ InBuf [] a := fun ⟨_, he, _⟩ => by simp at he

theorem inBuf_cons {e : BufEntry} {L : List BufEntry} {a : Nat} :
    InBuf (e :: L) a ↔ (e.1 ≤ a ∧ a < e.1 + e.2.length) ∨ InBuf L a := by
  constructor
  · rintro ⟨e', he', hc⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact .inl hc
    · exact .inr ⟨e', he', hc⟩
  · rintro (hc | ⟨e', he', hc⟩)
    · exact ⟨e, List.mem_cons_self .., hc⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', hc⟩

theorem inBuf_append {L L' : List BufEntry} {a : Nat} :
    InBuf (L ++ L') a ↔ InBuf L a ∨ InBuf L' a := by
  constructor
  · rintro ⟨e, he, hc⟩
    rcases List.mem_append.1 he with he | he
    · exact .inl ⟨e, he, hc⟩
    · exact .inr ⟨e, he, hc⟩
  · rintro (⟨e, he, hc⟩ | ⟨e, he, hc⟩)
    · exact ⟨e, List.mem_append_left _ he, hc⟩
    · exact ⟨e, List.mem_append_right _ he, hc⟩

theorem inBuf_writesOf {es : List Event} {m : Memory} {a : Nat} (h : InBuf (writesOf es m) a) :
    writeSet es a := by
  obtain ⟨e, he, hc⟩ := h
  simp only [writesOf, List.mem_filterMap] at he
  obtain ⟨ev, hev, hx⟩ := he
  split at hx
  · rename_i hw
    cases hx
    simp only [List.length_map, List.length_range] at hc
    exact ⟨ev, hev, hw, hc⟩
  · cases hx

theorem overlay_cons (m : Memory) (e : BufEntry) (L : List BufEntry) :
    overlay m (e :: L) = overlay { m with bytes := Memory.install m.bytes e.1 e.2 } L := rfl

theorem overlay_append (m : Memory) (L L' : List BufEntry) :
    overlay m (L ++ L') = overlay (overlay m L) L' := by
  simp [overlay, List.foldl_append]

theorem overlay_regions (m : Memory) (L : List BufEntry) : (overlay m L).regions = m.regions := by
  induction L generalizing m with
  | nil => rfl
  | cons e L ih => rw [overlay_cons, ih]

/-- An overlay at a byte depends only on the base memory's value there, unless the overlay
covers the byte. -/
theorem overlay_congr {m m' : Memory} {L : List BufEntry} {a : Nat}
    (h : m.bytes[a]? = m'.bytes[a]? ∨ InBuf L a) :
    (overlay m L).bytes[a]? = (overlay m' L).bytes[a]? := by
  induction L generalizing m m' with
  | nil =>
    rcases h with h | h
    · exact h
    · exact absurd h inBuf_nil
  | cons e L ih =>
    rw [overlay_cons, overlay_cons]
    by_cases hL : InBuf L a
    · exact ih (.inr hL)
    · apply ih
      left
      apply install_congr
      rcases h with h | h
      · exact .inl h
      · rcases inBuf_cons.1 h with hc | hc
        · exact .inr hc
        · exact absurd hc hL

theorem overlay_out {m : Memory} {L : List BufEntry} {a : Nat} (h : ¬ InBuf L a) :
    (overlay m L).bytes[a]? = m.bytes[a]? := by
  induction L generalizing m with
  | nil => rfl
  | cons e L ih =>
    rw [overlay_cons, ih (fun h' => h (inBuf_cons.2 (.inr h')))]
    exact install_out (fun hc => h (inBuf_cons.2 (.inl hc)))

/-! ## Agreement -/

theorem agreeOff_symm {B : Nat → Prop} {m n : Memory} (h : AgreeOff B m n) : AgreeOff B n m :=
  ⟨h.1.symm, fun a ha => (h.2 a ha).symm⟩

theorem checkSpan_agree {B : Nat → Prop} {m n : Memory} (h : AgreeOff B m n)
    (acc : Silmaril.Process.Access) (a len : Nat) :
    n.checkSpan acc a len = m.checkSpan acc a len := by
  unfold Memory.checkSpan Memory.permits; rw [h.1]

theorem readBytes_agree {B : Nat → Prop} {m n : Memory} (h : AgreeOff B m n) {a len : Nat}
    (hout : ∀ i < len, ¬ B (a + i)) : n.readBytes a len = m.readBytes a len := by
  unfold Memory.readBytes Memory.readWith
  rw [checkSpan_agree h, Memory.readBacking_congr (fun i hi => by
    simpa only [Std.ExtHashMap.get?_eq_getElem?] using h.2 _ (hout i hi))]

theorem writeBytes_isSome {B : Nat → Prop} {m n : Memory} (h : AgreeOff B m n) (a : Nat)
    (bs : List Silmaril.Process.Byte) :
    (n.writeBytes a bs).isSome = (m.writeBytes a bs).isSome := by
  unfold Memory.writeBytes; rw [checkSpan_agree h]; split <;> rfl

theorem writeBytes_frame {B : Nat → Prop} {m n m' : Memory} (h : AgreeOff B m n) {a : Nat}
    {bs : List Silmaril.Process.Byte} (hout : ∀ i < bs.length, ¬ B (a + i))
    (hw : m.writeBytes a bs = some m') : ∃ n', n.writeBytes a bs = some n' ∧ MemFrame B m n m' n' := by
  have hrange : ∀ x, B x → ¬ (a ≤ x ∧ x < a + bs.length) := fun x hx hin =>
    hout (x - a) (by omega) (by rw [show a + (x - a) = x by omega]; exact hx)
  unfold Memory.writeBytes at hw ⊢
  rw [checkSpan_agree h]
  split at hw
  · rename_i hc
    cases hw
    refine ⟨{ n with bytes := Memory.install n.bytes a bs }, by simp only [hc, ↓reduceIte], ⟨h.1, fun x hx => install_congr (.inl (h.2 x hx))⟩,
      fun x hx => install_out (hrange x hx), fun x hx => install_out (hrange x hx)⟩
  · cases hw

/-! ## The installed memory -/

section
variable {own : Owner}

theorem absMem_init (m : Memory) : AbsMem own ⟨m, fun _ => []⟩ m where
  regions := rfl
  owned _ _ h := absurd h inBuf_nil
  buf _ _ h := absurd h inBuf_nil
  mem _ _ := rfl

/-- A thread's TSO view differs from the installed memory at most on other threads' bytes. -/
theorem view_agree (_hd : ∀ t u a, own t a → own u a → t = u) {s : TsoS} {n : Memory}
    (h : AbsMem own s n) (t : Nat) : AgreeOff (Others own t) n (tso.view s t) := by
  refine ⟨(overlay_regions _ _).trans h.regions.symm, fun a ha => ?_⟩
  show (overlay s.mem (s.buf t)).bytes[a]? = n.bytes[a]?
  by_cases hb : InBuf (s.buf t) a
  · exact (h.buf t a hb).symm
  · have hm : ∀ u, ¬ InBuf (s.buf u) a := fun u hu => by
      by_cases hut : u = t
      · exact hb (hut ▸ hu)
      · exact ha ⟨u, hut, h.owned u a hu⟩
    rw [overlay_out hb, h.mem a hm]

theorem view_synced {s : TsoS} {t : Nat} (hy : s.buf t = []) : tso.view s t = s.mem := by
  show overlay _ _ = _; rw [hy]; rfl

/-- A synchronised step of `t` replaces the shared memory; the installed memory follows it. -/
theorem absMem_put {s : TsoS} {n : Memory} {t : Nat} {μ' n' : Memory} (h : AbsMem own s n)
    (hy : s.buf t = []) (hf : MemFrame (Others own t) s.mem n μ' n') :
    AbsMem own { s with mem := μ' } n' where
  regions := hf.1.1
  owned := h.owned
  buf u a hu := by
    have hut : u ≠ t := by
      rintro rfl; rw [hy] at hu; exact inBuf_nil hu
    rw [hf.2.1 a ⟨u, hut, h.owned u a hu⟩, h.buf u a hu]
    exact overlay_congr (.inr hu)
  mem a ha := by
    by_cases ho : Others own t a
    · rw [hf.2.1 a ho, h.mem a ha]; exact (hf.2.2 a ho).symm
    · exact hf.1.2 a ho

/-- A buffered plain step of `t` appends its write set to `t`'s buffer; the installed memory is
the result of the same step from the installed memory. -/
theorem absMem_buf (hd : ∀ t u a, own t a → own u a → t = u) {s : TsoS} {n : Memory} {t : Nat}
    {m' n' : Memory} {W : List BufEntry} (h : AbsMem own s n)
    (hf : MemFrame (Others own t) (tso.view s t) n m' n')
    (hov : overlay (tso.view s t) W = m') (hW : ∀ a, InBuf W a → own t a) :
    AbsMem own { s with buf := upd s.buf t (s.buf t ++ W) } n' where
  regions := by
    rw [hf.1.1, ← hov, overlay_regions]; exact overlay_regions _ _
  owned u a hu := by
    dsimp only at hu
    by_cases hut : u = t
    · subst hut
      rw [upd_self] at hu
      rcases inBuf_append.1 hu with hu | hu
      · exact h.owned u a hu
      · exact hW a hu
    · rw [upd_ne hut] at hu; exact h.owned u a hu
  buf u a hu := by
    dsimp only at hu
    by_cases hut : u = t
    · subst hut
      show _ = (overlay s.mem (upd s.buf u (s.buf u ++ W) u)).bytes[a]?
      rw [upd_self] at hu ⊢
      have ho : own u a := (inBuf_append.1 hu).elim (h.owned u a) (hW a)
      have hno : ¬ Others own u a := fun ⟨v, hv, hva⟩ => hv (hd v u a hva ho)
      rw [hf.1.2 a hno, ← hov, overlay_append]; rfl
    · show _ = (overlay s.mem (upd s.buf t (s.buf t ++ W) u)).bytes[a]?
      rw [upd_ne hut] at hu ⊢
      rw [hf.2.1 a ⟨u, hut, h.owned u a hu⟩, h.buf u a hu]
  mem a ha := by
    have ht : ¬ InBuf (s.buf t ++ W) a := fun hb => ha t (by
      show InBuf (upd s.buf t (s.buf t ++ W) t) a; rw [upd_self]; exact hb)
    have hbt : ¬ InBuf (s.buf t) a := fun hb => ht (inBuf_append.2 (.inl hb))
    have hW' : ¬ InBuf W a := fun hb => ht (inBuf_append.2 (.inr hb))
    have hall : ∀ u, ¬ InBuf (s.buf u) a := fun u hu => by
      by_cases hut : u = t
      · exact hbt (hut ▸ hu)
      · exact ha u (by show InBuf (upd s.buf t (s.buf t ++ W) u) a; rw [upd_ne hut]; exact hu)
    by_cases ho : Others own t a
    · rw [hf.2.1 a ho, h.mem a hall]
    · rw [hf.1.2 a ho, ← hov, overlay_out hW']
      show (overlay s.mem (s.buf t)).bytes[a]? = _
      rw [overlay_out hbt]

/-- A flush moves a pending write to the shared memory; the installed memory is unchanged. -/
theorem absMem_flush {s s' : TsoS} {n : Memory} (h : AbsMem own s n) (hf : tso.silent s s') :
    AbsMem own s' n := by
  obtain ⟨u, e, rest, hb, rfl⟩ := hf
  refine ⟨h.regions, ?_, ?_, ?_⟩
  · intro w a hw
    dsimp only at hw
    by_cases hwu : w = u
    · subst hwu
      rw [upd_self] at hw
      exact h.owned w a (by rw [hb]; exact inBuf_cons.2 (.inr hw))
    · rw [upd_ne hwu] at hw; exact h.owned w a hw
  · intro w a hw
    dsimp only at hw
    by_cases hwu : w = u
    · subst hwu
      show _ = (overlay _ (upd s.buf w rest w)).bytes[a]?
      rw [upd_self] at hw ⊢
      rw [h.buf w a (by rw [hb]; exact inBuf_cons.2 (.inr hw)), hb]; rfl
    · show _ = (overlay _ (upd s.buf u rest w)).bytes[a]?
      rw [upd_ne hwu] at hw ⊢
      rw [h.buf w a hw]; exact overlay_congr (.inr hw)
  · intro a ha
    dsimp only at ha
    have hr : ¬ InBuf rest a := by have := ha u; rwa [upd_self] at this
    by_cases hin : InBuf (s.buf u) a
    · rw [h.buf u a hin, hb, overlay_cons, overlay_out hr]
    · have hall : ∀ w, ¬ InBuf (s.buf w) a := fun w hw => by
        by_cases hwu : w = u
        · exact hin (hwu ▸ hw)
        · exact ha w (by rw [upd_ne hwu]; exact hw)
      rw [h.mem a hall]
      show _ = (Memory.install s.mem.bytes e.1 e.2)[a]?
      rw [install_out]
      intro hc; exact hin (by rw [hb]; exact inBuf_cons.2 (.inl hc))

theorem absMem_drained {s : TsoS} {n : Memory} (h : AbsMem own s n) (hd : ∀ u, s.buf u = []) :
    n = s.mem := by
  have hb : ∀ a, n.bytes[a]? = s.mem.bytes[a]? := fun a =>
    h.mem a fun u hu => by rw [hd u] at hu; exact inBuf_nil hu
  have hr := h.regions
  cases n with
  | mk r b =>
  rw [show s.mem = ⟨s.mem.regions, s.mem.bytes⟩ from rfl]
  simp only at hr hb
  rw [hr]
  congr 1
  exact Std.ExtHashMap.ext_getElem? hb

end

/-! ## Kernel words -/

section
variable {σ : Type} {P : PrimTable γ} {r : TRec σ}

theorem touches_futex {a : Silmaril.X86.Word} {rest : List Silmaril.X86.Word} {k : Silmaril.X86.Word → σ}
    {ch : σ} {x : Nat} (h : word4 a.toNat x) :
    (UOut.sys nrFutex (a :: rest) k ch : UOut σ γ).Touches P r x :=
  .inr ⟨rfl, h⟩

theorem touches_clone {fl sp ptid : Silmaril.X86.Word} {rest : List Silmaril.X86.Word}
    {k : Silmaril.X86.Word → σ} {ch : σ} {x : Nat} (h : word4 ptid.toNat x) :
    (UOut.sys nrClone (fl :: sp :: ptid :: rest) k ch : UOut σ γ).Touches P r x :=
  .inl (by simp only [UOut.Writes, nrClone, nrFutex, nrGettid, nrSetTid, nrExitGroup]; simpa using h)

theorem touches_exit {code : Silmaril.X86.Word} {rest : List Silmaril.X86.Word}
    {k : Silmaril.X86.Word → σ} {ch : σ} {c x : Nat} (hc : r.ctid = some c) (h : word4 c x) :
    (UOut.sys nrExit (code :: rest) k ch : UOut σ γ).Touches P r x :=
  .inl (by
    simp only [UOut.Writes, nrClone, nrExit, nrFutex, nrGettid, nrSetTid, nrExitGroup]
    simpa using ⟨c, hc, h⟩)

theorem word4_add (a i : Nat) (hi : i < 4) : word4 a (a + i) := ⟨by omega, by omega⟩

theorem le_length (n : Nat) (w : Silmaril.X86.Word) : (le n w).length = n := by simp [le]

end

/-! ## The backward simulation -/

section
variable {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {C0 : MtCfg U.St γ sc.S} {own : Owner}

theorem abs_init (C : MtCfg U.St γ sc.S) : Abs own C C.toTso :=
  ⟨rfl, rfl, rfl, rfl, rfl, absMem_init C.ms⟩

theorem step_match (H : Disc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c c' : MtCfg U.St γ tso.S} (hR : Abs own A c)
    (hst : MtStep U tso P base c c') :
    ∃ A', Abs own A' c' ∧ ((IsFlush c c' ∧ A' = A) ∨ MtStep U sc P base A A') := by
  obtain ⟨th, ms, ps, g, mt, st⟩ := c
  obtain ⟨hth, hps, hg, hmt, hst0, hM⟩ := hR
  simp only at hth hps hg hmt hst0 hM
  subst hth hps hg hmt hst0
  have hV := view_agree H.disj hM
  -- The shared memory of a synchronised thread differs from the installed one only on other
  -- threads' bytes.
  have hS : ∀ t, ms.buf t = [] → AgreeOff (Others own t) A.ms ms.mem := fun t hy => by
    have := hV t; rwa [view_synced hy] at this
  have ctl := fun {t r s} (ht : A.th t = some r) (hr : r.st = .run s) {o : UOut U.St γ}
    (hs : U.step t s (tso.view ms t) A.g o) (hc : UOut.Ctl o) =>
    H.ctl A hA t r s ht hr _ (hV t) o hc hs
  cases hst with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    obtain ⟨n', hsA, hfr⟩ := H.step A hA t r s ht hr _ (hV t) s' es m hs
    have hstep : MtStep U sc P base A
        { A with th := setTh A.th t { r with st := .run s' }, ms := n' } :=
      MtStep.user (C := A) (ms' := n') ⟨hl.1, hl.2⟩ ht hr hsA rfl
    refine ⟨_, ?_, .inr hstep⟩
    obtain ⟨-, hm⟩ := hm
    rcases es with _ | es
    · obtain ⟨hy, rfl⟩ := hm
      rw [view_synced hy] at hfr
      exact ⟨rfl, rfl, rfl, rfl, rfl, absMem_put hM hy hfr⟩
    · by_cases hb : barrier es = true
      · simp only [hb, ↓reduceIte] at hm
        obtain ⟨hy, rfl⟩ := hm
        rw [view_synced hy] at hfr
        exact ⟨rfl, rfl, rfl, rfl, rfl, absMem_put hM hy hfr⟩
      · have hb' : barrier es = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ↓reduceIte] at hm
        subst hm
        have hov := (H.plainOk t s _ A.g s' (some es) m hs).2 es rfl hb'
        exact ⟨rfl, rfl, rfl, rfl, rfl, absMem_buf H.disj hM hfr hov fun a ha =>
          H.wr A hA t r s ht hr _ (hV t) s' es m hs hb' a (inBuf_writesOf ha)⟩
  | @lib t r s s' m g' hl ht hr hy hs =>
    obtain ⟨n', hsA, hfr⟩ := H.lib A hA t r s ht hr _ (hV t) s' m g' hs
    rw [view_synced hy] at hfr
    refine ⟨_, ?_, .inr (MtStep.lib (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, absMem_put hM hy hfr⟩
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    have hsA := ctl ht hr hs trivial
    have hpreA := (H.pre A hA t p sp hp args ms.mem (hS t hy)).1 hpre
    obtain ⟨sh2', hpostA, hps', hg', hfr⟩ := H.post A hA t p sp hp args ms.mem (hS t hy) ret sh2 hpost
    refine ⟨_, ?_, .inr (MtStep.prim (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hp hpreA hpostA)⟩
    exact ⟨rfl, hps'.symm, hg'.symm, rfl, rfl, absMem_put hM hy hfr⟩
  | @gettid t r s args k ch hl ht hr hy hs =>
    refine ⟨_, ?_, .inr (MtStep.gettid (C := A) ⟨hl.1, hl.2⟩ ht hr trivial (ctl ht hr hs trivial))⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hM⟩
  | @setTid t r s a args k ch hl ht hr hy hs =>
    refine ⟨_, ?_, .inr (MtStep.setTid (C := A) ⟨hl.1, hl.2⟩ ht hr trivial (ctl ht hr hs trivial))⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hM⟩
  | @futexBlock t r s a op v args k ch hl ht hr hy hs hop hal hw =>
    have hsA := ctl ht hr hs trivial
    have hout : ∀ i < 4, ¬ Others own t (a.toNat + i) := fun i hi =>
      H.kern A hA t r s ht hr _ _ k ch hsA (.inl rfl) _ (touches_futex (word4_add _ i hi))
    have hwA : A.ms.readBytes a.toNat 4 = some (le 4 v) :=
      (readBytes_agree (hS t hy) hout).symm.trans hw
    refine ⟨_, ?_, .inr (MtStep.futexBlock (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hop hal hwA)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hM⟩
  | @futexAgain t r s a op v args k ch w hl ht hr hy hs hop hal hw hne =>
    have hsA := ctl ht hr hs trivial
    have hout : ∀ i < 4, ¬ Others own t (a.toNat + i) := fun i hi =>
      H.kern A hA t r s ht hr _ _ k ch hsA (.inl rfl) _ (touches_futex (word4_add _ i hi))
    have hwA : A.ms.readBytes a.toNat 4 = some w :=
      (readBytes_agree (hS t hy) hout).symm.trans hw
    refine ⟨_, ?_, .inr (MtStep.futexAgain (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hop hal hwA hne)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hM⟩
  | @futexWake t r s a op n args k ch ws hl ht hr hy hs hop hal hws =>
    refine ⟨_, ?_, .inr (MtStep.futexWake (C := A) ⟨hl.1, hl.2⟩ ht hr trivial (ctl ht hr hs trivial) hop hal hws)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hM⟩
  | @spurious t r a k hl ht hr =>
    refine ⟨_, ?_, .inr (MtStep.spurious (U := U) (P := P) (base := base) (C := A) ⟨hl.1, hl.2⟩ ht hr)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hM⟩
  | @clone t r s fl sp ptid ctid tls args k ch t' m' hl ht hr hy hs hf hfresh h0 hmax hpt =>
    have hsA := ctl ht hr hs trivial
    have hout : ∀ i < (le 4 (BitVec.ofNat 64 t')).length, ¬ Others own t (ptid.toNat + i) :=
      fun i hi => H.kern A hA t r s ht hr _ _ k ch hsA (.inr (.inl rfl)) _
        (touches_clone (word4_add _ i (by rwa [le_length] at hi)))
    obtain ⟨n', hwA, hfr⟩ := writeBytes_frame (agreeOff_symm (hS t hy)) hout hpt
    refine ⟨_, ?_, .inr (MtStep.clone (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hf hfresh h0 hmax hwA)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, absMem_put hM hy hfr⟩
  | @exitClear t r s code args k ch a ws m' hl ht hr hy hs hct hmap hlive hws =>
    have hsA := ctl ht hr hs trivial
    have hout : ∀ i < (le 4 (0 : Silmaril.X86.Word)).length, ¬ Others own t (a + i) :=
      fun i hi => H.kern A hA t r s ht hr _ _ k ch hsA (.inr (.inr rfl)) _
        (touches_exit hct (word4_add _ i (by rwa [le_length] at hi)))
    obtain ⟨n', hwA, hfr⟩ := writeBytes_frame (agreeOff_symm (hS t hy)) hout hmap
    refine ⟨_, ?_, .inr (MtStep.exitClear (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hct hwA hlive hws)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, absMem_put hM hy hfr⟩
  | @exitPlain t r s code args k ch hl ht hr hy hs hnc =>
    refine ⟨_, ?_, .inr (MtStep.exitPlain (C := A) ⟨hl.1, hl.2⟩ ht hr trivial (ctl ht hr hs trivial)
        fun a hc hw => hnc a hc ((writeBytes_isSome (hS t hy) a _).trans hw))⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hM⟩
  | @exitGroup t r s code args k ch hl ht hr hy hs =>
    refine ⟨_, ?_, .inr (MtStep.exitGroup (C := A) ⟨hl.1, hl.2⟩ ht hr trivial (ctl ht hr hs trivial))⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hM⟩
  | @base t r s nr args k ch ret m' g' hl ht hr hy hs hn hb =>
    have hsA := ctl ht hr hs trivial
    obtain ⟨n', hbA, hfr⟩ := H.base A hA t nr args ms.mem (hS t hy) ret m' g' hb
    refine ⟨_, ?_, .inr (MtStep.base (C := A) ⟨hl.1, hl.2⟩ ht hr trivial hsA hn hbA)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, absMem_put hM hy hfr⟩
  | @flush ms' hf =>
    exact ⟨A, ⟨rfl, rfl, rfl, rfl, rfl, absMem_flush hM hf⟩, .inl ⟨⟨ms', hf, rfl⟩, rfl⟩⟩

theorem reach_match (H : Disc U P base C0 own) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) : ∃ A, MtReach U sc P base C0 A ∧ Abs own A c := by
  induction h with
  | refl => exact ⟨C0, .refl, abs_init C0⟩
  | tail _ hs ih =>
    obtain ⟨A, hA, hR⟩ := ih
    obtain ⟨A', hR', hm⟩ := step_match H hA hR hs
    rcases hm with ⟨-, rfl⟩ | hm
    · exact ⟨A', hA, hR'⟩
    · exact ⟨A', hA.tail hm, hR'⟩

theorem abs_drained {A : MtCfg U.St γ sc.S} {c : MtCfg U.St γ tso.S} (hR : Abs own A c)
    (hd : c.Drained) : A = c.ofTso := by
  obtain ⟨th, ms, ps, g, mt, st⟩ := c
  obtain ⟨hth, hps, hg, hmt, hst, hM⟩ := hR
  have := absMem_drained hM hd
  obtain ⟨th', ms', ps', g', mt', st'⟩ := A
  simp only at hth hps hg hmt hst this
  subst hth hps hg hmt hst this
  rfl

theorem fault_match (H : Disc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c : MtCfg U.St γ tso.S} (hR : Abs own A c)
    (hf : SyncFault U P c) : MtFault U sc P A := by
  obtain ⟨th, ms, ps, g, mt, st⟩ := c
  obtain ⟨hth, hps, hg, hmt, hst0, hM⟩ := hR
  simp only at hth hps hg hmt hst0 hM
  subst hth hps hg hmt hst0
  obtain ⟨hl, t, r, s, ht, hr, hk⟩ := hf
  refine ⟨⟨hl.1, hl.2⟩, t, r, s, ht, hr, ?_⟩
  rcases hk with hk | ⟨hy, p, args, k, hk, hpre⟩
  · exact .inl (H.ctl A hA t r s ht hr _ (view_agree H.disj hM t) .stop trivial hk)
  · refine .inr ⟨p, args, k, H.ctl A hA t r s ht hr _ (view_agree H.disj hM t) _ trivial hk,
      fun sp hp hpA => hpre sp hp ?_⟩
    have hS := view_agree H.disj hM t
    rw [view_synced hy] at hS
    exact (H.pre A hA t p sp hp args ms.mem hS).2 hpA

theorem reflects (H : Disc U P base C0 own) :
    Reflects (MtStep U sc P base) (MtFault U sc P) (MtStep U tso P base) (SyncFault U P)
      (fun A c => MtReach U sc P base C0 A ∧ Abs own A c) where
  step := by
    rintro A c c' ⟨hA, hR⟩ hs
    obtain ⟨A', hR', hm⟩ := step_match H hA hR hs
    rcases hm with ⟨-, rfl⟩ | hm
    · exact ⟨A', .refl, hA, hR'⟩
    · exact ⟨A', .single hm, hA.tail hm, hR'⟩
  fault := fun ⟨hA, hR⟩ hf => fault_match H hA hR hf

end

end Silmaril.Proofs.Process.Mt.Own
