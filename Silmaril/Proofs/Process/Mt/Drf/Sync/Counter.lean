module

public import Silmaril.Process.Mt.Drf.Sync.Counter.Defs

/-!
# Countermodels to `Task.drfSc`, `Task.drfScSync` and `Task.drfScPrim` (proofs)

The header is `Silmaril/Process/Mt/Drf/Sync/Counter/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Sync.Counter

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Sync.Counter
open Silmaril.X86.MemEvent (Event Kind Agree Patched readSet writeSet)

/-! ## Bytes -/

theorem set1_get (a b : Nat) (m : Memory) :
    (set1 a m).bytes[b]? = if a = b then some 1 else m.bytes[b]? := by
  simp [set1, Memory.install, Std.ExtHashMap.getElem?_insert]

theorem is1_set1 {a b : Nat} {m : Memory} : Is1 (set1 a m) b ↔ a = b ∨ Is1 m b := by
  unfold Is1; rw [set1_get]; split <;> simp_all

theorem set1_ne {a b : Nat} (m : Memory) (h : b ≠ a) : (set1 a m).bytes[b]? = m.bytes[b]? := by
  rw [set1_get]; simp [Ne.symm h]

theorem not_is1_m0 (a : Nat) : ¬ Is1 m0 a := by simp [Is1, m0]

theorem writeSet_st (a : Nat) : writeSet [stEv] a ↔ a = 10 := by
  simp [writeSet, stEv, Event.Covers, Kind.writes]; omega

theorem readSet_st (a : Nat) : ¬ readSet [stEv] a := by simp [readSet, stEv, Kind.reads]

theorem writeSet_ld (a : Nat) : ¬ writeSet [ldEv] a := by simp [writeSet, ldEv, Kind.writes]

theorem readSet_ld (a : Nat) : readSet [ldEv] a ↔ a = 20 := by
  simp [readSet, ldEv, Event.Covers, Kind.reads]; omega

/-! ## Exact access lists -/

theorem cx_evLocal (v : Bool) : EvLocal (cx v) := by
  intro t s m g s' es m' hs n hn
  cases hs with
  | store hp =>
    refine ⟨set1 10 n, .store (by unfold Memory.permits; rw [← hn.1]; exact hp), ?_⟩
    refine ⟨rfl, rfl, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [(writeSet_st a).1 ha, set1_get, set1_get]; simp
    · exact set1_ne _ (fun h => ha ((writeSet_st a).2 h))
    · exact set1_ne _ (fun h => ha ((writeSet_st a).2 h))
    · rw [(writeSet_st a).1 ha, set1_get]; exact ⟨hp, rfl⟩
  | load0 h =>
    have h20 := hn.2 20 ((readSet_ld 20).2 rfl)
    refine ⟨n, .load0 (fun h' => h (by unfold Is1 at h' ⊢; rw [h20]; exact h')), ?_⟩
    exact ⟨rfl, rfl, fun a ha => absurd ha (writeSet_ld a), fun _ _ => rfl, fun _ _ => rfl,
      fun a ha => absurd ha (writeSet_ld a)⟩
  | load1 h =>
    have h20 := hn.2 20 ((readSet_ld 20).2 rfl)
    refine ⟨n, .load1 (by unfold Is1 at h ⊢; rw [← h20]; exact h), ?_⟩
    exact ⟨rfl, rfl, fun a ha => absurd ha (writeSet_ld a), fun _ _ => rfl, fun _ _ => rfl,
      fun a ha => absurd ha (writeSet_ld a)⟩

/-! ## The premises that tell the variants apart -/

theorem cxFetch_primFp : PrimFp (cxP false) := by
  intro p sp hp
  simp only [cxP] at hp
  split at hp
  · cases hp
    refine ⟨⟨fun t args sh ret sh2 hpost => ?_, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ _ => Iff.rfl⟩
    obtain ⟨-, rfl⟩ := hpost
    exact ⟨rfl, fun a ha => by
      show (set1 20 sh.mem).bytes[a]? = _
      exact set1_ne _ ha⟩
  · cases hp

theorem cxFetch_not_syncLocal : ¬ SyncLocal (cx false) (cxP false) := by
  intro h
  have hs : (cx false).step 2 (0 : Nat) m0 () (.prim 0 [] fun _ => (1 : Nat)) :=
    .fetch (not_is1_m0 10)
  have hn := h 2 { st := .run (0 : Nat) } (0 : Nat) m0 () _ hs trivial (set1 10 m0) ⟨rfl, fun a ha => by
    refine (set1_ne _ ?_).symm
    rintro rfl
    simp [UOut.Touches, UOut.Writes, cxP, spFetch] at ha⟩
  cases hn with
  | fetch h' => exact h' (is1_set1.2 (.inl rfl))

theorem cxFp_syncLocal : SyncLocal (cx true) (cxP true) := by
  intro t r s m g o hs ho n _
  cases hs with
  | call => exact .call
  | _ => exact ho.elim

theorem cxFp_not_primFp : ¬ PrimFp (cxP true) := by
  intro h
  have := ((h 0 spFp (by simp [cxP])).1.1 0 [] ⟨m0, {}, (), true⟩ 0 _
    ⟨by simp [Is1, m0], rfl⟩).2 20 id
  simp [set1_get, m0] at this

/-! ## SC runs -/

/-- What every SC-reachable configuration satisfies: both threads running, thread `1` past its
store only once address `10` holds `1`, thread `2` past its call only once address `20` does,
and never thread `1` at pc `2` (missed thread `2`'s write) with thread `2` at pc `1` (missed
thread `1`'s). -/
def Inv {v : Bool} (C : MtCfg (cx v).St Unit sc.S) : Prop :=
  ∃ p1 p2 : Nat, C.th = thf p1 p2 ∧ C.ms.regions = m0.regions ∧ C.status = none ∧
    (1 ≤ p1 → Is1 C.ms 10) ∧ (1 ≤ p2 → Is1 C.ms 20) ∧ (p1 = 2 → p2 ≠ 1)

theorem thf_eq {p1 p2 t : Nat} {r : TRec Nat} (h : thf p1 p2 t = some r) :
    (t = 1 ∧ r = { st := .run p1 }) ∨ (t = 2 ∧ r = { st := .run p2 }) := by
  unfold thf at h; split at h
  · exact .inl ⟨by assumption, (Option.some.inj h).symm⟩
  · split at h
    · exact .inr ⟨by assumption, (Option.some.inj h).symm⟩
    · cases h

theorem setTh_thf1 (p1 p2 q : Nat) : setTh (thf p1 p2) 1 { st := .run q } = thf q p2 := by
  funext t; simp only [setTh, upd, thf]; split <;> simp_all

theorem setTh_thf2 (p1 p2 q : Nat) : setTh (thf p1 p2) 2 { st := .run q } = thf p1 q := by
  funext t; simp only [setTh, upd, thf]; split <;> simp_all

theorem inv_init (v : Bool) : Inv (v := v) cxC0 :=
  ⟨0, 0, rfl, rfl, rfl, by omega, by omega, by omega⟩

theorem inv_step {v : Bool} {C C' : MtCfg (cx v).St Unit sc.S} (h : Inv C)
    (hs : MtStep (cx v) sc (cxP v) (Base.none Unit) C C') : Inv C' := by
  obtain ⟨p1, p2, hth, hreg, hst, h1, h2, h12⟩ := h
  cases hs with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    change ms' = m at hm
    subst hm
    rw [hth] at ht
    change CxStep v t s C.ms () (.step s' es _) at hs
    cases hs with
    | store =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        refine ⟨1, p2, by rw [hth]; exact setTh_thf1 .., hreg, hst, fun _ => is1_set1.2 (.inl rfl),
          fun h => is1_set1.2 (.inr (h2 h)), by omega⟩
      · cases h
    | load0 h =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        have hp2 : p2 = 0 := by
          by_contra hne; exact h (h2 (by omega))
        refine ⟨2, p2, by rw [hth]; exact setTh_thf1 .., hreg, hst, fun _ => h1 (by omega), h2,
          by omega⟩
      · cases h
    | load1 h =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        exact ⟨3, p2, by rw [hth]; exact setTh_thf1 .., hreg, hst, fun _ => h1 (by omega), h2,
          by omega⟩
      · cases h
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    rw [hth] at ht
    change CxStep v t s C.ms () (.prim p args k) at hs
    cases hs with
    | fetch h =>
      obtain ⟨h', -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h'
      · cases hr
        simp only [cxP, ↓reduceIte, Option.some.injEq, Bool.false_eq_true] at hp
        subst hp
        obtain ⟨rfl, rfl⟩ := hpost
        have hp1 : p1 = 0 := by
          by_contra hne; exact h (h1 (by omega))
        refine ⟨p1, 1, by rw [hth]; exact setTh_thf2 .., hreg, hst,
          fun h => by omega, fun _ => is1_set1.2 (.inl rfl), by omega⟩
    | call =>
      obtain ⟨h', -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h'
      · cases hr
        simp only [cxP, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        obtain ⟨rfl, rfl⟩ := hpost
        refine ⟨p1, _, by rw [hth]; exact setTh_thf2 .., hreg, hst,
          fun h => is1_set1.2 (.inr (h1 h)), fun _ => is1_set1.2 (.inl rfl), fun hp1 => ?_⟩
        have := h1 (by omega)
        simp [MtCfg.sh, sc, this]
  | lib hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | gettid hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | setTid hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | futexBlock hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | futexAgain hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | futexWake hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | clone hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | exitClear hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | exitPlain hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | exitGroup hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | base hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | spurious hl ht hr =>
    rw [hth] at ht
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := thf_eq ht <;> cases hr
  | flush hf => exact hf.elim

theorem inv_reach {v : Bool} {C : MtCfg (cx v).St Unit sc.S}
    (h : MtReach (cx v) sc (cxP v) (Base.none Unit) cxC0 C) : Inv C := by
  induction h with
  | refl => exact inv_init v
  | tail _ hs ih => exact inv_step ih hs

theorem cx_not_sc (v : Bool) : ¬ ∃ C, MtReach (cx v) sc (cxP v) (Base.none Unit) cxC0 C ∧
    C.th 1 = some { st := .run (2 : Nat) } ∧ C.th 2 = some { st := .run (1 : Nat) } := by
  rintro ⟨C, hC, h1, h2⟩
  obtain ⟨p1, p2, hth, -, -, -, -, h12⟩ := inv_reach hC
  rw [hth] at h1 h2
  obtain ⟨-, h1⟩ | ⟨h, -⟩ := thf_eq h1
  · obtain ⟨h, -⟩ | ⟨-, h2⟩ := thf_eq h2
    · cases h
    · cases h1; cases h2; exact h12 rfl rfl
  · cases h

/-! ## Race freedom -/

theorem cx_tid {v : Bool} {t s : Nat} {m : Memory} {o : UOut Nat Unit} (h : CxStep v t s m () o) :
    t = 1 ∨ t = 2 := by
  cases h <;> simp

/-- Thread `1` writes only address `10`, and touches address `20` only at pc `1`. -/
theorem cx_one {v : Bool} {s : Nat} {m : Memory} {o : UOut Nat Unit} (h : CxStep v 1 s m () o)
    (r : TRec Nat) : (∀ a, o.Writes (cxP v) r a → a = 10) ∧
      ∀ a, o.Touches (cxP v) r a → a = 10 ∨ (a = 20 ∧ s = 1) := by
  cases h <;> refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;>
    simp_all [UOut.Writes, UOut.Touches, writeSet_st, readSet_st, writeSet_ld, readSet_ld]

/-- Thread `2` touches only address `20`, and only while address `10` does not hold `1`. -/
theorem cx_two {v : Bool} {s : Nat} {m : Memory} {o : UOut Nat Unit} (h : CxStep v 2 s m () o)
    (r : TRec Nat) : ∀ a, o.Touches (cxP v) r a → a = 20 ∧ ¬ Is1 m 10 := by
  cases h <;> intro a ha <;> simp_all [UOut.Writes, UOut.Touches, cxP, spFetch, spFp]

theorem cx_raceFree (v : Bool) : RaceFree (cx v) (cxP v) (Base.none Unit) cxC0 := by
  rintro C hC ⟨t, u, r, r', s, s', o, o', htu, ht, hr, hu, hr', hs, hs', -, a, hc⟩
  obtain ⟨p1, p2, hth, -, -, h1, -, -⟩ := inv_reach hC
  rw [hth] at ht hu
  change CxStep v t s C.ms () o at hs
  change CxStep v u s' C.ms () o' at hs'
  -- Thread `1` at pc `1` has stored to address `10`.
  have hpc : ∀ {s r}, thf p1 p2 1 = some r → r.st = .run s → s = 1 → Is1 C.ms 10 :=
    fun ht hr hs => by
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr; exact h1 (by omega)
      · cases h
  rcases cx_tid hs with rfl | rfl <;> rcases cx_tid hs' with rfl | rfl
  · exact htu rfl
  · have h1 := cx_one hs r; have h2 := cx_two hs' r'
    rcases hc with ⟨hw, ht'⟩ | ⟨hw, ht'⟩
    · have := h1.1 a hw; have := (h2 a ht').1; omega
    · obtain ⟨ha, hn⟩ := h2 a (.inl hw)
      rcases h1.2 a ht' with h | ⟨-, hs1⟩
      · omega
      · exact hn (hpc ht hr hs1)
  · have h1 := cx_one hs' r'; have h2 := cx_two hs r
    rcases hc with ⟨hw, ht'⟩ | ⟨hw, ht'⟩
    · obtain ⟨ha, hn⟩ := h2 a (.inl hw)
      rcases h1.2 a ht' with h | ⟨-, hs1⟩
      · omega
      · exact hn (hpc hu hr' hs1)
    · have := h1.1 a hw; have := (h2 a ht').1; omega
  · exact htu rfl

/-! ## The TSO run -/

theorem overlay_regions (m : Memory) (L : List BufEntry) : (overlay m L).regions = m.regions := by
  induction L generalizing m with
  | nil => rfl
  | cons e L ih => exact ih _

section
variable {v : Bool}

/-- Thread `1`'s store, into its buffer. -/
theorem store_step (C : MtCfg (cx v).St Unit tso.S) (hl : C.Live (cx v))
    (ht : C.th 1 = some { st := .run (0 : Nat) })
    (hp : (tso.view C.ms 1).permits .write 10 = true) :
    MtStep (cx v) tso (cxP v) (Base.none Unit) C
      { C with
        th := setTh C.th 1 { st := .run (1 : Nat) }
        ms := { C.ms with
          buf := upd C.ms.buf 1 (C.ms.buf 1 ++ writesOf [stEv] (set1 10 (tso.view C.ms 1))) } } :=
  MtStep.user (C := C) (t := 1) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
    (s' := (1 : Nat)) (es := some [stEv]) (m := set1 10 (tso.view C.ms 1)) hl ht rfl
    (CxStep.store hp) ⟨overlay_regions _ _, by simp [barrier, stEv]⟩

/-- Thread `1`'s load, missing address `20`. -/
theorem load0_step (C : MtCfg (cx v).St Unit tso.S) (hl : C.Live (cx v))
    (ht : C.th 1 = some { st := .run (1 : Nat) }) (h : ¬ Is1 (tso.view C.ms 1) 20) :
    MtStep (cx v) tso (cxP v) (Base.none Unit) C
      { C with
        th := setTh C.th 1 { st := .run (2 : Nat) }
        ms := { C.ms with
          buf := upd C.ms.buf 1 (C.ms.buf 1 ++ writesOf [ldEv] (tso.view C.ms 1)) } } :=
  MtStep.user (C := C) (t := 1) (r := { st := .run (1 : Nat) }) (s := (1 : Nat))
    (s' := (2 : Nat)) (es := some [ldEv]) (m := tso.view C.ms 1) hl ht rfl
    (CxStep.load0 h) ⟨overlay_regions _ _, by simp [barrier, ldEv]⟩

/-- Thread `2`'s call, with its buffer drained, while address `10` does not hold `1`: it
writes address `20` and goes to pc `1`. -/
theorem call_step (C : MtCfg (cx v).St Unit tso.S) (hl : C.Live (cx v))
    (ht : C.th 2 = some { st := .run (0 : Nat) }) (hy : C.ms.buf 2 = [])
    (h : ¬ Is1 C.ms.mem 10) :
    MtStep (cx v) tso (cxP v) (Base.none Unit) C
      { C with
        th := setTh C.th 2 { st := .run (1 : Nat) }
        ms := { C.ms with mem := set1 20 C.ms.mem } } := by
  have hv : tso.view C.ms 2 = C.ms.mem := by
    show overlay _ _ = _; rw [hy]; rfl
  cases v with
  | false =>
    exact MtStep.prim (C := C) (t := 2) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
      (k := fun _ => (1 : Nat)) (sp := spFetch) (ret := 0)
      (sh2 := { C.sh tso with mem := set1 20 C.ms.mem }) hl ht rfl hy
      (CxStep.fetch (by rw [hv]; exact h)) rfl trivial ⟨rfl, rfl⟩
  | true =>
    exact MtStep.prim (C := C) (t := 2) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
      (k := fun w => if w = 0 then (1 : Nat) else (2 : Nat)) (sp := spFp) (ret := 0)
      (sh2 := { C.sh tso with mem := set1 20 C.ms.mem }) hl ht rfl hy CxStep.call rfl trivial
      ⟨by simp [MtCfg.sh, tso, h], rfl⟩

/-- A flush of thread `t`'s oldest entry. -/
theorem flush_step (C : MtCfg (cx v).St Unit tso.S) (t : Nat) (e : BufEntry)
    (rest : List BufEntry) (hb : C.ms.buf t = e :: rest) :
    MtStep (cx v) tso (cxP v) (Base.none Unit) C
      { C with ms := ⟨{ C.ms.mem with bytes := Memory.install C.ms.mem.bytes e.1 e.2 },
        upd C.ms.buf t rest⟩ } :=
  MtStep.flush ⟨t, e, rest, hb, rfl⟩

/-- **The non-SC run**: thread `1` stores (buffered) and loads address `20` before thread `2`
writes it; thread `2` calls while thread `1`'s store is still buffered; the buffer drains. -/
theorem cx_tso (v : Bool) : ∃ c, MtReach (cx v) tso (cxP v) (Base.none Unit) cxC0.toTso c ∧
    c.Drained ∧ c.th 1 = some { st := .run (2 : Nat) } ∧ c.th 2 = some { st := .run (1 : Nat) } := by
  refine ⟨_, ((((Relation.ReflTransGen.single
    (store_step (v := v) cxC0.toTso ⟨rfl, rfl⟩ rfl rfl)).tail
    (load0_step _ ⟨rfl, rfl⟩ rfl (by
      simp [Is1, tso, overlay, upd, writesOf, stEv, set1, Kind.writes, Memory.install, cxC0,
        MtCfg.toTso, m0]))).tail
    (call_step _ ⟨rfl, rfl⟩ rfl rfl (not_is1_m0 10))).tail
    (flush_step _ 1 _ [] rfl)),
    fun t => ?_, rfl, rfl⟩
  by_cases h : t = 1
  · subst h; simp [upd]
  · simp [upd, h, cxC0, MtCfg.toTso]

end

/-! ## The torn process -/

theorem writeSet_st2 (a : Nat) : writeSet [stEv, stEv'] a ↔ a = 10 ∨ a = 11 := by
  simp [writeSet, stEv, stEv', Event.Covers, Kind.writes]
  constructor <;> intro h <;> omega

theorem set2_get (a : Nat) (m : Memory) :
    (set1 11 (set1 10 m)).bytes[a]? = if a = 10 ∨ a = 11 then some 1 else m.bytes[a]? := by
  simp only [set1, Memory.install, Std.ExtHashMap.getElem?_insert]
  by_cases h10 : a = 10
  · subst h10; simp
  · by_cases h11 : a = 11
    · subst h11; simp
    · simp [h10, h11, Ne.symm h10, Ne.symm h11]

theorem tx_evLocal : EvLocal tx := by
  intro t s m g s' es m' hs n hn
  change TxStep t s m g (.step s' (some es) m') at hs
  cases hs with
  | store h10 h11 =>
    have hr : ∀ a, m.permits .write a = n.permits .write a := fun a => by
      unfold Memory.permits; rw [hn.1]
    refine ⟨set1 11 (set1 10 n), .store (by rw [← hr]; exact h10) (by rw [← hr]; exact h11),
      ?_⟩
    refine ⟨rfl, rfl, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · simp [set2_get, (writeSet_st2 a).1 ha]
    · have : ¬ (a = 10 ∨ a = 11) := fun h => ha ((writeSet_st2 a).2 h)
      simp only [set2_get, this, ↓reduceIte]
    · have : ¬ (a = 10 ∨ a = 11) := fun h => ha ((writeSet_st2 a).2 h)
      simp only [set2_get, this, ↓reduceIte]
    · simp only [set2_get, (writeSet_st2 a).1 ha, ↓reduceIte, Option.isSome_some, and_true]
      rcases (writeSet_st2 a).1 ha with rfl | rfl
      · exact h10
      · exact h11

theorem tx_syncLocal : SyncLocal tx txP := by
  intro t r s m g o hs ho n _
  change TxStep t s m g o at hs
  cases hs with
  | call => exact .call
  | store _ _ => exact ho.elim

theorem tx_primFp : PrimFp txP := by
  intro p sp hp
  simp only [txP] at hp
  split at hp
  · cases hp
    refine ⟨⟨fun t args sh ret sh2 hpost => ?_, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ _ => Iff.rfl⟩
    obtain ⟨-, rfl⟩ := hpost
    exact ⟨rfl, fun _ _ => rfl⟩
  · cases hp

theorem tx_primGhost : PrimGhost txP := by
  intro p sp hp t args sh ret sh2 h
  simp only [txP] at hp
  split at hp
  · cases hp; obtain ⟨-, rfl⟩ := h; rfl
  · cases hp

theorem tx_ghostFree : GhostFree tx := by
  intro t s m g g' o hs _
  cases g; cases g'; exact hs

theorem tx_not_primRead : ¬ PrimRead txP := by
  intro h
  obtain ⟨sh2', ⟨hr, -⟩, -⟩ := h 0 spTorn (by simp [txP]) 0 []
    ⟨set1 10 m0, {}, (), true⟩ ⟨m0, {}, (), true⟩ 1 _ rfl rfl rfl rfl (fun _ h => h.elim)
    ⟨by simp [is1_set1, not_is1_m0], rfl⟩
  simp [not_is1_m0] at hr

/-- Only thread `1` touches a byte. -/
theorem tx_touch {t s : Nat} {m : Memory} {o : UOut Nat Unit} (h : TxStep t s m () o)
    (r : TRec Nat) {a : Nat} (ha : o.Touches txP r a) : t = 1 := by
  cases h with
  | store => rfl
  | call => simp [UOut.Touches, UOut.Writes, txP, spTorn] at ha

theorem tx_raceFree : RaceFree tx txP (Base.none Unit) cxC0 := by
  rintro C - ⟨t, u, r, r', s, s', o, o', htu, -, -, -, -, hs, hs', -, a, hc⟩
  rcases hc with ⟨hw, ht'⟩ | ⟨hw, ht'⟩
  · exact htu ((tx_touch hs r (.inl hw)).trans (tx_touch hs' r' ht').symm)
  · exact htu ((tx_touch hs r ht').trans (tx_touch hs' r' (.inl hw)).symm)

/-- What every SC-reachable configuration of the torn process satisfies: address `10` holds
`1` only if address `11` does, and thread `2` never reaches pc `2`. -/
def TxInv (C : MtCfg tx.St Unit sc.S) : Prop :=
  ∃ p1 p2 : Nat, C.th = thf p1 p2 ∧ (Is1 C.ms 10 → Is1 C.ms 11) ∧ p2 ≠ 2

theorem txInv_step {C C' : MtCfg tx.St Unit sc.S} (h : TxInv C)
    (hs : MtStep tx sc txP (Base.none Unit) C C') : TxInv C' := by
  obtain ⟨p1, p2, hth, h1, h2⟩ := h
  cases hs with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    change ms' = m at hm
    subst hm
    rw [hth] at ht
    change TxStep t s C.ms () (.step s' es _) at hs
    cases hs with
    | store =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        exact ⟨1, p2, by rw [hth]; exact setTh_thf1 .., fun _ => is1_set1.2 (.inl rfl), h2⟩
      · cases h
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    rw [hth] at ht
    change TxStep t s C.ms () (.prim p args k) at hs
    cases hs with
    | call =>
      obtain ⟨h', -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h'
      · cases hr
        simp only [txP, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        obtain ⟨rfl, rfl⟩ := hpost
        refine ⟨p1, _, by rw [hth]; exact setTh_thf2 .., h1, fun hk => ?_⟩
        by_cases h10 : Is1 C.ms 10
        · simp [MtCfg.sh, sc, h10, h1 h10] at hk
        · simp [MtCfg.sh, sc, h10] at hk
  | lib hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | gettid hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | setTid hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | futexBlock hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | futexAgain hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | futexWake hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | clone hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | exitClear hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | exitPlain hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | exitGroup hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | base hl ht hr hy hs => change TxStep _ _ _ _ _ at hs; cases hs
  | spurious hl ht hr =>
    rw [hth] at ht
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := thf_eq ht <;> cases hr
  | flush hf => exact hf.elim

theorem txInv_reach {C : MtCfg tx.St Unit sc.S} (h : MtReach tx sc txP (Base.none Unit) cxC0 C) :
    TxInv C := by
  induction h with
  | refl => exact ⟨0, 0, rfl, fun h => absurd h (not_is1_m0 10), by omega⟩
  | tail _ hs ih => exact txInv_step ih hs

theorem tx_not_sc : ¬ ∃ C, MtReach tx sc txP (Base.none Unit) cxC0 C ∧
    C.th 1 = some { st := .run (1 : Nat) } ∧ C.th 2 = some { st := .run (2 : Nat) } := by
  rintro ⟨C, hC, -, h2⟩
  obtain ⟨p1, p2, hth, -, hp2⟩ := txInv_reach hC
  rw [hth] at h2
  obtain ⟨h, -⟩ | ⟨-, h2⟩ := thf_eq h2
  · cases h
  · cases h2; exact hp2 rfl

/-- Thread `1`'s two-byte step, into its buffer. -/
theorem txStore_step (C : MtCfg tx.St Unit tso.S) (hl : C.Live tx)
    (ht : C.th 1 = some { st := .run (0 : Nat) })
    (h10 : (tso.view C.ms 1).permits .write 10 = true)
    (h11 : (tso.view C.ms 1).permits .write 11 = true) :
    MtStep tx tso txP (Base.none Unit) C
      { C with
        th := setTh C.th 1 { st := .run (1 : Nat) }
        ms := { C.ms with
          buf := upd C.ms.buf 1
            (C.ms.buf 1 ++ writesOf [stEv, stEv'] (set1 11 (set1 10 (tso.view C.ms 1)))) } } :=
  MtStep.user (C := C) (t := 1) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
    (s' := (1 : Nat)) (es := some [stEv, stEv']) (m := set1 11 (set1 10 (tso.view C.ms 1))) hl
    ht rfl (TxStep.store h10 h11) ⟨overlay_regions _ _, by simp [barrier, stEv, stEv']⟩

/-- Thread `2`'s call, with its buffer drained, seeing address `10` but not `11` hold `1`: it
returns `1` and goes to pc `2`. -/
theorem txCall_step (C : MtCfg tx.St Unit tso.S) (hl : C.Live tx)
    (ht : C.th 2 = some { st := .run (0 : Nat) }) (hy : C.ms.buf 2 = [])
    (h : Is1 C.ms.mem 10 ∧ ¬ Is1 C.ms.mem 11) :
    MtStep tx tso txP (Base.none Unit) C
      { C with
        th := setTh C.th 2 { st := .run (2 : Nat) }
        ms := { C.ms with mem := C.ms.mem } } :=
  MtStep.prim (C := C) (t := 2) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
    (k := fun w => if w = 0 then (1 : Nat) else (2 : Nat)) (sp := spTorn) (ret := 1)
    (sh2 := C.sh tso) hl ht rfl hy TxStep.call rfl trivial
    ⟨by simp [MtCfg.sh, tso, h], rfl⟩

/-- **The non-SC run**: thread `1`'s two-byte step goes to its buffer; the first byte is
flushed; thread `2`'s call sees the step half done; the second byte is flushed. -/
theorem tx_tso : ∃ c, MtReach tx tso txP (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
    c.th 1 = some { st := .run (1 : Nat) } ∧ c.th 2 = some { st := .run (2 : Nat) } := by
  refine ⟨_, (((Relation.ReflTransGen.single
    (txStore_step cxC0.toTso ⟨rfl, rfl⟩ rfl rfl rfl)).tail
    (MtStep.flush ⟨1, _, _, rfl, rfl⟩)).tail
    (txCall_step _ ⟨rfl, rfl⟩ rfl rfl ?_)).tail
    (MtStep.flush ⟨1, _, [], rfl, rfl⟩),
    fun t => ?_, rfl, rfl⟩
  · simp [Is1, tso, overlay, writesOf, stEv, set1, Kind.writes, Memory.install,
      cxC0, MtCfg.toTso, m0, Std.ExtHashMap.getD_insert]
  · by_cases h : t = 1
    · subst h; simp [upd]
    · simp [upd, h, cxC0, MtCfg.toTso]

/-! ## The ghost process -/

theorem readSet_ld' (a : Nat) : readSet [ldEv'] a ↔ a = 10 := by
  simp [readSet, ldEv', Event.Covers, Kind.reads]; omega

theorem writeSet_ld' (a : Nat) : ¬ writeSet [ldEv'] a := by simp [writeSet, ldEv', Kind.writes]

theorem gx_evLocal : EvLocal gx := by
  intro t s m g s' es m' hs n hn
  change GxStep t s m g (.step s' (some es) m') at hs
  have hnil : ∀ a, ¬ writeSet ([] : List Event) a := fun a h => by simp [writeSet] at h
  cases hs with
  | store hp =>
    refine ⟨set1 10 n, .store (by unfold Memory.permits; rw [← hn.1]; exact hp), ?_⟩
    refine ⟨rfl, rfl, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [(writeSet_st a).1 ha, set1_get, set1_get]; simp
    · exact set1_ne _ (fun h => ha ((writeSet_st a).2 h))
    · exact set1_ne _ (fun h => ha ((writeSet_st a).2 h))
    · rw [(writeSet_st a).1 ha, set1_get]; exact ⟨hp, rfl⟩
  | peek0 =>
    exact ⟨n, .peek0, rfl, rfl, fun a ha => absurd ha (hnil a), fun _ _ => rfl, fun _ _ => rfl,
      fun a ha => absurd ha (hnil a)⟩
  | peek1 h =>
    exact ⟨n, .peek1 h, rfl, rfl, fun a ha => absurd ha (hnil a), fun _ _ => rfl,
      fun _ _ => rfl, fun a ha => absurd ha (hnil a)⟩
  | load0 h =>
    have h10 := hn.2 10 ((readSet_ld' 10).2 rfl)
    refine ⟨n, .load0 (fun h' => h (by unfold Is1 at h' ⊢; rw [h10]; exact h')), ?_⟩
    exact ⟨rfl, rfl, fun a ha => absurd ha (writeSet_ld' a), fun _ _ => rfl, fun _ _ => rfl,
      fun a ha => absurd ha (writeSet_ld' a)⟩
  | load1 h =>
    have h10 := hn.2 10 ((readSet_ld' 10).2 rfl)
    refine ⟨n, .load1 (by unfold Is1 at h ⊢; rw [← h10]; exact h), ?_⟩
    exact ⟨rfl, rfl, fun a ha => absurd ha (writeSet_ld' a), fun _ _ => rfl, fun _ _ => rfl,
      fun a ha => absurd ha (writeSet_ld' a)⟩

theorem gx_syncLocal : SyncLocal gx gxP := by
  intro t r s m g o hs ho n _
  change GxStep t s m g o at hs
  cases hs with
  | call => exact .call
  | _ => exact ho.elim

theorem gx_primFp : PrimFp gxP := by
  intro p sp hp
  simp only [gxP] at hp
  split at hp
  · cases hp
    refine ⟨⟨fun t args sh ret sh2 hpost => ?_, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ _ => Iff.rfl⟩
    obtain ⟨-, rfl⟩ := hpost
    exact ⟨rfl, fun _ _ => rfl⟩
  · cases hp

theorem gx_primRead : PrimRead gxP := by
  intro p sp hp t args sh sh' ret sh2 hps hg _ _ _ h
  simp only [gxP] at hp
  split at hp
  · cases hp
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨{ sh' with g := 1 }, ⟨rfl, rfl⟩, hps, rfl, fun _ h => h.elim⟩
  · cases hp

theorem gx_not_primGhost : ¬ PrimGhost gxP := by
  intro h
  have := h 0 spSet (by simp [gxP]) 0 [] ⟨m0, {}, 0, true⟩ 0 _ ⟨rfl, rfl⟩
  cases this

theorem gx_not_ghostFree : ¬ GhostFree gx := by
  intro h
  have := h 1 (1 : Nat) m0 0 1 _ (GxStep.peek0 (m := m0)) (by simp [UOut.Buffered, barrier])
  cases this

/-- The ghost process takes only plain steps and primitive calls. -/
theorem gx_kind {t s : Nat} {m : Memory} {g : Nat} {o : UOut Nat Nat} (h : GxStep t s m g o) :
    (∃ s' es m', o = .step s' es m') ∨ ∃ p args k, o = .prim p args k := by
  cases h <;> simp

/-- What every SC-reachable configuration of the ghost process satisfies: thread `1` past its
store only once address `10` holds `1`; thread `2` past its call only once the ghost is `1`;
and never both threads at pc `2`. -/
def GxInv (C : MtCfg gx.St Nat sc.S) : Prop :=
  ∃ p1 p2 : Nat, C.th = thf p1 p2 ∧ (1 ≤ p1 → Is1 C.ms 10) ∧ (1 ≤ p2 → C.g = 1) ∧
    (p1 = 2 → p2 ≠ 2)

theorem gxInv_step {C C' : MtCfg gx.St Nat sc.S} (h : GxInv C)
    (hs : MtStep gx sc gxP (Base.none Nat) C C') : GxInv C' := by
  obtain ⟨p1, p2, hth, h1, h2, h12⟩ := h
  cases hs with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    change ms' = m at hm
    subst hm
    rw [hth] at ht
    change GxStep t s C.ms C.g (.step s' es _) at hs
    obtain ⟨g, hg⟩ : ∃ g, C.g = g := ⟨_, rfl⟩
    rw [hg] at hs
    have hp2 : g = 0 → p2 = 0 := fun h0 => by
      by_contra hne; have := h2 (by omega); omega
    cases hs with
    | store =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        exact ⟨1, p2, by rw [hth]; exact setTh_thf1 .., fun _ => is1_set1.2 (.inl rfl), h2,
          by omega⟩
      · cases h
    | peek0 =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        exact ⟨2, p2, by rw [hth]; exact setTh_thf1 .., fun _ => h1 (by omega), h2,
          fun _ => by have := hp2 rfl; omega⟩
      · cases h
    | peek1 =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        exact ⟨3, p2, by rw [hth]; exact setTh_thf1 .., fun _ => h1 (by omega), h2, by omega⟩
      · cases h
    | load0 h =>
      obtain ⟨h', -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h'
      · cases hr
        exact ⟨p1, 2, by rw [hth]; exact setTh_thf2 .., h1, fun _ => h2 (by omega),
          fun hp1 => absurd (h1 (by omega)) h⟩
    | load1 h =>
      obtain ⟨h', -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h'
      · cases hr
        exact ⟨p1, 3, by rw [hth]; exact setTh_thf2 .., h1, fun _ => h2 (by omega), by omega⟩
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    rw [hth] at ht
    change GxStep t s C.ms C.g (.prim p args k) at hs
    obtain ⟨g, hg⟩ : ∃ g, C.g = g := ⟨_, rfl⟩
    rw [hg] at hs
    cases hs with
    | call =>
      obtain ⟨h', -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h'
      · cases hr
        simp only [gxP, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        obtain ⟨rfl, rfl⟩ := hpost
        exact ⟨p1, 1, by rw [hth]; exact setTh_thf2 .., h1, fun _ => rfl, by omega⟩
  | lib hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | gettid hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | setTid hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | futexBlock hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | futexAgain hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | futexWake hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | clone hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | exitClear hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | exitPlain hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | exitGroup hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | base hl ht hr hy hs =>
    rcases gx_kind hs with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | spurious hl ht hr =>
    rw [hth] at ht
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := thf_eq ht <;> cases hr
  | flush hf => exact hf.elim

theorem gxInv_reach {C : MtCfg gx.St Nat sc.S} (h : MtReach gx sc gxP (Base.none Nat) gxC0 C) :
    GxInv C := by
  induction h with
  | refl => exact ⟨0, 0, rfl, by omega, by omega, by omega⟩
  | tail _ hs ih => exact gxInv_step ih hs

theorem gx_not_sc : ¬ ∃ C, MtReach gx sc gxP (Base.none Nat) gxC0 C ∧
    C.th 1 = some { st := .run (2 : Nat) } ∧ C.th 2 = some { st := .run (2 : Nat) } := by
  rintro ⟨C, hC, h1, h2⟩
  obtain ⟨p1, p2, hth, -, -, h12⟩ := gxInv_reach hC
  rw [hth] at h1 h2
  obtain ⟨-, h1⟩ | ⟨h, -⟩ := thf_eq h1
  · obtain ⟨h, -⟩ | ⟨-, h2⟩ := thf_eq h2
    · cases h
    · cases h1; cases h2; exact h12 rfl rfl
  · cases h

/-- A thread's next action touches address `10` at most, thread `1` only when the ghost is
`0`, thread `2` only at pc `1`. -/
theorem gx_touch {t s : Nat} {m : Memory} {g : Nat} {o : UOut Nat Nat} (h : GxStep t s m g o)
    (r : TRec Nat) {a : Nat} (ha : o.Touches gxP r a) :
    (t = 1 ∧ g = 0) ∨ (t = 2 ∧ s = 1) := by
  cases h <;> simp_all [UOut.Writes, UOut.Touches, gxP, spSet, writeSet, readSet]

theorem gx_raceFree : RaceFree gx gxP (Base.none Nat) gxC0 := by
  rintro C hC ⟨t, u, r, r', s, s', o, o', htu, ht, hr, hu, hr', hs, hs', -, a, hc⟩
  obtain ⟨p1, p2, hth, -, h2, -⟩ := gxInv_reach hC
  rw [hth] at ht hu
  have hb : o.Touches gxP r a ∧ o'.Touches gxP r' a := by
    rcases hc with ⟨hw, h'⟩ | ⟨hw, h'⟩
    exacts [⟨.inl hw, h'⟩, ⟨h', .inl hw⟩]
  have pc2 : ∀ {v w q}, thf p1 p2 v = some q → q.st = .run w → v = 2 → w = p2 :=
    fun hv hq h => by
      obtain ⟨h', -⟩ | ⟨-, rfl⟩ := thf_eq hv
      · omega
      · cases hq; rfl
  rcases gx_touch hs r hb.1 with ⟨rfl, hg⟩ | ⟨rfl, rfl⟩ <;>
    rcases gx_touch hs' r' hb.2 with ⟨rfl, hg'⟩ | ⟨rfl, rfl⟩
  · exact htu rfl
  · have := h2 (by have := pc2 hu hr' rfl; omega); omega
  · have := h2 (by have := pc2 ht hr rfl; omega); omega
  · exact htu rfl

section

/-- A buffered plain step of thread `t` from pc `p` to pc `q` that writes nothing. -/
theorem gxNoWrite_step (C : MtCfg gx.St Nat tso.S) (hl : C.Live gx) {t p q : Nat}
    (ht : C.th t = some { st := .run p }) {es : List Event} (hb : barrier es = false)
    (hw : writesOf es (tso.view C.ms t) = [])
    (hs : GxStep t p (tso.view C.ms t) C.g (.step q (some es) (tso.view C.ms t))) :
    MtStep gx tso gxP (Base.none Nat) C { C with th := setTh C.th t { st := .run q } } := by
  have := MtStep.user (U := gx) (M := tso) (P := gxP) (base := Base.none Nat) (C := C) (t := t)
    (r := { st := .run p }) (s := p) (s' := q) (es := some es) (m := tso.view C.ms t)
    (ms' := { C.ms with buf := upd C.ms.buf t (C.ms.buf t ++ writesOf es (tso.view C.ms t)) })
    hl ht rfl hs ⟨overlay_regions _ _, by simp [hb]⟩
  have hu : upd C.ms.buf t (C.ms.buf t ++ writesOf es (tso.view C.ms t)) = C.ms.buf := by
    funext v; simp [upd, hw]; intro h; subst h; rfl
  rw [hu] at this
  exact this

/-- Thread `2`'s call, with its buffer drained: it sets the ghost to `1` and goes to pc `1`. -/
theorem gxCall_step (C : MtCfg gx.St Nat tso.S) (hl : C.Live gx)
    (ht : C.th 2 = some { st := .run (0 : Nat) }) (hy : C.ms.buf 2 = []) :
    MtStep gx tso gxP (Base.none Nat) C
      { C with
        th := setTh C.th 2 { st := .run (1 : Nat) }
        ms := { C.ms with mem := C.ms.mem }
        g := 1 } :=
  MtStep.prim (C := C) (t := 2) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
    (k := fun _ => (1 : Nat)) (sp := spSet) (ret := 0) (sh2 := { C.sh tso with g := 1 }) hl ht
    rfl hy GxStep.call rfl trivial ⟨rfl, rfl⟩

end

/-- **The non-SC run**: thread `1` stores (buffered) and sees the ghost `0`; thread `2` sets
the ghost and loads address `10` while the store is still buffered; the buffer drains. -/
theorem gx_tso : ∃ c, MtReach gx tso gxP (Base.none Nat) gxC0.toTso c ∧ c.Drained ∧
    c.th 1 = some { st := .run (2 : Nat) } ∧ c.th 2 = some { st := .run (2 : Nat) } := by
  have s1 := MtStep.user (U := gx) (M := tso) (P := gxP) (base := Base.none Nat)
    (C := gxC0.toTso) (t := 1) (r := { st := .run (0 : Nat) }) (s := (0 : Nat)) (s' := (1 : Nat))
    (es := some [stEv]) (m := set1 10 m0)
    (ms' := { gxC0.toTso.ms with
      buf := upd gxC0.toTso.ms.buf 1 (gxC0.toTso.ms.buf 1 ++ writesOf [stEv] (set1 10 m0)) })
    ⟨rfl, rfl⟩ rfl rfl (GxStep.store rfl) ⟨rfl, by simp [barrier, stEv]⟩
  refine ⟨_, ((((Relation.ReflTransGen.single s1).tail
    (gxNoWrite_step _ ⟨rfl, rfl⟩ (t := 1) (p := 1) (q := 2) rfl (es := []) rfl rfl
      GxStep.peek0)).tail
    (gxCall_step _ ⟨rfl, rfl⟩ rfl rfl)).tail
    (gxNoWrite_step _ ⟨rfl, rfl⟩ (t := 2) (p := 1) (q := 2) rfl (es := [ldEv'])
      (by simp [barrier, ldEv']) (by simp [writesOf, ldEv', Kind.writes]) (GxStep.load0 (by
        simp [Is1, tso, overlay, upd, gxC0, MtCfg.toTso, m0])))).tail
    (MtStep.flush ⟨1, _, [], rfl, rfl⟩), fun t => ?_, rfl, rfl⟩
  by_cases h : t = 1
  · subst h; simp [upd]
  · simp [upd, h, gxC0, MtCfg.toTso]

/-! ## The torn plain read -/

theorem readSet_ty (a : Nat) : readSet [ldEv', ldEv11] a ↔ a = 10 ∨ a = 11 := by
  simp [readSet, ldEv', ldEv11, Event.Covers, Kind.reads]
  constructor <;> intro h <;> omega

theorem writeSet_ty (a : Nat) : ¬ writeSet [ldEv', ldEv11] a := by
  simp [writeSet, ldEv', ldEv11, Kind.writes]

theorem ty_evLocal : EvLocal ty := by
  intro t s m g s' es m' hs n hn
  change TyStep t s m g (.step s' (some es) m') at hs
  cases hs with
  | store h10 h11 =>
    have hr : ∀ a, m.permits .write a = n.permits .write a := fun a => by
      unfold Memory.permits; rw [hn.1]
    refine ⟨set1 11 (set1 10 n), .store (by rw [← hr]; exact h10) (by rw [← hr]; exact h11),
      ?_⟩
    refine ⟨rfl, rfl, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · simp [set2_get, (writeSet_st2 a).1 ha]
    · have : ¬ (a = 10 ∨ a = 11) := fun h => ha ((writeSet_st2 a).2 h)
      simp only [set2_get, this, ↓reduceIte]
    · have : ¬ (a = 10 ∨ a = 11) := fun h => ha ((writeSet_st2 a).2 h)
      simp only [set2_get, this, ↓reduceIte]
    · simp only [set2_get, (writeSet_st2 a).1 ha, ↓reduceIte, Option.isSome_some, and_true]
      rcases (writeSet_st2 a).1 ha with rfl | rfl
      · exact h10
      · exact h11
  | peek h10 h11 =>
    have e10 := hn.2 10 ((readSet_ty 10).2 (.inl rfl))
    have e11 := hn.2 11 ((readSet_ty 11).2 (.inr rfl))
    refine ⟨n, .peek (by unfold Is1 at h10 ⊢; rw [← e10]; exact h10)
      (by unfold Is1 at h11 ⊢; rw [← e11]; exact h11), ?_⟩
    exact ⟨rfl, rfl, fun a ha => absurd ha (writeSet_ty a), fun _ _ => rfl, fun _ _ => rfl,
      fun a ha => absurd ha (writeSet_ty a)⟩

theorem ty_syncLocal : SyncLocal ty tyP := by
  intro t r s m g o hs ho n _
  change TyStep t s m g o at hs
  cases hs <;> exact ho.elim

theorem ty_primFp : PrimFp tyP := fun _ _ hp => by cases hp

theorem ty_primRead : PrimRead tyP := fun _ _ hp => by cases hp

theorem ty_primGhost : PrimGhost tyP := fun _ _ hp => by cases hp

theorem ty_ghostFree : GhostFree ty := by
  intro t s m g g' o hs _
  cases g; cases g'; exact hs

/-- What every SC-reachable configuration of the torn plain-read process satisfies: thread `2`
is still at pc `0`, and address `10` holds `1` only if address `11` does. -/
def TyInv (C : MtCfg ty.St Unit sc.S) : Prop :=
  ∃ p1 : Nat, C.th = thf p1 0 ∧ (Is1 C.ms 10 → Is1 C.ms 11)

theorem tyInv_step {C C' : MtCfg ty.St Unit sc.S} (h : TyInv C)
    (hs : MtStep ty sc tyP (Base.none Unit) C C') : TyInv C' := by
  obtain ⟨p1, hth, h1⟩ := h
  cases hs with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    change ms' = m at hm
    subst hm
    rw [hth] at ht
    change TyStep t s C.ms () (.step s' es _) at hs
    cases hs with
    | store =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        exact ⟨1, by rw [hth]; exact setTh_thf1 .., fun _ => is1_set1.2 (.inl rfl)⟩
      · cases h
    | peek h10 h11 => exact absurd (h1 h10) h11
  | prim hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | lib hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | gettid hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | setTid hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | futexBlock hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | futexAgain hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | futexWake hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | clone hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | exitClear hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | exitPlain hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | exitGroup hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | base hl ht hr hy hs => change TyStep _ _ _ _ _ at hs; cases hs
  | spurious hl ht hr =>
    rw [hth] at ht
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := thf_eq ht <;> cases hr
  | flush hf => exact hf.elim

theorem tyInv_reach {C : MtCfg ty.St Unit sc.S} (h : MtReach ty sc tyP (Base.none Unit) cxC0 C) :
    TyInv C := by
  induction h with
  | refl => exact ⟨0, rfl, fun h => absurd h (not_is1_m0 10)⟩
  | tail _ hs ih => exact tyInv_step ih hs

/-- In an SC-reachable configuration, only thread `1` has a next action. -/
theorem ty_only1 {C : MtCfg ty.St Unit sc.S} (hC : MtReach ty sc tyP (Base.none Unit) cxC0 C)
    {t : Nat} {r : TRec Nat} {s : Nat} {o : UOut Nat Unit} (ht : C.th t = some r)
    (hr : r.st = .run s) (hs : TyStep t s C.ms () o) : t = 1 := by
  obtain ⟨p1, hth, h1⟩ := tyInv_reach hC
  cases hs with
  | store => rfl
  | peek h10 h11 => exact absurd (h1 h10) h11

theorem ty_raceFree : RaceFree ty tyP (Base.none Unit) cxC0 := by
  rintro C hC ⟨t, u, r, r', s, s', o, o', htu, ht, hr, hu, hr', hs, hs', -⟩
  exact htu ((ty_only1 hC ht hr hs).trans (ty_only1 hC hu hr' hs').symm)

theorem ty_not_sc : ¬ ∃ C, MtReach ty sc tyP (Base.none Unit) cxC0 C ∧
    C.th 2 = some { st := .run (2 : Nat) } := by
  rintro ⟨C, hC, h2⟩
  obtain ⟨p1, hth, -⟩ := tyInv_reach hC
  rw [hth] at h2
  obtain ⟨h, -⟩ | ⟨-, h2⟩ := thf_eq h2
  · cases h
  · cases h2

/-- Thread `2`'s plain step, seeing address `10` but not `11` hold `1`: it goes to pc `2` and
buffers nothing. -/
theorem tyPeek_step (C : MtCfg ty.St Unit tso.S) (hl : C.Live ty)
    (ht : C.th 2 = some { st := .run (0 : Nat) })
    (h10 : Is1 (tso.view C.ms 2) 10) (h11 : ¬ Is1 (tso.view C.ms 2) 11) :
    MtStep ty tso tyP (Base.none Unit) C
      { C with
        th := setTh C.th 2 { st := .run (2 : Nat) }
        ms := { C.ms with
          buf := upd C.ms.buf 2 (C.ms.buf 2 ++ writesOf [ldEv', ldEv11] (tso.view C.ms 2)) } } :=
  MtStep.user (C := C) (t := 2) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
    (s' := (2 : Nat)) (es := some [ldEv', ldEv11]) (m := tso.view C.ms 2) hl ht rfl
    (TyStep.peek h10 h11) ⟨overlay_regions _ _, by simp [barrier, ldEv', ldEv11]⟩

/-- **The non-SC run**: thread `1`'s two-byte step goes to its buffer; the first byte is
flushed; thread `2`'s plain step sees the step half done; the second byte is flushed. -/
theorem ty_tso : ∃ c, MtReach ty tso tyP (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
    c.th 2 = some { st := .run (2 : Nat) } := by
  have s1 := MtStep.user (U := ty) (M := tso) (P := tyP) (base := Base.none Unit)
    (C := cxC0.toTso) (t := 1) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
    (s' := (1 : Nat)) (es := some [stEv, stEv']) (m := set1 11 (set1 10 m0))
    (ms' := { cxC0.toTso.ms with
      buf := upd cxC0.toTso.ms.buf 1
        (cxC0.toTso.ms.buf 1 ++ writesOf [stEv, stEv'] (set1 11 (set1 10 m0))) })
    ⟨rfl, rfl⟩ rfl rfl (TyStep.store rfl rfl) ⟨rfl, by simp [barrier, stEv, stEv']⟩
  have s2 := (Relation.ReflTransGen.single s1).tail (MtStep.flush ⟨1, _, _, rfl, rfl⟩)
  refine ⟨_, (s2.tail (tyPeek_step _ ⟨rfl, rfl⟩ rfl ?_ ?_)).tail
    (MtStep.flush ⟨1, _, [], rfl, rfl⟩), fun t => ?_, rfl⟩
  · simp [Is1, tso, overlay, upd, writesOf, stEv, stEv', set1, Kind.writes, Memory.install,
      cxC0, MtCfg.toTso, m0, Std.ExtHashMap.getD_insert]
  · simp [Is1, tso, overlay, upd, writesOf, stEv, stEv', set1, Kind.writes, Memory.install,
      cxC0, MtCfg.toTso, m0, Std.ExtHashMap.getD_insert]
  · by_cases h : t = 1
    · subst h; simp [upd]
    · by_cases h2 : t = 2
      · subst h2; simp [upd, writesOf, ldEv', ldEv11, Kind.writes, cxC0, MtCfg.toTso]
      · simp [upd, h, h2, cxC0, MtCfg.toTso]

end Silmaril.Proofs.Process.Mt.Sync.Counter