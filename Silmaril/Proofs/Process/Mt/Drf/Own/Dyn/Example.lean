module

public import Silmaril.Process.Mt.Drf.Own.Dyn.Example.Defs
import Silmaril.Proofs.Process.Mt.Drf.Own.Dyn

/-!
# Ownership transfer through a release and an acquire (proofs)

The header is `Silmaril/Process/Mt/Drf/Own/Dyn/Example/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Own.Dyn.Example

open Silmaril.Process (Memory Byte)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own
open Silmaril.Process.Mt.Own.Dyn.Example
open Silmaril.Proofs.Process.Mt.Own
open Silmaril.X86.MemEvent (Event Kind writeSet)

/-! ## Bytes -/

theorem setb_get (a b : Nat) (v : Byte) (m : Memory) :
    (setb a v m).bytes[b]? = if a = b then some v else m.bytes[b]? := by
  simp [setb, Memory.install, Std.ExtHashMap.getElem?_insert]

theorem setb_ne {a b : Nat} {v : Byte} (m : Memory) (h : b ≠ a) :
    (setb a v m).bytes[b]? = m.bytes[b]? := by
  rw [setb_get]; simp [Ne.symm h]

theorem writeSet_st (a : Nat) : writeSet [stEv] a ↔ a = 10 := by
  simp [writeSet, stEv, Silmaril.X86.MemEvent.Event.Covers, Kind.writes]; omega

theorem setb_writes (v : Byte) (m : Memory) : overlay m (writesOf [stEv] (setb 10 v m)) = setb 10 v m := by
  simp [writesOf, stEv, setb, overlay, Memory.install, Kind.writes]

/-- A store at address `10`, replayed from a memory that agrees off `B ∌ 10`. -/
theorem setb_frame {B : Nat → Prop} {m n : Memory} {a : Nat} {v : Byte} (h : AgreeOff B n m)
    (hB : ¬ B a) : MemFrame B m n (setb a v m) (setb a v n) := by
  refine ⟨⟨h.1.symm, fun b hb => ?_⟩, fun b hb => setb_ne _ ?_, fun b hb => setb_ne _ ?_⟩
  · rw [setb_get, setb_get]; split
    · rfl
    · exact (h.2 b hb).symm
  all_goals rintro rfl; exact hB hb

theorem permits_agree {B : Nat → Prop} {m n : Memory} (h : AgreeOff B m n) {a : Nat}
    (hp : n.permits .write a = true) : m.permits .write a = true := by
  unfold Memory.permits at hp ⊢; rw [← h.1]; exact hp

/-! ## The thread table -/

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

/-! ## SC runs -/

/-- What every SC-reachable configuration satisfies: both threads running; thread `2` is past
its `acquire` only once thread `1` has released, and the flag is set only then. -/
def Inv (A : MtCfg tr.St Unit sc.S) : Prop :=
  ∃ p1 p2 : Nat, A.th = thf p1 p2 ∧ (1 ≤ p2 → p1 = 2) ∧ (A.ms.bytes[20]? = some 1 → p1 = 2)

theorem inv_init : Inv trC0 := ⟨0, 0, rfl, by omega, by simp [trC0, m0]⟩

theorem trP_eq {p : Nat} {sp : PrimSpec Unit} (h : trP p = some sp) :
    (p = 0 ∧ sp = spRelease) ∨ (p = 1 ∧ sp = spAcquire) := by
  unfold trP at h; split at h
  · exact .inl ⟨by assumption, (Option.some.inj h).symm⟩
  · split at h
    · exact .inr ⟨by assumption, (Option.some.inj h).symm⟩
    · cases h

theorem inv_step {A A' : MtCfg tr.St Unit sc.S} (h : Inv A)
    (hs : MtStep tr sc trP (Base.none Unit) A A') : Inv A' := by
  obtain ⟨p1, p2, hth, h2, hf⟩ := h
  cases hs with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    change ms' = m at hm
    subst hm
    rw [hth] at ht
    change TrStep t s A.ms () (.step s' es _) at hs
    cases hs with
    | store1 =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        refine ⟨1, p2, by rw [hth]; exact setTh_thf1 .., fun h => absurd (h2 h) (by omega),
          fun h => absurd (hf ?_) (by omega)⟩
        exact (setb_ne (v := 1) (a := 10) (b := 20) A.ms (by decide)).symm.trans h
      · cases h
    | store2 =>
      obtain ⟨h, -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h
      · cases hr
        refine ⟨p1, 2, by rw [hth]; exact setTh_thf2 .., fun _ => h2 (by omega), fun h => hf ?_⟩
        exact (setb_ne (v := 2) (a := 10) (b := 20) A.ms (by decide)).symm.trans h
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    rw [hth] at ht
    change TrStep t s A.ms () (.prim p args k) at hs
    cases hs with
    | release =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        obtain ⟨-, rfl⟩ | ⟨h, -⟩ := trP_eq hp
        · obtain ⟨rfl, rfl⟩ := hpost
          exact ⟨2, p2, by rw [hth]; exact setTh_thf1 .., fun _ => rfl, fun _ => rfl⟩
        · cases h
      · cases h
    | acquire =>
      obtain ⟨h, -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h
      · cases hr
        obtain ⟨h, -⟩ | ⟨-, rfl⟩ := trP_eq hp
        · cases h
        · obtain ⟨rfl, hfl, rfl⟩ := hpost
          exact ⟨p1, 1, by rw [hth]; exact setTh_thf2 .., fun _ => hf hfl, hf⟩
  | lib hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | gettid hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | setTid hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | futexBlock hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | futexAgain hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | futexWake hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | clone hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | exitClear hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | exitPlain hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | exitGroup hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | base hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | spurious hl ht hr =>
    rw [hth] at ht
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := thf_eq ht <;> cases hr
  | flush hf => exact hf.elim

theorem inv_reach {A : MtCfg tr.St Unit sc.S}
    (h : MtReach tr sc trP (Base.none Unit) trC0 A) : Inv A := by
  induction h with
  | refl => exact inv_init
  | tail _ hs ih => exact inv_step ih hs

/-- A thread at its store owns byte `10`. -/
theorem own_store {A : MtCfg tr.St Unit sc.S} (hA : MtReach tr sc trP (Base.none Unit) trC0 A)
    {t : Nat} {r : TRec Nat} {s : Nat} (ht : A.th t = some r) (hr : r.st = .run s) {m : Memory}
    {s' : Nat} {es : Option (List Event)} {m' : Memory} (hs : TrStep t s m () (.step s' es m')) :
    trOwn A t 10 ∧ es = some [stEv] := by
  obtain ⟨p1, p2, hth, h2, -⟩ := inv_reach hA
  have ht' := ht; rw [hth] at ht'
  cases hs with
  | store1 =>
    obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht'
    · cases hr
      refine ⟨⟨rfl, .inl ⟨rfl, fun h => ?_⟩⟩, rfl⟩
      unfold Released at h; rw [ht] at h; cases h
    · cases h
  | store2 =>
    obtain ⟨h, -⟩ | ⟨-, rfl⟩ := thf_eq ht'
    · cases h
    · cases hr
      refine ⟨⟨rfl, .inr ⟨rfl, ?_⟩⟩, rfl⟩
      show A.th 1 = _
      rw [hth, h2 (by omega)]; rfl

theorem own_disj {A : MtCfg tr.St Unit sc.S} {t u a : Nat} (h1 : trOwn A t a) (h2 : trOwn A u a) :
    t = u := by
  obtain ⟨-, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := h1 <;> obtain ⟨-, ⟨rfl, h'⟩ | ⟨rfl, h'⟩⟩ := h2 <;>
    first | rfl | exact absurd h' h | exact absurd h h'

theorem others_10 {A : MtCfg tr.St Unit sc.S} {t a : Nat} (h : Others (trOwn A) t a) : a = 10 :=
  let ⟨_, _, h, _⟩ := h; h

/-- A step from a configuration where thread `1` has released keeps it released. -/
theorem released_step {A A' : MtCfg tr.St Unit sc.S}
    (hs : MtStep tr sc trP (Base.none Unit) A A') (h : Released A) : Released A' := by
  unfold Released at h ⊢
  have key : ∀ {t : Nat} {r : TRec Nat} {s : Nat} {o : UOut Nat Unit},
      A.th t = some r → r.st = .run s → TrStep t s A.ms () o → t ≠ 1 := by
    rintro t r s o ht hr hs rfl
    rw [h] at ht; cases ht; cases hr
    cases hs
  cases hs with
  | user hl ht hr hs => exact (setTh_ne (key ht hr hs).symm).trans h
  | prim hl ht hr hy hs => exact (setTh_ne (key ht hr hs).symm).trans h
  | lib hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | gettid hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | setTid hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | futexBlock hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | futexAgain hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | futexWake hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | clone hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | exitClear hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | exitPlain hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | exitGroup hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | base hl ht hr hy hs => change TrStep _ _ _ _ _ at hs; cases hs
  | @spurious t r a k hl ht hr =>
    have : t ≠ 1 := by rintro rfl; rw [h] at ht; cases ht; cases hr
    exact (setTh_ne this.symm).trans h
  | flush hf => exact hf.elim

/-! ## The fragment -/

theorem trDDisc : DDisc tr trP (Base.none Unit) trC0 trOwn where
  disj _ _ _ _ _ := own_disj
  keep := by
    intro A A' _ hs u r s _ _ hu a ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inl ⟨rfl, fun h' => h (by unfold Released at h' ⊢; rwa [hu] at h')⟩
    · exact .inr ⟨rfl, released_step hs h⟩
  plain := by
    intro A hA t r s ht hr s' es n' hs _ a ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine .inl ⟨rfl, fun h' => ?_⟩
      change TrStep 1 s A.ms () _ at hs
      unfold Released at h'
      simp only [setTh, upd_self] at h'
      cases hs with
      | store1 => cases h'
    · exact .inr ⟨rfl, show setTh A.th 2 { r with st := .run s' } 1 = _ from
      (setTh_ne (by decide)).trans h⟩
  plainOk := by
    intro t s m g s' es m' hs
    cases hs with
    | store1 => exact ⟨rfl, fun es' he _ => by cases he; exact setb_writes 1 m⟩
    | store2 => exact ⟨rfl, fun es' he _ => by cases he; exact setb_writes 2 m⟩
  wr := by
    intro A hA t r s ht hr m _ s' es m' hs _ a ha
    obtain ⟨ho, he⟩ := own_store hA ht hr hs
    cases he
    rwa [(writeSet_st a).1 ha]
  step := by
    intro A hA t r s ht hr m hm s' es m' hs
    obtain ⟨ho, -⟩ := own_store hA ht hr hs
    have hB : ¬ Others (trOwn A) t 10 := fun ⟨u, hu, h⟩ => hu (own_disj h ho)
    cases hs with
    | store1 hp => exact ⟨_, .store1 (permits_agree hm hp), setb_frame hm hB⟩
    | store2 hp => exact ⟨_, .store2 (permits_agree hm hp), setb_frame hm hB⟩
  lib := by
    intro A _ t r s _ _ m _ s' m' g' hs
    cases hs
  ctl := by
    intro A _ t r s _ _ m _ o hc hs
    cases hs
    · exact hc.elim
    · exact .release
    · exact .acquire
    · exact hc.elim
  kern := by
    intro A _ t r s _ _ nr args k ch hs
    cases hs
  pre := by
    intro A _ t p sp hp args m _
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := trP_eq hp <;> exact Iff.rfl
  post := by
    intro A _ t p sp hp args m hm ret sh2 hpost
    have h20 : ¬ Others (trOwn A) t 20 := fun h => by have := others_10 h; omega
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := trP_eq hp
    · obtain ⟨rfl, rfl⟩ := hpost
      exact ⟨{ A.sh sc with mem := setb 20 1 A.ms }, ⟨rfl, rfl⟩, rfl, rfl,
        setb_frame hm h20⟩
    · obtain ⟨rfl, hfl, rfl⟩ := hpost
      refine ⟨A.sh sc, ⟨rfl, ?_, rfl⟩, rfl, rfl, ⟨agreeOff_symm hm, fun _ _ => rfl, fun _ _ => rfl⟩⟩
      show A.ms.bytes[20]? = _
      rw [← hfl]; exact (hm.2 20 h20).symm
  base := by
    intro A _ t nr args m _ ret m' g' hb
    exact hb.elim

/-! ## Runs, under any memory system -/

section
variable (M : MemSys)

theorem store1_step (C : MtCfg tr.St Unit M.S) (hl : C.Live tr)
    (ht : C.th 1 = some { st := .run (0 : Nat) }) (hp : (M.view C.ms 1).permits .write 10 = true)
    {ms' : M.S} (hm : M.user 1 (some [stEv]) C.ms (setb 10 1 (M.view C.ms 1)) ms') :
    MtStep tr M trP (Base.none Unit) C
      { C with th := setTh C.th 1 { st := .run (1 : Nat) }, ms := ms' } :=
  MtStep.user (C := C) (t := 1) (r := { st := .run (0 : Nat) }) (s := (0 : Nat)) (s' := (1 : Nat))
    hl ht rfl (TrStep.store1 hp) hm

theorem store2_step (C : MtCfg tr.St Unit M.S) (hl : C.Live tr)
    (ht : C.th 2 = some { st := .run (1 : Nat) }) (hp : (M.view C.ms 2).permits .write 10 = true)
    {ms' : M.S} (hm : M.user 2 (some [stEv]) C.ms (setb 10 2 (M.view C.ms 2)) ms') :
    MtStep tr M trP (Base.none Unit) C
      { C with th := setTh C.th 2 { st := .run (2 : Nat) }, ms := ms' } :=
  MtStep.user (C := C) (t := 2) (r := { st := .run (1 : Nat) }) (s := (1 : Nat)) (s' := (2 : Nat))
    hl ht rfl (TrStep.store2 hp) hm

theorem release_step (C : MtCfg tr.St Unit M.S) (hl : C.Live tr)
    (ht : C.th 1 = some { st := .run (1 : Nat) }) (hy : M.synced C.ms 1) :
    MtStep tr M trP (Base.none Unit) C
      { C with th := setTh C.th 1 { st := .run (2 : Nat) }, ms := M.put C.ms (setb 20 1 (M.mem C.ms)) } :=
  MtStep.prim (C := C) (t := 1) (r := { st := .run (1 : Nat) }) (s := (1 : Nat))
    (k := fun _ => (2 : Nat)) (sp := spRelease) (ret := 0)
    (sh2 := { C.sh M with mem := setb 20 1 (M.mem C.ms) }) hl ht rfl hy TrStep.release rfl trivial
    ⟨rfl, rfl⟩

theorem acquire_step (C : MtCfg tr.St Unit M.S) (hl : C.Live tr)
    (ht : C.th 2 = some { st := .run (0 : Nat) }) (hy : M.synced C.ms 2)
    (hf : (M.mem C.ms).bytes[20]? = some 1) :
    MtStep tr M trP (Base.none Unit) C
      { C with th := setTh C.th 2 { st := .run (1 : Nat) }, ms := M.put C.ms (M.mem C.ms) } :=
  MtStep.prim (C := C) (t := 2) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
    (k := fun _ => (1 : Nat)) (sp := spAcquire) (ret := 0) (sh2 := C.sh M) hl ht rfl hy
    TrStep.acquire rfl trivial ⟨rfl, hf, rfl⟩

end

/-! ## The transfer under TSO -/

/-- A flush of thread `t`'s oldest entry. -/
theorem flush_step (C : MtCfg tr.St Unit tso.S) (t : Nat) (e : BufEntry) (rest : List BufEntry)
    (hb : C.ms.buf t = e :: rest) :
    MtStep tr tso trP (Base.none Unit) C
      { C with ms := ⟨{ C.ms.mem with bytes := Memory.install C.ms.mem.bytes e.1 e.2 },
        upd C.ms.buf t rest⟩ } :=
  MtStep.flush ⟨t, e, rest, hb, rfl⟩

/-- The TSO buffered commit of a store by thread `t`. -/
theorem tso_store (C : MtCfg tr.St Unit tso.S) (t : Nat) (v : Byte) :
    tso.user t (some [stEv]) C.ms (setb 10 v (tso.view C.ms t))
      { C.ms with buf := upd C.ms.buf t (C.ms.buf t ++ writesOf [stEv] (setb 10 v (tso.view C.ms t))) } :=
  ⟨overlay_regions _ _, by simp [barrier, stEv]⟩

/-- **The transfer, under `tso`.** Thread `1` stores to byte `10` (buffered: `c1`); its buffer
drains; it releases, the flag set; thread `2` acquires and stores to byte `10` (buffered: `c5`,
thread `1`'s buffer empty); thread `2`'s buffer drains (`c6`). -/
theorem tr_run : ∃ c1 c5 c6,
    MtReach tr tso trP (Base.none Unit) trC0.toTso c1 ∧ c1.ms.buf 1 ≠ [] ∧
      c1.th 1 = some { st := .run (1 : Nat) } ∧
    MtReach tr tso trP (Base.none Unit) c1 c5 ∧ c5.ms.buf 1 = [] ∧ c5.ms.buf 2 ≠ [] ∧
      c5.th 1 = some { st := .run (2 : Nat) } ∧ c5.th 2 = some { st := .run (2 : Nat) } ∧
    MtReach tr tso trP (Base.none Unit) c5 c6 ∧ c6.Drained ∧ c6.ms.mem.bytes[10]? = some 2 ∧
      c6.th 1 = some { st := .run (2 : Nat) } ∧ c6.th 2 = some { st := .run (2 : Nat) } := by
  refine ⟨_, _, _, .single (store1_step tso trC0.toTso ⟨rfl, rfl⟩ rfl rfl (tso_store _ 1 1)), ?_,
    rfl,
    ((((Relation.ReflTransGen.single (flush_step _ 1 _ [] rfl)).tail
      (release_step tso _ ⟨rfl, rfl⟩ rfl (by simp [tso, upd]))).tail
      (acquire_step tso _ ⟨rfl, rfl⟩ rfl (by simp [tso, upd, trC0, MtCfg.toTso])
        (by simp [tso, setb_get]))).tail
      (store2_step tso _ ⟨rfl, rfl⟩ rfl rfl (tso_store _ 2 2))),
    ?_, ?_, rfl, rfl, .single (flush_step _ 2 _ [] rfl), fun t => ?_, ?_, rfl, rfl⟩
  · simp [upd, writesOf, stEv, Kind.writes]
  · simp [upd, tso]
  · simp [upd, writesOf, stEv, Kind.writes, tso, trC0, MtCfg.toTso]
  · by_cases h1 : t = 1
    · subst h1; simp [upd, tso, trC0, MtCfg.toTso]
    · by_cases h2 : t = 2
      · subst h2; simp [upd]
      · simp [upd, h1, h2, tso, trC0, MtCfg.toTso]
  · simp [Memory.install, setb, tso, upd, writesOf, stEv, Kind.writes, overlay]

/-! ## No static ownership -/

theorem tr_not_static : ¬ ∃ o : Owner, Disc tr trP (Base.none Unit) trC0 o := by
  rintro ⟨o, H⟩
  have h1 : o 1 10 := H.wr trC0 .refl 1 { st := .run (0 : Nat) } (0 : Nat) rfl rfl trC0.ms
    ⟨rfl, fun _ _ => rfl⟩ (1 : Nat) [stEv] _ (TrStep.store1 rfl) rfl 10 ((writeSet_st 10).2 rfl)
  have hA := ((Relation.ReflTransGen.single
    (store1_step sc trC0 ⟨rfl, rfl⟩ rfl rfl (ms' := setb 10 1 trC0.ms) rfl)).tail
    (release_step sc _ ⟨rfl, rfl⟩ rfl trivial)).tail
    (acquire_step sc _ ⟨rfl, rfl⟩ rfl trivial (by simp [sc, setb_get]))
  have h2 : o 2 10 := H.wr _ hA 2 { st := .run (1 : Nat) } (1 : Nat) rfl rfl _
    ⟨rfl, fun _ _ => rfl⟩ (2 : Nat) [stEv] _ (TrStep.store2 rfl) rfl 10 ((writeSet_st 10).2 rfl)
  exact absurd (H.disj 1 2 10 h1 h2) (by decide)

end Silmaril.Proofs.Process.Mt.Own.Dyn.Example
