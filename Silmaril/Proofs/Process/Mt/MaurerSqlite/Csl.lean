module

public import Silmaril.Process.Mt.MaurerSqlite.Defs
import Silmaril.Process.Mt.Csl.Proc.Thms
import Silmaril.Process.Mt.MaurerPGA.Thms
import Silmaril.Proofs.Process.Mt.MaurerSqlite.Protocol
import Silmaril.Proofs.Process.Mt.MaurerSqlite.Safety

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.MaurerSqlite

open Silmaril.Process Silmaril.Process.Mt Silmaril.Process.Mt.MaurerPGA
open Silmaril.Process.Mt.MaurerSqlite Silmaril.Process.Mt.Csl Silmaril.Process.Mt.Csl.Proc
open Silmaril.X86.MemEvent (Event)

private noncomputable def thr := procT (isa size Unit) Prim.table base

variable {p : Layout} {locks : Mutexes} {t : Nat} {regs : Registers}
  {h : ResourceHeap Unit}

private theorem resource_no_lock (B : ResourceHeap Unit) (hB : dbResource p B) (a : Nat) :
    B (.lock a) = none := by
  obtain ⟨_, _, rfl⟩ := hB
  rfl

private theorem agree_union {h k : ResourceHeap Unit} {G : Glob Unit}
    (a : (store Unit).Agrees h G) (b : (store Unit).Agrees k G) :
    (store Unit).Agrees (h.union k) G := by
  intro loc v eq
  cases e : h loc with
  | none => exact b loc v (by simpa [Heap.union, e] using eq)
  | some u => exact a loc v (by simpa [Heap.union, e] using eq)

private theorem agree_left {h k : ResourceHeap Unit} {G : Glob Unit}
    (a : (store Unit).Agrees (h.union k) G) : (store Unit).Agrees h G :=
  fun l v e => a l v (by simp [Heap.union, e])

private theorem agree_db (G : Glob Unit) : (store Unit).Agrees (dbHeap p G.mem) G := by
  intro l v he
  cases l with
  | byte w =>
    by_cases e : w = p.address lifecycle.start ∨ w = p.address active.start
    · simpa [dbHeap, store, e] using he
    · simp [dbHeap, e] at he
  | regions => exact he
  | lock | ghost | mode | status => cases he

private theorem inside_byte {m : Memory} {w : Nat}
    (e : w = p.address lifecycle.start ∨ w = p.address active.start) :
    (mutexLayout locks).inside t (dbHeap p m) (.byte w) = (m.bytes.get? w).map Val.byte := by
  change (if _ then _ else none) = _
  exact ite_eq_left e

private theorem agree_inside {m : Memory} {G : Glob Unit} (safe : InitialMemory p m)
    (ag : (store Unit).Agrees ((mutexLayout locks).inside t (dbHeap p m)) G) :
    InitialMemory p G.mem := by
  have regions := ag .regions (.regions m.regions) (by rfl)
  have eqRegs : G.mem.regions = m.regions := Val.regions.inj (Option.some.inj regions)
  obtain ⟨⟨tag, count, tagEq, countEq, valid⟩, perm⟩ := safe
  have at_tag : (mutexLayout locks).inside t (dbHeap p m) (.byte (p.address lifecycle.start)) =
      some (.byte tag) := by
    rw [inside_byte (Or.inl rfl)]
    exact congrArg (Option.map Val.byte) tagEq
  have at_count : (mutexLayout locks).inside t (dbHeap p m) (.byte (p.address active.start)) =
      some (.byte count) := by
    rw [inside_byte (Or.inr rfl)]
    exact congrArg (Option.map Val.byte) countEq
  have get (a : Nat) (b : Byte) (e : (store Unit).get G (.byte a) = some (.byte b)) :
      G.mem.bytes.get? a = some b := by
    change (G.mem.bytes.get? a).map Val.byte = some (.byte b) at e
    cases eq : G.mem.bytes.get? a <;> simp_all
  have tg := get _ _ (ag _ _ at_tag)
  have ct := get _ _ (ag _ _ at_count)
  refine ⟨⟨tag, count, tg, ct, valid⟩, ?_⟩
  unfold Memory.Permitted Memory.checkSpan Memory.permits
  rw [eqRegs]
  exact perm

private theorem cut_self {G : Glob Unit} (ag : (store Unit).Agrees h G) :
    (store Unit).cut h G = h := by
  funext a
  cases e : h a with
  | none => simp [Store.cut, e]
  | some v => simp [Store.cut, e, ag a v e]

private theorem phase_prim_fault {G : Glob Unit} {phase : Phase}
    (af : (thr).afault t (recordAt p locks (phase, regs)) G) :
    (phase = .enter ∧ acquire.fault t [(mutexLayout locks).lock] G) ∨
    (phase = .leave ∧ release.fault t [(mutexLayout locks).lock] G) := by
  obtain ⟨_, s, id, args, k, es, out, bad⟩ := af
  change TSt.run (atPhase p locks phase regs) = .run s at es
  cases es
  have ho := (phase_step p locks t G.mem G.g phase regs _).mp out
  cases phase <;> simp only [phaseOut] at ho
  · cases ho
    have notpre := bad Prim.mutexLock rfl
    left
    refine ⟨rfl, ?_⟩
    change ¬ ∀ d, G.ps.locks locks.dbMutex.toNat ≠ some (t, d) at notpre
    obtain ⟨d, bad⟩ := Classical.not_forall.mp notpre
    exact ⟨d, Classical.not_not.mp bad⟩
  · split at ho <;> contradiction
  · obtain ⟨_, _, _, e⟩ := ho
    cases e
  · cases ho
    exact Or.inr ⟨rfl, bad Prim.mutexUnlock rfl⟩
  · cases ho

private inductive AtomOutcome (p : Layout) (locks : Mutexes) (t : Nat) (regs : Registers)
    (G : Glob Unit) : Phase → TRec ThreadState → Glob Unit → Prop
  | enter {G'} (move : acquire.step t [(mutexLayout locks).lock] G 0 G') :
      AtomOutcome p locks t regs G .enter (recordAt p locks (.guard, regs)) G'
  | body {m' reply} (cut : dbBody.effect t (atPhase p locks .body regs) G.mem m' () () reply) :
      AtomOutcome p locks t regs G .body (recordAt p locks (.leave, regs)) { G with mem := m' }
  | leave {G'} (move : release.step t [(mutexLayout locks).lock] G 0 G') :
      AtomOutcome p locks t regs G .leave (recordAt p locks (.idle, regs)) G'

private theorem phase_atom {G G' : Glob Unit} {phase : Phase} {r' : TRec ThreadState}
    (atom : (thr).atom t (recordAt p locks (phase, regs)) G r' G') :
    AtomOutcome p locks t regs G phase r' G' := by
  have noSys {s : ThreadState} {nr args k ch}
      (hr : (recordAt p locks (phase, regs)).st = .run s)
      (hs : (isa size Unit).step t s G.mem G.g (.sys nr args k ch)) : False := by
    cases hr
    exact phase_no_sys hs
  obtain ⟨_, atom⟩ := atom
  change PAtom (isa size Unit) Prim.table base t (recordAt p locks (phase, regs)) G r' G' at atom
  change TRec (isa size Unit).St at r'
  cases atom
  case lib hr hs =>
    cases hr
    have ho := (phase_step p locks t G.mem G.g phase regs _).mp hs
    cases phase <;> simp only [phaseOut] at ho
    · cases ho
    · split at ho <;> contradiction
    · obtain ⟨reply, m', cut, e⟩ := ho
      cases e
      cases G.g
      exact .body cut
    · cases ho
    · cases ho
  case prim hr hs hp hpre hpost =>
    cases hr
    have ho := (phase_step p locks t G.mem G.g phase regs _).mp hs
    cases phase <;> simp only [phaseOut] at ho
    · cases ho
      have eq : Prim.table (γ := Unit) Prim.Std.mutexLock.id = some Prim.mutexLock := rfl
      rw [eq] at hp
      cases hp
      obtain ⟨closed, _, hm, hg, hps⟩ := hpost
      exact .enter ⟨closed, rfl, by
        simp [setMutex, hm, hg, hps, Glob.sh, Prim.arg, mutexLayout]⟩
    · split at ho <;> contradiction
    · obtain ⟨_, _, _, e⟩ := ho
      cases e
    · cases ho
      have eq : Prim.table (γ := Unit) Prim.Std.mutexUnlock.id = some Prim.mutexUnlock := rfl
      rw [eq] at hp
      cases hp
      obtain ⟨_, hm, hg, hps⟩ := hpost
      exact .leave ⟨rfl, by
        simp [setMutex, hm, hg, hps, Glob.sh, Prim.arg, mutexLayout]⟩
    · cases ho
  case wake hr => cases hr
  all_goals
    exfalso
    apply noSys <;> assumption

private theorem plain_check {G : Glob Unit} {phase : Phase}
    (ready : phase = .guard → ∃ bs, G.mem.readBytes (p.address lifecycle.start) 1 = some bs) :
    ¬ (thr).fault t (recordAt p locks (phase, regs)) G := by
  rintro ⟨_, s, hr, out⟩
  change TSt.run (atPhase p locks phase regs) = .run s at hr
  cases hr
  have e := (phase_step p locks t G.mem G.g phase regs _).mp out
  cases phase <;> simp only [phaseOut] at e
  · cases e
  · obtain ⟨bs, rd⟩ := ready rfl
    rw [rd] at e
    cases e
  · obtain ⟨_, _, _, e⟩ := e
    cases e
  · cases e
  · cases e

private theorem plain_next {G : Glob Unit} {phase : Phase} {s' : ThreadState}
    {es : Option (List Event)} {m : Memory}
    (ready : phase = .guard → ∃ bs, G.mem.readBytes (p.address lifecycle.start) 1 = some bs)
    (out : (isa size Unit).step t (atPhase p locks phase regs) G.mem G.g (.step s' es m)) :
    m = G.mem ∧
    ((phase = .idle ∧ es = some [] ∧ s' = atPhase p locks .idle regs) ∨
      ∃ bs, phase = .guard ∧ G.mem.readBytes (p.address lifecycle.start) 1 = some bs ∧
        es = some [lifecycle.event p .load] ∧ s' = atPhase p locks (checked bs) (loaded regs bs)) := by
  have e := (phase_step p locks t G.mem G.g phase regs _).mp out
  cases phase <;> simp only [phaseOut] at e
  · cases e
  · obtain ⟨bs, rd⟩ := ready rfl
    rw [rd] at e
    cases e
    exact ⟨rfl, Or.inr ⟨bs, rfl, rd, rfl, rfl⟩⟩
  · obtain ⟨_, _, _, e⟩ := e
    cases e
  · cases e
  · cases e
    exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩

private theorem loc_ok {phase : Phase} (owned : threadOwns p locks t phase h) :
    LocOk thr (threadInvariant p locks t) t (recordAt p locks (phase, regs)) h := by
  intro G ag
  have guard : phase = .guard → ∃ m, InitialMemory p m ∧ h = (mutexLayout locks).inside t (dbHeap p m) := by
    rintro rfl
    obtain ⟨_, ⟨m, hm, rfl⟩, eq⟩ := owned
    exact ⟨m, hm, eq⟩
  have ready (e : phase = .guard) :
      ∃ bs, G.mem.readBytes (p.address lifecycle.start) 1 = some bs := by
    obtain ⟨m, hm, rfl⟩ := guard e
    exact let ⟨tag, _, rd⟩ := guard_read (agree_inside hm ag); ⟨[tag], rd⟩
  refine ⟨plain_check ready, ?_, ?_⟩
  · rintro l ⟨s, s', es, m, hr, st, hit⟩
    change TSt.run (atPhase p locks phase regs) = .run s at hr
    cases hr
    obtain ⟨_, ⟨_, rfl, _⟩ | ⟨bs, eq, rd, rfl, _⟩⟩ := plain_next ready st
    · cases l <;> simp [accLocs] at hit
    · obtain ⟨m₀, hm, rfl⟩ := guard eq
      cases l <;> simp [accLocs] at hit
      rename_i w
      have hw : w = p.address lifecycle.start := by
        change p.address lifecycle.start ≤ w ∧ w < p.address lifecycle.start + 1 at hit
        omega
      subst w
      obtain ⟨⟨tag, _, tg, _, _⟩, _⟩ := hm
      rw [inside_byte (Or.inl rfl)]
      change m₀.bytes.get? (p.address lifecycle.start) = some tag at tg
      rw [tg]
      rfl
  · rintro r' G' ⟨_, st⟩
    change PPlain (isa size Unit) t (recordAt p locks (phase, regs)) G r' G' at st
    cases st with
    | user hr st =>
      cases hr
      obtain ⟨rfl, ⟨rfl, _, rfl⟩ | ⟨bs, eq, rd, _, rfl⟩⟩ := plain_next ready st
      · refine ⟨fun _ _ => rfl, ?_⟩
        rw [cut_self ag]
        exact ⟨.idle, regs, rfl, owned⟩
      · obtain ⟨m₀, hm, rfl⟩ := guard eq
        refine ⟨fun _ _ => rfl, ?_⟩
        rw [cut_self ag]
        obtain ⟨tag, _, read⟩ := guard_read (agree_inside hm ag)
        rw [read] at rd
        cases rd
        refine ⟨checked [tag], loaded regs [tag], rfl, ?_⟩
        rw [checked_tag]
        split <;> exact ⟨dbHeap p m₀, ⟨m₀, hm, rfl⟩, rfl⟩

private theorem db_cells {a : Addr size} (ha : a ∈ dbFootprint) :
    a = lifecycle.start ∨ a = active.start := by
  obtain ⟨handle, index⟩ := a
  change handle = .db at ha
  subst handle
  have bound := index.isLt
  change index.val < 2 at bound
  have e : index.val = 0 ∨ index.val = 1 := by omega
  rcases e with e | e
  · exact Or.inl (congrArg (fun i : Fin (size .db) => (⟨.db, i⟩ : Addr size)) (Fin.ext e))
  · exact Or.inr (congrArg (fun i : Fin (size .db) => (⟨.db, i⟩ : Addr size)) (Fin.ext e))

private theorem db_owned {m : Memory} (hm : InitialMemory p m) {w : Nat}
    (which : w = p.address lifecycle.start ∨ w = p.address active.start) :
    ((mutexLayout locks).inside t (dbHeap p m) (.byte w)).isSome := by
  obtain ⟨⟨tag, count, ht, hc, _⟩, _⟩ := hm
  change m.bytes.get? (p.address lifecycle.start) = some tag at ht
  change m.bytes.get? (p.address active.start) = some count at hc
  rcases which with rfl | rfl
  · rw [inside_byte (Or.inl rfl)]
    rw [ht]
    rfl
  · rw [inside_byte (Or.inr rfl)]
    rw [hc]
    rfl

private theorem owned_domain {m m' : Memory} (hm : InitialMemory p m) (_hm' : InitialMemory p m')
    (l : Loc) :
    ((mutexLayout locks).inside t (dbHeap p m') l).isSome →
      ((mutexLayout locks).inside t (dbHeap p m) l).isSome := by
  cases l with
  | byte w =>
    by_cases hw : w = p.address lifecycle.start ∨ w = p.address active.start
    · exact fun _ => db_owned hm hw
    · simp [MutexLayout.inside, Heap.union, lockCell, dbHeap, hw]
  | regions | lock | ghost | mode | status => exact fun h => h

private theorem body_redistribute {G : Glob Unit} {m m' : Memory} {reply : Bool}
    {hI : ResourceHeap Unit} (valid : InitialMemory p m)
    (disj : Heap.Disjoint ((mutexLayout locks).inside t (dbHeap p m)) hI)
    (ag : (store Unit).Agrees (((mutexLayout locks).inside t (dbHeap p m)).union hI) G)
    (cut : dbBody.effect t (atPhase p locks .body regs) G.mem m' () () reply) :
    let G' := { G with mem := m' }
    let old := (mutexLayout locks).inside t (dbHeap p m)
    let new := (mutexLayout locks).inside t (dbHeap p m')
    (store Unit).Keeps (old.union hI) G G' ∧
      Heap.Disjoint new hI ∧ Heap.DomLe (new.union hI) (old.union hI) ∧
      (store Unit).Agrees (new.union hI) G' ∧ InitialMemory p m' := by
  dsimp only
  have ⟨_, _, safe, _⟩ := body_properties cut
  have good := agree_inside valid (agree_left ag)
  have valid' : InitialMemory p m' := ⟨safe, (cut.1.permitted_iff ..).mpr good.2⟩
  let old := (mutexLayout locks).inside t (dbHeap p m)
  let new := (mutexLayout locks).inside t (dbHeap p m')
  let G' := { G with mem := m' }
  have keeps : (store Unit).Keeps old G G' := by
    intro l el
    cases l with
    | byte w =>
      apply congrArg (Option.map Val.byte)
      apply cut.1.2
      rintro ⟨a, ha, e⟩
      rcases db_cells ha with rfl | rfl
      · have owns := db_owned (locks := locks) (t := t) valid (w := w) (Or.inl e.symm)
        change old (.byte w) = none at el
        change (old (.byte w)).isSome = true at owns
        rw [el] at owns
        cases owns
      · have owns := db_owned (locks := locks) (t := t) valid (w := w) (Or.inr e.symm)
        change old (.byte w) = none at el
        change (old (.byte w)).isSome = true at owns
        rw [el] at owns
        cases owns
    | regions => exact congrArg (fun rs => some (Val.regions (γ := Unit) rs)) cut.1.1
    | lock | ghost | mode | status => rfl
  have dom : Heap.DomLe new old := fun l h => owned_domain valid valid' l h
  have dNew : Heap.Disjoint new hI := by
    intro l
    have dis := disj l
    change old l = none ∨ hI l = none at dis
    rcases dis with e | e
    · left
      cases ne : new l with
      | none => rfl
      | some x =>
        have hd := dom l (by simp [ne])
        change (old l).isSome = true at hd
        rw [e] at hd
        cases hd
    · exact Or.inr e
  have agreeI : (store Unit).Agrees hI G' := by
    intro l v e
    rcases disj l with no | no
    · rw [keeps l no]
      exact ag l v (by simp [Heap.union, no, e])
    · rw [no] at e
      cases e
  have newAgree : (store Unit).Agrees new G' := by
    apply agree_union _ (agree_db G')
    intro l v e
    have tok : (store Unit).Agrees (lockCell ((mutexLayout locks).heldToken t) none) G :=
      agree_left (agree_left ag)
    cases l with
    | lock => exact tok _ _ e
    | byte | regions | ghost | mode | status => cases e
  refine ⟨?_, dNew, ?_, agree_union newAgree agreeI, valid'⟩
  · intro l unchanged
    change old.union hI l = none at unchanged
    cases e : old l with
    | none => exact keeps l e
    | some v => simp [Heap.union, e] at unchanged
  · intro l has
    change (new.union hI l).isSome = true at has
    change (old.union hI l).isSome = true
    cases e : new l with
    | none =>
      cases oe : old l <;> simp [Heap.union, e, oe] at has ⊢; assumption
    | some v =>
      have oldHas := dom l (by simp [e])
      cases oe : old l
      · simp [oe] at oldHas
      · simp [Heap.union, oe]

private theorem atom_ok {phase : Phase} (owned : threadOwns p locks t phase h) :
    AtomOk thr (resourceInv p locks) (threadInvariant p locks t) t
      (recordAt p locks (phase, regs)) h := by
  have noLocks := resource_no_lock (p := p)
  intro hI iI disj G ag
  have notBad (ne₁ : phase ≠ .enter) (ne₂ : phase ≠ .leave) :
      ¬ thr.afault t (recordAt p locks (phase, regs)) G := by
    intro bad
    rcases phase_prim_fault bad with ⟨e, _⟩ | ⟨e, _⟩
    · exact ne₁ e
    · exact ne₂ e
  cases phase with
  | enter =>
    change h = (mutexLayout locks).waiting t at owned
    subst h
    have obligation := acquire_ok (L := mutexLayout locks) (t := t) noLocks hI iI disj G ag
    refine ⟨?_, ?_⟩
    · intro bad
      rcases phase_prim_fault bad with ⟨_, hb⟩ | ⟨e, _⟩
      · exact obligation.1 hb
      · cases e
    · intro r' G' move
      have result := phase_atom move
      cases result with
      | enter hs =>
        obtain ⟨keep, h', hI', dis, dom, ag', inv, next⟩ := obligation.2 0 G' hs
        exact ⟨keep, h', hI', dis, dom, ag', inv, .guard, regs, rfl, next⟩
  | leave =>
    obtain ⟨B, valid, rfl⟩ := owned
    have obligation := release_ok (L := mutexLayout locks) (t := t) noLocks valid hI iI disj G ag
    refine ⟨?_, ?_⟩
    · intro bad
      rcases phase_prim_fault bad with ⟨e, _⟩ | ⟨_, hb⟩
      · cases e
      · exact obligation.1 hb
    · intro r' G' move
      have result := phase_atom move
      cases result with
      | leave hs =>
        obtain ⟨keep, h', hI', dis, dom, ag', inv, next⟩ := obligation.2 0 G' hs
        exact ⟨keep, h', hI', dis, dom, ag', inv, .idle, regs, rfl, next⟩
  | body =>
    obtain ⟨B, ⟨m, valid, rfl⟩, rfl⟩ := owned
    refine ⟨notBad (by decide) (by decide), ?_⟩
    intro r' G' move
    have result := phase_atom move
    cases result with
    | body cut =>
      obtain ⟨kp, dis, dom, ag', mem'⟩ := body_redistribute valid disj ag cut
      exact ⟨kp, _, hI, dis, dom, ag', iI, .leave, regs, rfl, _, ⟨_, mem', rfl⟩, rfl⟩
  | guard | idle =>
    refine ⟨notBad (by decide) (by decide), ?_⟩
    intro r' G' move
    exact (nomatch phase_atom move)

theorem safe_thread {r : TRec ThreadState} (init : threadInvariant p locks t r h) :
    Safe (procT (isa size Unit) Prim.table base) (resourceInv p locks) post t r h := by
  refine ⟨threadInvariant p locks, init, ?_⟩
  rintro t r h ⟨phase, regs, rfl, owned⟩
  refine ⟨fun _ => trivial, loc_ok owned, atom_ok owned, ?_⟩
  intro u hI inv disj G ag
  refine ⟨fun h => h, ?_⟩
  rintro ⟨r₁, r₂⟩ G' ⟨_, spawn⟩
  change PSpawn (isa size Unit) t u (recordAt p locks (phase, regs)) G r₁ r₂ G' at spawn
  cases spawn with
  | clone hr out =>
    cases hr
    exact (phase_no_sys out).elim

noncomputable def startOwned (locks : Mutexes) (n t : Nat) : ResourceHeap Unit :=
  if t < n then (mutexLayout locks).waiting t else Heap.empty

theorem initial_ginv (n : Nat) {m : Memory} (valid : InitialMemory p m) :
    GInv (procT (isa size Unit) Prim.table base) (resourceInv p locks) post
      (enc Prim.table base (initial p locks n m)) (startOwned locks n)
      ((mutexLayout locks).free (dbHeap p m)) := by
  have eqStart (t : Nat) : (initial p locks n m).th t =
      if t < n then some (recordAt p locks (.enter, fun _ => 0)) else none := rfl
  have noneLock (a : Nat) :
      (store Unit).get (enc (U := isa size Unit) Prim.table base (initial p locks n m)).mem (.lock a) =
        some (.lock none) := rfl
  refine ⟨?_, ?_, ?_, ?_, Or.inl ⟨dbHeap p m, ⟨m, valid, rfl⟩, rfl⟩, ?_, ?_⟩
  · intro t u ne a
    by_cases ht : t < n
    · by_cases hu : u < n
      · cases a with
        | lock b =>
          by_cases eq : b = (mutexLayout locks).waitToken t
          · right
            have neq : b ≠ (mutexLayout locks).waitToken u := by
              unfold MutexLayout.waitToken at eq ⊢
              omega
            simp [startOwned, hu, MutexLayout.waiting, lockCell, neq]
          · exact Or.inl (by simp [startOwned, ht, MutexLayout.waiting, lockCell, eq])
        | byte | regions | ghost | mode | status => exact Or.inl (by simp [startOwned, ht, MutexLayout.waiting, lockCell])
      · exact Or.inr (by simp [startOwned, hu, Heap.empty])
    · exact Or.inl (by simp [startOwned, ht, Heap.empty])
  · intro t
    by_cases ht : t < n
    · rw [startOwned, ite_eq_left ht]
      exact waiting_free_disjoint _ t _ (fun _ => rfl)
    · exact fun a => Or.inl (by simp [startOwned, ht, Heap.empty])
  · intro t a v eq
    by_cases ht : t < n
    · rw [startOwned, ite_eq_left ht] at eq
      cases a with
      | lock b =>
        by_cases eb : b = (mutexLayout locks).waitToken t
        · have ev : Val.lock (γ := Unit) none = v := by simpa [MutexLayout.waiting, lockCell, eb] using eq
          subst v
          exact noneLock b
        · simp [MutexLayout.waiting, lockCell, eb] at eq
      | byte | regions | ghost | mode | status => cases eq
    · simp [startOwned, ht, Heap.empty] at eq
  · refine agree_union ?_ (agree_union ?_ (agree_db (p := p) (enc (U := isa size Unit) Prim.table base (initial p locks n m)).mem))
    · intro a v eq
      cases a with
      | lock b =>
        by_cases eb : b = (mutexLayout locks).lock
        · have ev : Val.lock (γ := Unit) none = v := by simpa [lockCell, eb] using eq
          subst v
          exact noneLock b
        · simp [lockCell, eb] at eq
      | byte | regions | ghost | mode | status => cases eq
    · intro a v eq
      cases a with
      | lock b =>
        classical
        change (if ∃ u, b = (mutexLayout locks).heldToken u ∧ some u ≠ none
          then some (.lock none) else none) = some v at eq
        by_cases hb : ∃ u, b = (mutexLayout locks).heldToken u ∧ some u ≠ none
        · have ev := Option.some.inj ((ite_eq_left hb).symm.trans eq)
          subst v
          exact noneLock b
        · have ev := (ite_eq_right hb).symm.trans eq
          cases ev
      | byte | regions | ghost | mode | status => cases eq
  · intro t e
    change (initial p locks n m).th t = none at e
    rw [eqStart] at e
    split at e
    · contradiction
    · rename_i hn
      exact ite_eq_right hn
  · intro t r e
    change (initial p locks n m).th t = some r at e
    rw [eqStart] at e
    split at e
    · rename_i ht
      cases e
      exact safe_thread ⟨.enter, (fun _ => 0), rfl, ite_eq_left ht⟩
    · contradiction

theorem sc_adequacy {n : Nat} {m : Memory} {C : Config}
    (valid : InitialMemory p m)
    (run : MtReach (isa size Unit) sc Prim.table base (initial p locks n m) C) :
    ¬ MtFault (isa size Unit) sc Prim.table C ∧
      Good (procT (isa size Unit) Prim.table base) (resourceInv p locks) post
        (enc Prim.table base C) ∧ Safety p locks m C := by
  obtain ⟨nf, good⟩ := mt_adequacy (initial_ginv n valid) run
  exact ⟨nf, good, protocol_safety (protocol_reachable valid run)⟩

end Silmaril.Proofs.Process.Mt.MaurerSqlite
