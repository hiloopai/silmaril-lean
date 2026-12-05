module

public import Silmaril.Process.Mt.MaurerSqlite.Defs
import Silmaril.Process.Mt.MaurerPGA.Thms

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.MaurerSqlite

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.MaurerPGA Silmaril.Process.Mt.MaurerSqlite Silmaril.Semantics
open Silmaril.Elgot.ITree (vis diverge)

theorem phase_step (p : Layout) (locks : Mutexes) (t : Nat) (m : Memory) (g : Unit)
    (phase : Phase) (regs : Registers) (o : UOut ThreadState Unit) :
    (isa size Unit).step t (atPhase p locks phase regs) m g o ↔ phaseOut p locks t m phase regs o := by
  have eg : g = () := Subsingleton.elim _ _
  subst g
  have nn : locks.dbMutex ≠ (0#64) := locks.dbNonnull
  cases phase with
  | enter =>
    have e := PGA.extract_basic (program locks) 0 _ (by rfl : (program locks).at 0 = _)
    simp [isa, atPhase, Phase.pc, e, actionStep, mutexEnter, mutexCall, ite_eq_right nn,
      State.resume, phaseOut]
  | guard =>
    have e := PGA.extract_pos (program locks) 1 _ (by rfl : (program locks).at 1 = _)
    simp only [isa, atPhase, Phase.pc, e, head_vis, actionStep, Plain.run, Local.effect, phaseOut]
    cases h : m.readBytes (p.address lifecycle.start) 1 with
    | none =>
      have hr : m.readBytes (p.address lifecycle.start) lifecycle.width = none := h
      simp [hr]
    | some bs =>
      have hr : m.readBytes (p.address lifecycle.start) lifecycle.width = some bs := h
      by_cases v : (BitVec.ofNat 64 (decLE bs) : Silmaril.X86.Word) = 1#64
      · simp [hr, State.resume, loaded, checked, v]
      · simp [hr, State.resume, loaded, checked, v]
  | body =>
    have e := PGA.extract_basic (program locks) 2 _ (by rfl : (program locks).at 2 = _)
    simp only [isa, atPhase, Phase.pc, e, head_vis, actionStep, State.resume, phaseOut]
    constructor
    · rintro ⟨reply, m', g', hb, ho⟩
      have eq : g' = () := Subsingleton.elim _ _
      subst g'
      exact ⟨reply, m', hb, ho⟩
    · rintro ⟨reply, m', hb, ho⟩
      exact ⟨reply, m', (), hb, ho⟩
  | leave =>
    have e := PGA.extract_basic (program locks) 3 _ (by rfl : (program locks).at 3 = _)
    simp [isa, atPhase, Phase.pc, e, actionStep, mutexLeave, mutexCall, ite_eq_right nn,
      State.resume, phaseOut]
  | idle =>
    have e := PGA.extract_zero (program locks) 4 (by rfl)
    simp only [isa, atPhase, Phase.pc, e, head_diverge, phaseOut]

theorem lifecycle_ne_active (p : Layout) :
    p.address lifecycle.start ≠ p.address active.start := by
  change p.base .db + 0 ≠ p.base .db + 1
  omega

theorem db_disjoint_config (p : Layout) {a : Addr size} (ha : a ∈ dbFootprint) :
    ¬ configAddresses p (p.address a) := by
  rintro ⟨c, hc, eq⟩
  have := p.address_injective eq
  subst c
  change a.1 = .db at ha
  rw [ha] at hc
  cases hc

theorem body_properties {p : Layout} {locks : Mutexes} {t : Nat} {r : Registers}
    {m m' : Memory} {reply : Bool}
    (h : dbBody.effect t (atPhase p locks .body r) m m' () () reply) :
    DbOpen p m ∧ DbOpen p m' ∧ DbSafe p m' ∧
      m.WritesWithin m' (fun w => ¬ configAddresses p w) := by
  obtain ⟨frame, before, after, count, hcount⟩ := h
  refine ⟨before, after, ⟨1, count, after, hcount, Or.inl rfl⟩, ?_⟩
  exact frame.mono fun _ ⟨a, ha, e⟩ => e ▸ db_disjoint_config p ha

theorem pinned_valid (dbBase : Nat)
    (hdb : configBase + size .config ≤ dbBase ∨ dbBase + size .db ≤ configBase)
    (bound : dbBase + size .db ≤ addressLimit) :
    ∃ p : Layout, p.base .config = configBase ∧ p.base .db = dbBase ∧
      p.address sharedCache.start = configBase + 0x14c := by
  let b : Handle → Nat := fun h => match h with | .config => configBase | .db => dbBase
  have hBound (h : Handle) : b h + size h ≤ addressLimit := by
    cases h
    · change configBase + size .config ≤ addressLimit
      decide
    · exact bound
  have disj (h k : Handle) (ne : h ≠ k) :
      b h + size h ≤ b k ∨ b k + size k ≤ b h := by
    cases h <;> cases k
    · exact (ne rfl).elim
    · exact hdb
    · exact hdb.symm
    · exact (ne rfl).elim
  exact ⟨⟨b, hBound, disj⟩, rfl, rfl, rfl⟩

private def headCode : Head size Unit → Nat
  | .action (.prim call _ _) _ => call.id
  | .action (.local _) _ => 1
  | .action (.lib _) _ => 2
  | .done => 3
  | .silent => 4

private def phaseCode : Phase → Nat
  | .enter => 100 | .guard => 1 | .body => 2 | .leave => 102 | .idle => 4

private theorem phase_code (p : Layout) (locks : Mutexes) (phase : Phase) (regs : Registers) :
    headCode (head (atPhase p locks phase regs).cursor) = phaseCode phase := by
  have nn : locks.dbMutex ≠ (0#64) := locks.dbNonnull
  cases phase with
  | enter =>
    have e := PGA.extract_basic (program locks) 0 _ (by rfl : (program locks).at 0 = _)
    simp [atPhase, Phase.pc, e, headCode, phaseCode, mutexEnter, mutexCall, ite_eq_right nn, Prim.Std.id]
  | guard =>
    have e := PGA.extract_pos (program locks) 1 _ (by rfl : (program locks).at 1 = _)
    simp [atPhase, Phase.pc, e, headCode, phaseCode]
  | body =>
    have e := PGA.extract_basic (program locks) 2 _ (by rfl : (program locks).at 2 = _)
    simp [atPhase, Phase.pc, e, headCode, phaseCode]
  | leave =>
    have e := PGA.extract_basic (program locks) 3 _ (by rfl : (program locks).at 3 = _)
    simp [atPhase, Phase.pc, e, headCode, phaseCode, mutexLeave, mutexCall, ite_eq_right nn, Prim.Std.id]
  | idle =>
    simp [atPhase, Phase.pc, PGA.extract_zero (program locks) 4 (by rfl), headCode, phaseCode]

theorem phase_unique {p : Layout} {locks : Mutexes} {a b : Phase} {r s : Registers}
    (h : atPhase p locks a r = atPhase p locks b s) : a = b := by
  have h' := congrArg (fun st : ThreadState => headCode (head st.cursor)) h
  rw [phase_code, phase_code] at h'
  cases a <;> cases b <;> first | rfl | contradiction

theorem phase_no_sys {p : Layout} {locks : Mutexes} {t : Nat} {m : Memory} {g : Unit}
    {phase : Phase} {regs : Registers} {nr args k ch}
    (h : (isa size Unit).step t (atPhase p locks phase regs) m g (.sys nr args k ch)) : False := by
  have h := (phase_step p locks t m g phase regs _).mp h
  cases phase <;> simp only [phaseOut] at h
  · cases h
  · split at h <;> contradiction
  · obtain ⟨_, _, _, e⟩ := h
    cases e
  · cases h
  · cases h

theorem phase_sc_step {p : Layout} {locks : Mutexes} {C C' : Config}
    (shape : ∀ t r, C.th t = some r →
      ∃ phase regs, r = ⟨.run (atPhase p locks phase regs), none⟩)
    (step : MtStep (isa size Unit) sc Prim.table base C C') : ProtocolStep p locks C C' := by
  have impossible {t : Nat} {r : TRec (isa size Unit).St} {s : (isa size Unit).St}
      {nr args k ch} (ht : C.th t = some r) (hr : r.st = .run s)
      (hs : (isa size Unit).step t s C.ms C.g (.sys nr args k ch)) : False := by
    obtain ⟨_, _, rfl⟩ := shape t r ht
    cases hr
    exact phase_no_sys hs
  change MtCfg (isa size Unit).St Unit sc.S at C'
  cases step
  case user t r s s' es m ms' hl ht hr hs hm =>
    obtain ⟨phase, regs, rfl⟩ := shape t r ht
    cases hr
    change ms' = m at hm
    subst ms'
    have ho := (phase_step p locks t C.ms C.g phase regs _).mp hs
    cases phase <;> simp only [phaseOut] at ho
    · cases ho
    · split at ho
      · contradiction
      · rename_i bs read
        cases ho
        exact .guard ht read
    · obtain ⟨_, _, _, e⟩ := ho
      cases e
    · cases ho
    · cases ho
      have same : @setTh (isa size Unit).St C.th t ⟨.run (atPhase p locks .idle regs), none⟩ = C.th := by
        funext u
        by_cases e : u = t
        · subst u
          simp only [setTh, upd]
          exact ht.symm
        · unfold setTh upd
          exact ite_eq_right e
      rw [same]
      exact .idle ht
  case lib t r s s' m g' hl ht hr hy hs =>
    obtain ⟨phase, regs, rfl⟩ := shape t r ht
    cases hr
    have ho := (phase_step p locks t C.ms C.g phase regs _).mp hs
    cases phase <;> simp only [phaseOut] at ho
    · cases ho
    · split at ho <;> contradiction
    · obtain ⟨reply, m', hb, e⟩ := ho
      cases e
      cases C.g
      exact .body ht hb
    · cases ho
    · cases ho
  case prim t r s tag args k spec ret sh hl ht hr hy hs hp pre post =>
    obtain ⟨phase, regs, rfl⟩ := shape t r ht
    cases hr
    have ho := (phase_step p locks t C.ms C.g phase regs _).mp hs
    cases phase <;> simp only [phaseOut] at ho
    · cases ho
      have he : Prim.table (γ := Unit) Prim.Std.mutexLock.id = some Prim.mutexLock := rfl
      rw [he] at hp
      cases hp
      obtain ⟨free, _, hm, hg, hps⟩ := post
      change sh.mem = C.ms at hm
      change sh.g = C.g at hg
      rw [hm, hg, hps]
      exact .enter ht free
    · split at ho <;> contradiction
    · obtain ⟨_, _, _, e⟩ := ho
      cases e
    · cases ho
      have he : Prim.table (γ := Unit) Prim.Std.mutexUnlock.id = some Prim.mutexUnlock := rfl
      rw [he] at hp
      cases hp
      obtain ⟨_, hm, hg, hps⟩ := post
      change sh.mem = C.ms at hm
      change sh.g = C.g at hg
      rw [hm, hg, hps]
      exact .leave ht pre
    · cases ho
  case spurious hl ht hr =>
    obtain ⟨_, _, rfl⟩ := shape _ _ ht
    cases hr
  case flush h => cases h
  all_goals
    exfalso
    apply impossible <;> assumption

theorem phase_replay {p : Layout} {locks : Mutexes} {C C' : Config}
    (live : C.status = none) (step : ProtocolStep p locks C C') :
    MtReach (isa size Unit) sc Prim.table base C C' := by
  have hl : C.Live (isa size Unit) := ⟨live, rfl⟩
  cases step
  case enter t regs current free =>
    apply Relation.ReflTransGen.single
    let sh : Sh Unit :=
      ⟨C.ms, ⟨upd C.ps.locks locks.dbMutex.toNat (some (t, 1))⟩, C.g, C.mt⟩
    have out := (phase_step p locks t C.ms C.g .enter regs _).mpr rfl
    have pre : (Prim.mutexLock (γ := Unit)).pre t [locks.dbMutex] (C.sh sc) := by
      intro d
      change owner locks C ≠ some (t, d)
      rw [free]
      intro bad
      cases bad
    have post : (Prim.mutexLock (γ := Unit)).post t [locks.dbMutex] (C.sh sc) 0 sh :=
      ⟨free, rfl, rfl, rfl, rfl⟩
    exact MtStep.prim (U := isa size Unit) (M := sc) (P := Prim.table) (base := base) (C := C) hl current rfl trivial out rfl pre post
  case guard t regs bs current read =>
    apply Relation.ReflTransGen.single
    have out := (phase_step p locks t C.ms C.g .guard regs
      (.step (atPhase p locks (checked bs) (loaded regs bs))
        (some [lifecycle.event p .load]) C.ms)).mpr (by simp [phaseOut, read])
    exact MtStep.user (U := isa size Unit) (M := sc) (P := Prim.table) (base := base) (C := C) hl current rfl out rfl
  case body t regs m' reply current cut =>
    apply Relation.ReflTransGen.single
    have eg : C.g = () := Subsingleton.elim _ _
    have out := (phase_step p locks t C.ms C.g .body regs
      (.lib (atPhase p locks .leave regs) m' C.g)).mpr (by
      rw [eg]
      exact ⟨reply, m', cut, rfl⟩)
    exact MtStep.lib (U := isa size Unit) (M := sc) (P := Prim.table) (base := base) (C := C) hl current rfl trivial out
  case leave t regs current held =>
    apply Relation.ReflTransGen.single
    let sh : Sh Unit := ⟨C.ms, ⟨upd C.ps.locks locks.dbMutex.toNat none⟩, C.g, C.mt⟩
    have out := (phase_step p locks t C.ms C.g .leave regs _).mpr rfl
    have post : (Prim.mutexUnlock (γ := Unit)).post t [locks.dbMutex] (C.sh sc) 0 sh :=
      ⟨rfl, rfl, rfl, rfl⟩
    exact MtStep.prim (U := isa size Unit) (M := sc) (P := Prim.table) (base := base) (C := C) hl current rfl trivial out rfl held post
  case idle => exact Relation.ReflTransGen.refl

theorem cache_store_step {s : ThreadState} {m m' : Memory} {value : X86.Word}
    {next : Bool → Thread size Unit} {t : Nat} (headStep : head s.cursor = .action (cacheStore value) next)
    (written : m.writeBytes (s.placement.address sharedCache.start) (le 4 value) = some m') :
    (isa size Unit).step t s m ()
      (.step (s.resume next true) (some [sharedCache.event s.placement .store]) m') := by
  have write := show m.writeBytes (s.placement.address sharedCache.start)
    (le sharedCache.width value) = some m' from written
  simp [isa, headStep, cacheStore, actionStep, Local.effect, Plain.run, write]

end Silmaril.Proofs.Process.Mt.MaurerSqlite
