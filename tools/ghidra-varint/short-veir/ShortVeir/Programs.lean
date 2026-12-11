module

public import ShortVeir.Defs
import ShortVeir.Replies

public section
namespace ShortVeir.Proofs
open Veir Silmaril.Machine.Ghidra.Varint Monotonicity
open CodecOracle (layout Backing Input Scoped oracle)
open Codec (State)
open Short (Call)
variable {ctx : WfIRContext OpCode} {fn : OperationPtr} {cert : Accepted ctx fn}
variable {s t : State} {c : Call} {p q : Program Call}

theorem outputRep (h : Executes cert c s m ticks n t u) : Represents t.bytes u := by
  obtain ⟨_,_,_,_,_,_,obs⟩ := h
  exact obs.2.2.2.1

theorem spec_iff (cert : Accepted ctx fn) (hs : Backing s) (hc : Input c s) (y : Reply) :
    target cert c s layout y ↔ y = Short.callSpec c s layout := by
  constructor
  · rintro ⟨_,m,_,_,_,_,rep,run,rfl⟩
    obtain ⟨_,n,t,u,_,eq,good⟩ := completes cert hc hs.1 rep
    obtain ⟨_,rfl,rfl,_⟩ := run.unique good
    exact eq.symm
  · rintro rfl
    obtain ⟨m,rep⟩ := representable s.bytes hs.2.1
    obtain ⟨ticks,n,t,u,_,eq,run⟩ := completes cert hc hs.1 rep
    exact ⟨rfl,m,ticks,n,t,u,rep,run,eq⟩

theorem oracle_spec (hs : Backing s) (hc : Input c s) (y : Reply) :
    oracle c s layout y ↔ y = Short.callSpec c s layout :=
  (CodecOracle.call_iff hs hc y).trans
    (pcode_exact c s layout (CodecOracle.admitted (p := .call c) ⟨hs,hc⟩) y)

theorem execution (cert : Accepted ctx fn) (hs : Backing s) (hc : Input c s)
    (rep : Represents s.bytes m) :
    ∃ ticks n t u, ticks ≤ 26 ∧ Executes cert c s m ticks n t u ∧
      CodecOracle.invoke c s = some (n,t) ∧ Backing t ∧ Input .get t ∧ Represents t.bytes u := by
  obtain ⟨ticks,n,t,u,hb,eq,exec⟩ := completes cert hc hs.1 rep
  obtain ⟨n',t',src,ht,inp,_⟩ := CodecOracle.retirement hs hc
  have reply := (oracle_spec hs hc (.ok (n',t'))).mp ⟨rfl,_,src,rfl⟩
  cases Except.ok.inj (reply.trans eq)
  exact ⟨ticks,n,t,u,hb,exec,src,ht,inp,outputRep exec⟩

theorem programs (cert : Accepted ctx fn) (h : Scoped p s) (y : Outcome) :
    runs (target cert) p s layout y ↔ spec p s layout y := by
  induction p generalizing s y with
  | skip => rfl
  | call c =>
    simp only [spec, runs, requests, spec_iff cert h.1 h.2]
  | choice p q a b => exact or_congr (a h.1 y) (b h.2 y)
  | seq p q a b =>
    change sequence _ _ s layout y ↔ sequence _ _ s layout y
    unfold sequence
    apply exists_congr
    intro z
    rw [a h.1 z]
    cases z with
    | error e => rfl
    | ok val =>
      obtain ⟨ns,t⟩ := val
      constructor
      · rintro ⟨hp,k,hq,eq⟩
        exact ⟨hp,k,(b (h.2 ns t hp) k).mp hq,eq⟩
      · rintro ⟨hp,k,hq,eq⟩
        exact ⟨hp,k,(b (h.2 ns t hp) k).mpr hq,eq⟩

theorem runs_iff (cert : Accepted ctx fn) (h : Scoped p s) (y : Outcome) :
    runs (target cert) p s layout y ↔ runs oracle p s layout y :=
  (programs cert h y).trans
    ((CodecOracle.runs_iff h y).trans (translated_iff (CodecOracle.admitted h) y)).symm

theorem project (h : Threads cert p s m ns t u) (rep : Represents s.bytes m) :
    runs (target cert) p s layout (.ok (ns,t)) ∧ Represents t.bytes u := by
  induction h with
  | skip => exact ⟨rfl,rep⟩
  | call step => exact ⟨⟨_,⟨rfl,_,_,_,_,_,rep,step,rfl⟩,rfl⟩,outputRep step⟩
  | left _ ih => exact ⟨Or.inl (ih rep).1,(ih rep).2⟩
  | right _ ih => exact ⟨Or.inr (ih rep).1,(ih rep).2⟩
  | seq _ _ ih ih' =>
    obtain ⟨a,rep'⟩ := ih rep
    obtain ⟨b,rep''⟩ := ih' rep'
    exact ⟨⟨_,a,_,b,rfl⟩,rep''⟩

theorem thread (cert : Accepted ctx fn) (scope : Scoped p s) (rep : Represents s.bytes m)
    (h : spec p s layout y) :
    ∃ ns t u, y = .ok (ns,t) ∧ Threads cert p s m ns t u ∧ Represents t.bytes u := by
  induction p generalizing s m y with
  | skip => exact ⟨_,_,_,h,.skip,rep⟩
  | call c =>
    obtain ⟨_,n,t,u,_,eq,step⟩ := completes cert scope.2 scope.1.1 rep
    obtain ⟨z,hz,ret⟩ := h
    rw [show z = .ok (n,t) from hz.trans eq] at ret
    exact ⟨_,_,_,ret,.call step,outputRep step⟩
  | choice p q a b =>
    cases h with
    | inl hp =>
      obtain ⟨ns,t,u,eq,w,r⟩ := a scope.1 rep hp
      exact ⟨_,_,_,eq,.left w,r⟩
    | inr hq =>
      obtain ⟨ns,t,u,eq,w,r⟩ := b scope.2 rep hq
      exact ⟨_,_,_,eq,.right w,r⟩
  | seq p q a b =>
    obtain ⟨z,first,more⟩ := h
    obtain ⟨ns,t,u,rfl,w,r⟩ := a scope.1 rep first
    obtain ⟨k,last,ret⟩ := more
    obtain ⟨ms,v,f,rfl,w',r'⟩ := b (scope.2 ns t first) r last
    exact ⟨_,_,_,ret,.seq w w',r'⟩

theorem threaded (cert : Accepted ctx fn) (h : Scoped p s) (rep : Represents s.bytes m)
    (y : Outcome) :
    runs oracle p s layout y ↔
      ∃ ns t u, y = .ok (ns,t) ∧ Threads cert p s m ns t u ∧ Represents t.bytes u := by
  rw [← runs_iff cert h y]
  constructor
  · intro ran
    exact thread cert h rep ((programs cert h y).mp ran)
  · rintro ⟨ns,t,u,rfl,w,_⟩
    exact (project w rep).1

theorem order (cert : Accepted ctx fn) {d : Domain}
    (scope : ∀ s l, d s l → l = layout ∧ Scoped p s ∧ Scoped q s) :
    RefinesOn d (runs oracle p) (runs oracle q) ↔
      RefinesOn d (runs (target cert) p) (runs (target cert) q) := by
  constructor <;> intro h s l hd y ran <;> obtain ⟨rfl,hp,hq⟩ := scope s l hd
  · exact (runs_iff cert hq y).mpr (h s _ hd y ((runs_iff cert hp y).mp ran))
  · exact (runs_iff cert hq y).mp (h s _ hd y ((runs_iff cert hp y).mpr ran))

theorem roundtrip (cert : Accepted ctx fn) (x : UInt64) (hx : x.toNat < 16384)
    (hs : Backing s) (rep : Represents s.bytes m) :
    ∃ t u, Threads cert (CodecOracle.pair x) s m [measured x, measured x] t u ∧
      t.events.back? = some ⟨.store, .result, 32, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → present u (32+i) (x.toNat / 256^i).toUInt8 := by
  have scope : Scoped (CodecOracle.pair x) s := CodecOracle.put_first hx trivial hs
  obtain ⟨t,res,event,bytes⟩ := CodecOracle.roundtrip x hx s hs
  have run := (res _).mpr rfl
  obtain ⟨_,_,u,eq,w,rep'⟩ := (threaded cert scope rep _).mp run
  cases Except.ok.inj eq
  have ht := CodecOracle.frame scope run
  refine ⟨t,u,w,event,fun i hi => rep'.read (by omega) ?_⟩
  have h := bytes i hi
  have base : t.base = 0 := ht.1.symm.trans hs.1
  simp only [Short.byteAt?, base, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h
  cases e : t.bytes[32+i]? <;> simp [e] at h
  rw [h]

theorem returns (cert : Accepted ctx fn) (plan : Plan (initial pc x) m ticks tape u count) :
    Returns cert (inputs pc x) m ticks tape u count := by
  obtain ⟨ys,w,r⟩ := plan.walk cert (s := ⟨.empty ctx,m⟩) (by intro i v h; cases h) rfl
  exact ⟨ys,w,w.function cert,r⟩

open CodecOracle (ready ShortProgram)

theorem preserved (w : Threads cert p s m ns t u) (hp : ShortProgram p)
    (hs : ready s layout) (rep : Represents s.bytes m) : ready t layout := by
  induction w with
  | skip => exact hs
  | call step =>
    have h := CodecOracle.ready_scoped hp hs
    obtain ⟨_,_,_,_,_,run,_,ht,inp,_⟩ := execution cert h.1 h.2 rep
    obtain ⟨_,_,rfl,_⟩ := run.unique step
    exact ⟨rfl,ht,inp⟩
  | left _ ih => exact ih hp.1 hs rep
  | right _ ih => exact ih hp.2 hs rep
  | seq a _ ih ih' => exact ih' hp.2 (ih hp.1 hs rep) (project a rep).2

theorem reach (cert : Accepted ctx fn) (hp : ShortProgram p) :
    ∀ s l, ready s l → ∀ ns t, runs (target cert) p s l (.ok (ns,t)) → ready t l := by
  intro s l hs ns t hy
  cases hs.1
  have h := CodecOracle.ready_scoped hp hs
  obtain ⟨m,rep⟩ := representable s.bytes hs.2.1.2.1
  obtain ⟨_,_,_,eq,w,_⟩ := thread cert h rep ((programs cert h _).mp hy)
  cases Except.ok.inj eq
  exact preserved w hp hs rep

end ShortVeir.Proofs
