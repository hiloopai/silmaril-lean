module

public import Silmaril.Process.Mt.MaurerPGA.Defs
public import Silmaril.Process.Mt.Drf.Thms
public import Silmaril.Semantics.Maurer.Thms
import Silmaril.Proofs.Process.Mt.MaurerPGA.Placement
import Silmaril.Proofs.Process.Mt.MaurerPGA.Ownership
import Silmaril.Proofs.Process.Mt.MaurerPGA.Mutex
import Silmaril.Proofs.Process.Mt.MaurerPGA.Projection

@[expose] public section

namespace Silmaril.Process.Mt.MaurerPGA

open Silmaril.Semantics
open Silmaril.Elgot.ITree (vis ret diverge)
open Silmaril.Process.Mt.Csl Silmaril.Process.Mt.Csl.Proc
open Silmaril.X86.MemEvent (Event)

variable {H γ : Type} {size : H → Nat}

theorem Placement.address_injective (p : Placement size) : Function.Injective p.address :=
  Proofs.Process.Mt.MaurerPGA.address_injective p

@[simp] theorem Placement.decode_address (p : Placement size) (a : Addr size) : p.decode (p.address a) = some a :=
  Proofs.Process.Mt.MaurerPGA.decode_address p a

theorem Placement.address_decode (p : Placement size) {w : Nat} {a : Addr size}
    (h : p.decode w = some a) : p.address a = w :=
  Proofs.Process.Mt.MaurerPGA.address_decode p h

theorem checkSpan_relocate {p q : Placement size} {m m' : Memory}
    (agree : p.Agrees q m m') (access : Access) (a : Span size) :
    m.checkSpan access (p.address a.start) a.width =
      m'.checkSpan access (q.address a.start) a.width :=
  Proofs.Process.Mt.MaurerPGA.checkSpan_relocate agree access a

theorem read_relocate {p q : Placement size} {m m' : Memory}
    (agree : p.Agrees q m m') (a : Span size) :
    m.readBytes (p.address a.start) a.width = m'.readBytes (q.address a.start) a.width :=
  Proofs.Process.Mt.MaurerPGA.read_relocate agree a

theorem event_covers (p : Placement size) (a : Span size) (kind : X86.MemEvent.Kind) (w : Nat) :
    (a.event p kind).Covers w ↔ ∃ x ∈ a.footprint, p.address x = w :=
  Proofs.Process.Mt.MaurerPGA.event_covers p a kind w

theorem write_relocate {p q : Placement size} {m m' out : Memory}
    (agree : p.Agrees q m m') {a : Span size} {bs : List Byte} (len : bs.length = a.width)
    (hw : m.writeBytes (p.address a.start) bs = some out) :
    ∃ out', m'.writeBytes (q.address a.start) bs = some out' ∧ p.Agrees q out out' :=
  Proofs.Process.Mt.MaurerPGA.write_relocate agree len hw

@[simp] theorem head_vis (a : Action size γ) (next : Bool → Thread size γ) :
    head (cursorEquiv (vis (.action a) next)) = .action a next :=
  Proofs.Process.Mt.MaurerPGA.head_vis a next

@[simp] theorem head_ret (r : PUnit) :
    head (cursorEquiv (ret r : Thread size γ)) = .done :=
  Proofs.Process.Mt.MaurerPGA.head_ret r

@[simp] theorem head_diverge : head (cursorEquiv (Silmaril.Elgot.ITree.diverge : Thread size γ)) = .silent :=
  Proofs.Process.Mt.MaurerPGA.head_diverge

theorem plain_relocate {s : State size γ} {q : Placement size} {m mq m' : Memory}
    {l : Local size} {next : Bool → Thread size γ} {t : Nat} {g : γ}
    {s' : State size γ} {es : List Event} (agree : s.placement.Agrees q m mq)
    (hc : head s.cursor = .action (.local l) next)
    (step : (isa size γ).step t s m g (.step s' (some es) m')) :
    ∃ mq', s.placement.Agrees q m' mq' ∧
      (isa size γ).step t (s.relocate q) mq g
        (.step (s'.relocate q) (some (es.map (relocateEvent s.placement q))) mq') :=
  Proofs.Process.Mt.MaurerPGA.plain_relocate agree hc step

theorem register_prefix_step (t : Nat) (s : State size γ) (m : Memory) (g : γ) (op : Maurer.Op Nat X86.Word) :
    (isa size γ).step t (s.prefixRegisters op) m g
      (.step { s with regs := op s.regs } (some []) m) :=
  Proofs.Process.Mt.MaurerPGA.register_prefix_step t s m g op

theorem commute_register_prefixes (t : Nat) (s : State size γ) (m : Memory) (g : γ)
    {first second : Maurer.Op Nat X86.Word} {I₁ O₁ I₂ O₂ : Set Nat}
    (h₁ : Maurer.RespectsFootprint first I₁ O₁) (h₂ : Maurer.RespectsFootprint second I₂ O₂)
    (out : Disjoint O₁ O₂) (cross₁ : Disjoint O₁ I₂) (cross₂ : Disjoint O₂ I₁) :
    let finish := { s with regs := second (first s.regs) }
    RegisterPair t s m g first second finish ∧ RegisterPair t s m g second first finish :=
  Proofs.Process.Mt.MaurerPGA.commute_register_prefixes t s m g h₁ h₂ out cross₁ cross₂

theorem local_effect {s : State size γ} {m m' : Memory} {es : List Event}
    {next : Bool → Thread size γ} {l : Local size} {s' : State size γ}
    {t : Nat} {g : γ} (hc : head s.cursor = .action (.local l) next)
    (hs : (isa size γ).step t s m g (.step s' (some es) m')) :
    (∀ w, accLocs (some es) (.byte w) ↔ ∃ a ∈ l.footprint, s.placement.address a = w) ∧
    m.WritesWithin m' (fun w => ∃ a ∈ l.footprint, s.placement.address a = w) :=
  Proofs.Process.Mt.MaurerPGA.local_effect hc hs

theorem local_ready {p : Placement size} {G : Glob γ} {l : Local size}
    {h : ResourceHeap γ} (regs : Registers) (owns : Owns p h l.footprint)
    (ag : (store γ).Agrees h G) (perm : l.Permitted p G.mem) :
    ((l.effect regs).run p regs G.mem).isSome :=
  Proofs.Process.Mt.MaurerPGA.local_ready regs owns ag perm

theorem local_locOk {s : State size γ} {r : TRec (State size γ)} {l : Local size}
    {h : Heap Loc (Val γ)} {t : Nat} {next : Bool → Thread size γ}
    {P : PrimTable γ} {base : Base γ} {K : TRec (State size γ) → Heap Loc (Val γ) → Prop}
    (hr : r.st = .run s) (hc : head s.cursor = .action (.local l) next)
    (owns : Owns s.placement h l.footprint)
    (permitted : ∀ G, (store γ).Agrees h G → l.Permitted s.placement G.mem)
    (cont : ∀ G rs reply es m', (store γ).Agrees h G →
      (l.effect s.regs).run s.placement s.regs G.mem = some (rs, reply, es, m') →
      K { r with st := .run (s.resume next reply rs) } ((store γ).cut h { G with mem := m' })) :
    LocOk (procT (isa size γ) P base) K t r h :=
  Proofs.Process.Mt.MaurerPGA.local_locOk hr hc owns permitted cont

variable {L : MutexLayout} {t : Nat} {R : HProp Loc (Val γ)} {B : ResourceHeap γ}

theorem waiting_free_disjoint (L : MutexLayout) (t : Nat) (B : ResourceHeap γ)
    (noLocks : ∀ b, B (.lock b) = none) : Heap.Disjoint (L.waiting t) (L.free B) :=
  Proofs.Process.Mt.MaurerPGA.waiting_free_disjoint L t B noLocks

theorem acquire_ok (noLocks : ∀ B, R B → ∀ b, B (.lock b) = none) :
    PrimOk (S := store γ) (MutexInvariant L R) acquire
      (fun _ h' => ∃ B, R B ∧ h' = L.inside t B) t [L.lock] (L.waiting t) :=
  Proofs.Process.Mt.MaurerPGA.acquire_ok noLocks

theorem release_ok (noLocks : ∀ B, R B → ∀ b, B (.lock b) = none) (valid : R B) :
    PrimOk (S := store γ) (MutexInvariant L R) release
      (fun _ h' => h' = L.waiting t) t [L.lock] (L.inside t B) :=
  Proofs.Process.Mt.MaurerPGA.release_ok noLocks valid

variable {base : Base γ} {C₀ : MtCfg (State size γ) γ Memory}
  {S : Drf.Sys} {n : Nat} {D₀ : Drf.Cfg S}

theorem sc_replay (X : DrfProjection C₀ base S n D₀) {D : Drf.Cfg S} (h : Drf.ScReach S n D₀ D) :
    ∃ C, MtReach (isa size γ) sc Prim.table base C₀ C ∧ X.relates C D :=
  Proofs.Process.Mt.MaurerPGA.sc_replay X h

theorem drained_replay (X : DrfProjection C₀ base S n D₀) {R : Drf.Cfg S → Drf.Own → Prop}
    (cert : Drf.Cert S n R) {o : Drf.Own} (init : R D₀ o)
    {P : MtCfg (State size γ) γ Memory → Prop}
    (safe : ∀ C, MtReach (isa size γ) sc Prim.table base C₀ C → P C)
    {model : Drf.Model} {D : Drf.BCfg S} (h : Drf.BReach model S n D₀.toB D) (drained : D.Drained) :
    ∃ C, X.relates C ⟨D.ts, D.mem⟩ ∧ P C :=
  Proofs.Process.Mt.MaurerPGA.drained_replay X cert init safe h drained

/-- Equality of extracted threads gives identical initial multithreaded states. -/
theorem start_congr (p : Placement size) (regs : Registers) {x y : PGA.Seq (Action size γ)}
    (h : PGA.extract x = PGA.extract y) : start p x regs = start p y regs :=
  congrArg (fun c => (⟨p, regs, cursorEquiv c⟩ : State size γ)) h

/-- A fused register instruction with independent footprints is insensitive to
the order of its two operations, including its Boolean reply. -/
theorem commute_regs {op₁ op₂ : Maurer.Op Nat X86.Word} {I₁ O₁ I₂ O₂ : Set Nat}
    (h₁ : Maurer.RespectsFootprint op₁ I₁ O₁) (h₂ : Maurer.RespectsFootprint op₂ I₂ O₂)
    (out : Disjoint O₁ O₂) (cross₁ : Disjoint O₁ I₂) (cross₂ : Disjoint O₂ I₁)
    (test : Maurer.Test Nat X86.Word) :
    (Local.regs (size := size) (op₁ ∘ op₂) test) = .regs (op₂ ∘ op₁) test :=
  congrArg (fun op => Local.regs (size := size) op test) (Maurer.commute h₁ h₂ out cross₁ cross₂)

end Silmaril.Process.Mt.MaurerPGA
