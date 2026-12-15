module

public import Silmaril.SSA.SimpleProfiles.Defs
import Silmaril.Proofs.SSA.SimpleProfiles.Memory

/-! # Memory footprints and guarded rewrites for simple SSA bodies -/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles

open SQLite.CallsABI renaming Ty → Scalar

variable {α : Type}

theorem allowed_buffer (t : Scalar) (p : BitVec 64) (n off : Nat) :
    Allowed [⟨p.toNat, n⟩] t p off ↔
      p ≠ 0#64 ∧ p.toNat + off + byteCount t ≤ 2^64 ∧ off + byteCount t ≤ n :=
  Proofs.SSA.SimpleProfiles.allowed_buffer t p n off

theorem load_congr (h k : Heap) (t : Scalar) (a : Nat)
    (agree : ∀ i, (Span.mk a (byteCount t)).contains i → h i = k i) :
    load h t a = load k t a :=
  Proofs.SSA.SimpleProfiles.load_congr h k t a agree

theorem store_frame (h : Heap) (t : Scalar) (a : Nat) (v : t.Val) (i : Nat)
    (outside : ¬(Span.mk a (byteCount t)).contains i) : store h t a v i = h i :=
  Proofs.SSA.SimpleProfiles.store_frame h t a v i outside

theorem store_load_self (h : Heap) (t : Scalar) (a : Nat) :
    store h t a (load h t a) = h :=
  Proofs.SSA.SimpleProfiles.store_load_self h t a

theorem load_store_self (h : Heap) (t : Scalar) (a : Nat) (v : t.Val) :
    load (store h t a v) t a = v :=
  Proofs.SSA.SimpleProfiles.load_store_self h t a v

theorem load_store_disjoint (h : Heap) (t u : Scalar) (a b : Nat) (v : t.Val)
    (sep : (Span.mk a (byteCount t)).disjoint ⟨b, byteCount u⟩) :
    load (store h t a v) u b = load h u b :=
  Proofs.SSA.SimpleProfiles.load_store_disjoint h t u a b v sep

theorem store_commute (h : Heap) (t u : Scalar) (a b : Nat) (v : t.Val) (w : u.Val)
    (sep : (Span.mk a (byteCount t)).disjoint ⟨b, byteCount u⟩) :
    store (store h t a v) u b w = store (store h u b w) t a v :=
  Proofs.SSA.SimpleProfiles.store_commute h t u a b v w sep

/-- Only granted write windows can change. The windows need not be disjoint. -/
theorem runMem_frame (g : Grants) (p : Tree memory α) (h h' : Heap) (a : α)
    (ok : p.runMem g h = some (a, h')) (i : Nat) (outside : ∀ s ∈ g.writes, ¬s.contains i) :
    h' i = h i :=
  Proofs.SSA.SimpleProfiles.runMem_frame g p h h' a ok i outside

/-- Agreement on reads synchronizes success, return values and updates, preserving
agreement on any additional set of initially equal bytes. -/
theorem runMem_agree (g : Grants) (p : Tree memory α) (h k : Heap) (keep : Nat → Prop)
    (agree : ∀ s ∈ g.reads, ∀ i, s.contains i → h i = k i)
    (cells : ∀ i, keep i → h i = k i) :
    Option.Rel (fun x y : α × Heap => x.1 = y.1 ∧ ∀ i, keep i → x.2 i = y.2 i)
      (p.runMem g h) (p.runMem g k) :=
  Proofs.SSA.SimpleProfiles.runMem_agree g p h k keep agree cells

/-- The success bit and result depend only on readable bytes. -/
theorem runMem_reads (g : Grants) (p : Tree memory α) (h k : Heap)
    (agree : ∀ s ∈ g.reads, ∀ i, s.contains i → h i = k i) :
    (p.runMem g h).map Prod.fst = (p.runMem g k).map Prod.fst :=
  Proofs.SSA.SimpleProfiles.runMem_reads g p h k agree

/-- Eliminate an immediately reloaded value, even through a different pointer.
The omitted load must be authorized. The store remains checked. -/
theorem forward (g : Grants) (h : Heap) (t : Scalar) (p q : BitVec 64) (a b : Nat)
    (v : t.Val) (k : t.Val → Tree memory α)
    (same : p.toNat + a = q.toNat + b) (readable : Allowed g.reads t q b) :
    ((writeField t p a v).bind fun _ => (readField t q b).bind k).runMem g h =
      ((writeField t p a v).bind fun _ => k v).runMem g h :=
  Proofs.SSA.SimpleProfiles.forward g h t p q a b v k same readable

/-- Move an independent nonvolatile load before a store. Rejection remains rejection. -/
theorem hoist (g : Grants) (h : Heap) (t u : Scalar) (p q : BitVec 64) (a b : Nat)
    (v : t.Val) (k : u.Val → Tree memory α)
    (sep : (window t p a).disjoint (window u q b)) :
    ((writeField t p a v).bind fun _ => (readField u q b).bind k).runMem g h =
      ((readField u q b).bind fun x => (writeField t p a v).bind fun _ => k x).runMem g h :=
  Proofs.SSA.SimpleProfiles.hoist g h t u p q a b v k sep

/-- Disjoint, nonvolatile writes commute in any continuation. -/
theorem swapWrites (g : Grants) (h : Heap) (t u : Scalar) (p q : BitVec 64) (a b : Nat)
    (v : t.Val) (w : u.Val) (k : Tree memory α)
    (sep : (window t p a).disjoint (window u q b)) :
    ((writeField t p a v).bind fun _ => (writeField u q b w).bind fun _ => k).runMem g h =
      ((writeField u q b w).bind fun _ => (writeField t p a v).bind fun _ => k).runMem g h :=
  Proofs.SSA.SimpleProfiles.swapWrites g h t u p q a b v w k sep

/-- A continuation sees the returned value and the updated heap. -/
theorem runMem_bind (g : Grants) (h : Heap) {β : Type} (p : Tree memory α)
    (k : α → Tree memory β) :
    (p.bind k).runMem g h = (p.runMem g h).bind (fun (a, mid) => (k a).runMem g mid) :=
  Proofs.SSA.SimpleProfiles.runMem_bind g h p k

/-- Try forwarding through an exact byte alias. The returned tree carries
a proof for all heaps, including ones on which the continuation rejects. -/
def forward? (g : Grants) (t : Scalar) (p q : BitVec 64) (a b : Nat)
    (v : t.Val) (k : t.Val → Tree memory α) :
    Option { dst : Tree memory α // ∀ h,
      ((writeField t p a v).bind fun _ => (readField t q b).bind k).runMem g h =
        dst.runMem g h } :=
  if ok : p.toNat + a = q.toNat + b ∧ Allowed g.reads t q b then
    some ⟨(writeField t p a v).bind fun _ => k v,
      fun h => forward g h t p q a b v k ok.1 ok.2⟩
  else none

/-- Try moving a load before a store. The guard checks complete byte
intervals. No certificate is returned for partial overlap. -/
def hoist? (g : Grants) (t u : Scalar) (p q : BitVec 64) (a b : Nat)
    (v : t.Val) (k : u.Val → Tree memory α) :
    Option { dst : Tree memory α // ∀ h,
      ((writeField t p a v).bind fun _ => (readField u q b).bind k).runMem g h =
        dst.runMem g h } :=
  if sep : (window t p a).disjoint (window u q b) then
    some ⟨(readField u q b).bind fun x => (writeField t p a v).bind fun _ => k x,
      fun h => hoist g h t u p q a b v k sep⟩
  else none

end Silmaril.SSA.SimpleProfiles
