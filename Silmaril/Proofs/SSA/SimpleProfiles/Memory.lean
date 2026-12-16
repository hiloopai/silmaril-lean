module

public import Silmaril.SSA.SimpleProfiles.Defs
public import Silmaril.Prelude.Bytes.Digits.Thms

/-! # Proofs about shared little-endian bytes and simple SSA memory effects -/

public section

namespace Silmaril.Proofs.SSA.SimpleProfiles

open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI renaming Ty → Scalar

variable {α : Type}

theorem allowed_buffer (t : Scalar) (p : BitVec 64) (n off : Nat) :
    Allowed [⟨p.toNat, n⟩] t p off ↔
      p ≠ 0#64 ∧ p.toNat + off + byteCount t ≤ 2^64 ∧ off + byteCount t ≤ n := by
  simp [Allowed, Span.covers, window, Nat.add_assoc]

private theorem bytes_ext (h k : Heap) (s : Span)
    (agree : ∀ i, s.contains i → h i = k i) : bytes h s = bytes k s := by
  unfold bytes
  apply List.map_congr_left
  intro i hi
  apply agree
  simp only [List.mem_range] at hi
  unfold Span.contains
  omega

theorem load_congr (h k : Heap) (t : Scalar) (a : Nat)
    (agree : ∀ i, (Span.mk a (byteCount t)).contains i → h i = k i) :
    load h t a = load k t a := by
  unfold load
  rw [bytes_ext h k _ agree]

theorem store_frame (h : Heap) (t : Scalar) (a : Nat) (v : t.Val) (i : Nat)
    (outside : ¬(Span.mk a (byteCount t)).contains i) : store h t a v i = h i := by
  simp [store, outside]

private theorem bytes_store (h : Heap) (t : Scalar) (a : Nat) (v : t.Val) :
    bytes (store h t a v) ⟨a, byteCount t⟩ = KBytes.unpack (byteCount t) v.toNat := by
  unfold bytes
  apply List.ext_getElem
  · simp [KBytes.length_unpack]
  intro i hi hj
  have hin : (Span.mk a (byteCount t)).contains (a + i) := by
    simpa [Span.contains, KBytes.length_unpack] using hj
  simp [store, hin, List.getElem?_eq_getElem hj]

private theorem scalar_pow (t : Scalar) : 256 ^ byteCount t = 2 ^ t.width := by
  cases t <;> decide

theorem store_load_self (h : Heap) (t : Scalar) (a : Nat) :
    store h t a (load h t a) = h := by
  let bs := bytes h ⟨a, byteCount t⟩
  have len : bs.length = byteCount t := by simp [bs, bytes]
  have unpacked : KBytes.unpack (byteCount t) (KBytes.leVal bs) = bs := by
    rw [← len, KBytes.unpack_leVal]
  have bounded : KBytes.leVal bs % 2^t.width = KBytes.leVal bs := by
    rw [← scalar_pow, ← KBytes.leVal_unpack, unpacked]
  have digits : KBytes.unpack (byteCount t) (load h t a).toNat = bs := by
    change KBytes.unpack _ (KBytes.leVal bs % 2^t.width) = bs
    rw [bounded, unpacked]
  funext i
  by_cases hi : (Span.mk a (byteCount t)).contains i
  · have hj : i - a < bs.length := by simp [Span.contains] at hi; omega
    have back : a + (i - a) = i := Nat.add_sub_of_le hi.1
    simp only [store, hi, ↓reduceIte, digits, List.getElem?_eq_getElem hj, Option.getD_some]
    simp [bs, bytes, back]
  · exact store_frame h t a _ i hi

theorem load_store_self (h : Heap) (t : Scalar) (a : Nat) (v : t.Val) :
    load (store h t a v) t a = v := by
  unfold load
  rw [bytes_store, KBytes.leVal_unpack]
  rw [scalar_pow, Nat.mod_eq_of_lt v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem outside_of_disjoint {s a : Span} (sep : s.disjoint a)
    {i : Nat} (hi : a.contains i) : ¬s.contains i := by
  unfold Span.contains Span.disjoint at *
  omega

theorem load_store_disjoint (h : Heap) (t u : Scalar) (a b : Nat) (v : t.Val)
    (sep : (Span.mk a (byteCount t)).disjoint ⟨b, byteCount u⟩) :
    load (store h t a v) u b = load h u b := by
  apply load_congr
  exact fun i hi => store_frame h t a v i (outside_of_disjoint sep hi)

theorem store_commute (h : Heap) (t u : Scalar) (a b : Nat) (v : t.Val) (w : u.Val)
    (sep : (Span.mk a (byteCount t)).disjoint ⟨b, byteCount u⟩) :
    store (store h t a v) u b w = store (store h u b w) t a v := by
  funext i
  by_cases hi : (Span.mk b (byteCount u)).contains i
  · simp [store, hi, outside_of_disjoint sep hi]
  · simp [store, hi]

private theorem granted {gs : List Span} {t : Scalar} {ptr : BitVec 64} {off i : Nat}
    (ok : Allowed gs t ptr off) (hin : (window t ptr off).contains i) :
    ∃ s ∈ gs, s.contains i := by
  obtain ⟨s, hs, covers⟩ := ok.2.2
  refine ⟨s, hs, ?_⟩
  unfold Span.covers Span.contains at *
  omega

theorem runMem_frame (g : Grants) (p : Tree memory α) (h h' : Heap) (a : α)
    (ok : p.runMem g h = some (a, h')) (i : Nat) (outside : ∀ s ∈ g.writes, ¬s.contains i) :
    h' i = h i := by
  induction p generalizing h with
  | done v =>
    simp [Tree.runMem] at ok
    rw [ok.2]
  | ask op args next ih =>
    cases op with
    | load t off =>
      obtain ⟨ptr, ⟨⟩⟩ := args
      simp only [Tree.runMem] at ok
      split at ok
      · exact ih _ h ok
      · cases ok
    | store t off =>
      obtain ⟨ptr, v, ⟨⟩⟩ := args
      simp only [Tree.runMem] at ok
      split at ok
      · rename_i allowed
        rw [ih () _ ok]
        apply store_frame
        intro hi
        obtain ⟨s, hs, hi⟩ := granted allowed hi
        exact outside s hs hi
      · cases ok

theorem runMem_agree (g : Grants) (p : Tree memory α) (h k : Heap) (keep : Nat → Prop)
    (agree : ∀ s ∈ g.reads, ∀ i, s.contains i → h i = k i)
    (cells : ∀ i, keep i → h i = k i) :
    Option.Rel (fun x y : α × Heap => x.1 = y.1 ∧ ∀ i, keep i → x.2 i = y.2 i)
      (p.runMem g h) (p.runMem g k) := by
  induction p generalizing h k with
  | done => exact .some ⟨rfl, cells⟩
  | ask op args next ih =>
    cases op with
    | load t off =>
      obtain ⟨ptr, ⟨⟩⟩ := args
      simp only [Tree.runMem]
      split
      · rename_i allowed
        have same : load h t (ptr.toNat + off) = load k t (ptr.toNat + off) := by
          apply load_congr
          intro i hi
          obtain ⟨s, hs, hi⟩ := granted allowed hi
          exact agree s hs i hi
        erw [same]
        exact ih _ h k agree cells
      · exact .none
    | store t off =>
      obtain ⟨ptr, v, ⟨⟩⟩ := args
      simp only [Tree.runMem]
      split
      · apply ih
        · intro s hs i hi
          simp [store, agree s hs i hi]
        · intro i hi
          simp [store, cells i hi]
      · exact .none

theorem runMem_reads (g : Grants) (p : Tree memory α) (h k : Heap)
    (agree : ∀ s ∈ g.reads, ∀ i, s.contains i → h i = k i) :
    (p.runMem g h).map Prod.fst = (p.runMem g k).map Prod.fst := by
  have hr := runMem_agree g p h k (fun _ => False) agree (fun _ hf => hf.elim)
  generalize p.runMem g h = x, p.runMem g k = y at *
  cases hr with
  | none => rfl
  | some h => exact congrArg some h.1

theorem forward (g : Grants) (h : Heap) (t : Scalar) (p q : BitVec 64) (a b : Nat)
    (v : t.Val) (k : t.Val → Tree memory α)
    (same : p.toNat + a = q.toNat + b) (readable : Allowed g.reads t q b) :
    ((writeField t p a v).bind fun _ => (readField t q b).bind k).runMem g h =
      ((writeField t p a v).bind fun _ => k v).runMem g h := by
  simp only [readField, writeField, Tree.bind, Tree.runMem]
  split
  · simp only [← same, load_store_self]
  · rfl

theorem hoist (g : Grants) (h : Heap) (t u : Scalar) (p q : BitVec 64) (a b : Nat)
    (v : t.Val) (k : u.Val → Tree memory α)
    (sep : (window t p a).disjoint (window u q b)) :
    ((writeField t p a v).bind fun _ => (readField u q b).bind k).runMem g h =
      ((readField u q b).bind fun x => (writeField t p a v).bind fun _ => k x).runMem g h := by
  have same := load_store_disjoint h t u (p.toNat + a) (q.toNat + b) v sep
  simp only [readField, writeField, Tree.bind, Tree.runMem]
  by_cases wr : Allowed g.writes t p a <;> by_cases rd : Allowed g.reads u q b <;>
    simp [wr, rd, same]

theorem swapWrites (g : Grants) (h : Heap) (t u : Scalar) (p q : BitVec 64) (a b : Nat)
    (v : t.Val) (w : u.Val) (k : Tree memory α)
    (sep : (window t p a).disjoint (window u q b)) :
    ((writeField t p a v).bind fun _ => (writeField u q b w).bind fun _ => k).runMem g h =
      ((writeField u q b w).bind fun _ => (writeField t p a v).bind fun _ => k).runMem g h := by
  have same := store_commute h t u (p.toNat + a) (q.toNat + b) v w sep
  simp only [writeField, Tree.bind, Tree.runMem]
  by_cases wp : Allowed g.writes t p a <;> by_cases wq : Allowed g.writes u q b <;>
    simp [wp, wq, same]

theorem runMem_bind (g : Grants) (h : Heap) {β : Type} (p : Tree memory α)
    (k : α → Tree memory β) :
    (p.bind k).runMem g h = (p.runMem g h).bind (fun (a, mid) => (k a).runMem g mid) := by
  induction p generalizing h with
  | done => rfl
  | ask op args next ih =>
    cases op with
    | load t off =>
      obtain ⟨ptr, ⟨⟩⟩ := args
      simp only [Tree.runMem, Tree.bind]
      split
      · apply ih
      · rfl
    | store t off =>
      obtain ⟨ptr, v, ⟨⟩⟩ := args
      simp only [Tree.runMem, Tree.bind]
      split
      · apply ih
      · rfl

end Silmaril.Proofs.SSA.SimpleProfiles
