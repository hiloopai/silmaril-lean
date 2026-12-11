module

public import Silmaril.Prelude.Pages.Read.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Prelude.Pages.Read

public section
namespace Silmaril.PageRead

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

section
variable [ByteSource α]

theorem readExact?_eq_some_iff (src : α) (off n : Nat) (bs : List UInt8) :
    readExact? src off n = some bs ↔
      bs.length = n ∧ ∀ i < n, ByteSource.byte? src (off + i) = bs[i]? :=
  Proofs.Prelude.Pages.Read.readExact?_eq_some_iff src off n bs

theorem readExact?_isSome_iff (src : α) (off n : Nat) :
    (readExact? src off n).isSome ↔ ∀ i < n, (ByteSource.byte? src (off + i)).isSome :=
  Proofs.Prelude.Pages.Read.readExact?_isSome_iff src off n

theorem ofReader_eq_some_iff (size : Nat) (byte? : Nat → Option UInt8)
    (number : Nat) (bs : List UInt8) :
    ofReader size byte? number = some bs ↔
      0 < size ∧ 0 < number ∧ bs.length = size ∧
        ∀ i < size, byte? ((number - 1) * size + i) = bs[i]? :=
  Proofs.Prelude.Pages.Read.ofReader_eq_some_iff size byte? number bs

theorem dense_hasCount [Extent α] {src : α} (h : Dense src) {size : Nat} (hs : 0 < size) :
    HasCount (Source.pages size src) (Extent.length src / size) :=
  Proofs.Prelude.Pages.Read.dense_hasCount h hs

theorem ofReader_one_iff {f g : Nat → Option UInt8} :
    PageRead.Equiv (ofReader 1 f) (ofReader 1 g) ↔ f = g :=
  Proofs.Prelude.Pages.Read.ofReader_one_iff

end

theorem consistent [Source α] [LawfulSource α] (src : α) (size : Nat) :
    Consistent size (Source.pages size src) :=
  let ⟨f, hf⟩ := LawfulSource.agrees src
  ⟨f, hf size⟩

theorem Consistent.success {size number : Nat} {r : PageRead} {bs : List UInt8}
    (h : Consistent size r) (hr : r number = some bs) :
    0 < size ∧ 0 < number ∧ bs.length = size :=
  let ⟨f, hf⟩ := h
  let ⟨hs, hn, hl, _⟩ := (ofReader_eq_some_iff size f number bs).mp (hf _ _ hr)
  ⟨hs, hn, hl⟩

/-- At one width, distinct positive page numbers cover disjoint byte intervals.
Exact successful reads therefore admit a common sparse byte image. This gives
no extent, density or agreement with readers at other widths. -/
theorem consistent_of_success {size : Nat} {r : PageRead}
    (h : ∀ p bs, r p = some bs → 0 < size ∧ 0 < p ∧ bs.length = size) :
    Consistent size r :=
  Proofs.Prelude.Pages.Read.consistent_of_success h

/-- Two successes at different widths must agree at every shared absolute address. -/
theorem overlap [Source α] [LawfulSource α] (src : α)
    {s t p q i j : Nat} {xs ys : List UInt8}
    (hx : Source.pages s src p = some xs) (hy : Source.pages t src q = some ys)
    (hi : i < s) (hj : j < t) (he : (p - 1) * s + i = (q - 1) * t + j) :
    xs[i]? = ys[j]? := by
  obtain ⟨f, hf⟩ := LawfulSource.agrees src
  rw [← ((ofReader_eq_some_iff _ _ _ _).mp (hf _ _ _ hx)).2.2.2 i hi,
      ← ((ofReader_eq_some_iff _ _ _ _).mp (hf _ _ _ hy)).2.2.2 j hj, he]

theorem equiv_iff_eq (r s : PageRead) : Equiv r s ↔ r = s :=
  ⟨funext, fun h => h ▸ fun _ => rfl⟩

/-- Transport any computation or proposition depending only on the page projection. -/
theorem Equiv.transport {r s : PageRead} (h : Equiv r s) (f : PageRead → α) :
    f r = f s := congrArg f (funext h)

variable {size : Nat}

instance [Source α] (a : α) : Equivalent size a a := ⟨fun _ => rfl⟩

theorem Equivalent.symm [Source α] [Source β] {a : α} {b : β}
    (h : Equivalent size a b) : Equivalent size b a := ⟨fun i => (h.equiv i).symm⟩

theorem Equivalent.trans [Source α] [Source β] [Source γ] {a : α} {b : β} {c : γ}
    (h : Equivalent size a b) (k : Equivalent size b c) : Equivalent size a c :=
  ⟨fun i => (h.equiv i).trans (k.equiv i)⟩

theorem equivalent_of_byte_eq [ByteSource α] [ByteSource β] {a : α} {b : β}
    (h : ∀ i, ByteSource.byte? a i = ByteSource.byte? b i) : Equivalent size a b :=
  ⟨fun i => congrArg (fun f => ofReader size f i) (funext h)⟩

/-- Byte preservation is exactly the round-trip criterion across *all* widths. -/
theorem equivalent_all_iff [ByteSource α] [ByteSource β] (a : α) (b : β) :
    (∀ n, Equivalent n a b) ↔ ByteSource.byte? a = ByteSource.byte? b :=
  ⟨fun h => ofReader_one_iff.mp (h 1).equiv,
    fun h _ => equivalent_of_byte_eq (congrFun h)⟩

theorem dense_list (xs : List UInt8) : Dense xs := by
  intro i
  change xs[i]?.isSome ↔ i < xs.length
  simp

theorem byteArray_byte_eq (xs : ByteArray) (i : Nat) : xs[i]? = xs.data.toList[i]? := by
  rw [Array.getElem?_toList]
  rfl

theorem dense_byteArray (xs : ByteArray) : Dense xs := by
  intro i
  change xs[i]?.isSome ↔ i < xs.size
  rw [byteArray_byte_eq]; exact dense_list xs.data.toList i

theorem byteArray_equivalent (xs : ByteArray) : Equivalent size xs xs.data.toList :=
  equivalent_of_byte_eq (byteArray_byte_eq xs)

theorem dense_kbytes (xs : KBytes) : Dense xs := by
  intro i
  change (xs.get? i).isSome ↔ i < xs.len
  simp [KBytes.get?]

theorem kbytes_equivalent (xs : KBytes) (h : xs.wf = true) : Equivalent size xs xs.toList :=
  equivalent_of_byte_eq (KBytes.get?_eq xs h)

theorem kbytes_equivalent_of_equiv {xs ys : KBytes} (hx : xs.wf = true) (hy : ys.wf = true)
    (h : KBytes.Equiv xs ys) : Equivalent size xs ys :=
  (kbytes_equivalent xs hx).trans (h.symm ▸ (kbytes_equivalent ys hy).symm)

end Silmaril.PageRead
