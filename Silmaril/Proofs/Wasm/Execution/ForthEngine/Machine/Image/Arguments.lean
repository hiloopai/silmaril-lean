module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Lanes

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {p : Nat}

theorem baseIndex (h : Rep im s) (hp : p ≤ s.data.length) :
    im (.hdr .sp) - index p = index (s.data.length - p) := by
  rw [h.sp]
  conv => lhs; lhs; rw [show s.data.length = s.data.length - p + p by omega]
  exact backIndex _ _

theorem arguments (h : Rep im s) (hp : p ≤ s.data.length) :
    (List.range p).map (fun i => im (.slot .data (im (.hdr .sp) - index p + index i))) =
      (s.data.take p).reverse := by
  rw [baseIndex h hp]
  apply List.ext_getElem
  · simp [List.length_take_of_le hp]
  intro i h₁ h₂
  have hi : i < p := by simpa using h₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
    List.getElem_take, List.length_take_of_le hp]
  have read := stackRead h.data (i := p - 1 - i) (by omega)
  rw [show s.data.length - 1 - (p - 1 - i) = s.data.length - p + i by omega] at read
  simpa only [index, BitVec.ofNat_add] using read

theorem stackDrop {xs : List Cell} {l : Lane} (h : StackAt im l xs) (n : Nat) :
    StackAt im l (xs.drop n) := by
  induction n generalizing xs with
  | zero => exact h
  | succ n ih =>
    cases xs with
    | nil => trivial
    | cons a xs => exact ih h.2

variable {write : Cell → Image → List Cell → Image}

theorem frame (hw : WritesDown write) {base : Cell} {ys : List Cell} {loc : Loc}
    (h : ∀ i < ys.length, loc ≠ .slot .data (base + index i)) :
    write base im ys loc = im loc := by
  induction ys generalizing im with
  | nil => rw [hw.nil]
  | cons x xs ih =>
    have hn : xs.length < (x :: xs).length := by simp
    rw [hw.cons, ih (fun i hi => h i (Nat.lt_trans hi hn)), Image.put_other _ _ (h _ hn)]

private theorem stackWritten (hw : WritesDown write) {tail : List Cell}
    (ht : StackAt im .data tail) (ys : List Cell) (hn : tail.length + ys.length < 2^32) :
    StackAt (write (index tail.length) im ys) .data (ys ++ tail) := by
  induction ys generalizing im with
  | nil => simpa [hw.nil] using ht
  | cons x xs ih =>
    have hk : tail.length + xs.length < 2^32 := by simp only [List.length_cons] at hn; omega
    have pos : index tail.length + index xs.length = index (tail.length + xs.length) :=
      (BitVec.ofNat_add _ _).symm
    rw [hw.cons, pos, List.cons_append, StackAt, List.length_append, Nat.add_comm xs.length]
    constructor
    · rw [frame hw, Image.put_self]
      intro i hi
      have ne : index (tail.length + i) ≠ index (tail.length + xs.length) :=
        indexLT (by omega) hk
      rw [show index tail.length + index i = index (tail.length + i) from (BitVec.ofNat_add _ _).symm]
      simp [ne.symm]
    · apply ih _ hk
      exact (stackAbove tail .data _ (by omega) hk).mpr ht

theorem replace (h : Rep im s) (hw : WritesDown write) (hp : p ≤ s.data.length)
    (ys : List Cell) (hn : s.data.length - p + ys.length < 2^32) :
    let base := im (.hdr .sp) - index p
    let out := write base im ys
    Rep ((out.put (.hdr .sp) (base + index ys.length)).put (.hdr .pc) (s.pc + 1))
      (s.next (ys ++ s.data.drop p)) := by
  dsimp only
  rw [baseIndex h hp]
  let depth := s.data.length - p
  let out := write (index depth) im ys
  have hdr (k : Header) : out (.hdr k) = im (.hdr k) :=
    frame hw (by simp)
  have other (l : Lane) (i : Cell) (ne : l ≠ .data) : out (.slot l i) = im (.slot l i) :=
    frame hw (by simp [ne])
  have code : CodeAt out s.code := by simpa [CodeAt, other] using h.code
  have ret (xs : List Cell) : StackAt out .ret xs ↔ StackAt im .ret xs := by
    induction xs <;> simp [StackAt, *]
  have stack : StackAt out .data (ys ++ s.data.drop p) := by
    have st := stackWritten hw (stackDrop h.data p) ys (by simpa using hn)
    simpa [out, depth] using st
  change Rep ((out.put _ _).put _ _) _
  simp [repIff, State.next, stackHdr, codeHdr, hdr, code, ret, stack, h.rp, h.len, h.ret]
  rw [Nat.add_comm ys.length]
  exact (BitVec.ofNat_add _ _).symm

variable {b : Bounds} {env : Env} {id : Cell} {r : Request}

theorem requestArgs (h : Rep im s) (pre : preflight b env s id = .ok r) :
    let base := im (.hdr .sp) - index r.args.length
    (List.range r.args.length).map (fun i => im (.slot .data (base + index i))) = r.args := by
  obtain ⟨_, _, split, _⟩ := preflight_ok pre
  have hp : r.args.length ≤ s.data.length := by simp [← split]
  dsimp only
  rw [arguments h hp, ← split]
  simp

theorem requestCommit (h : Rep im s) (hw : WritesDown write)
    (pre : preflight b env s id = .ok r) (ys : List Cell) (arity : ys.length = r.outputs) :
    let base := im (.hdr .sp) - index r.args.length
    let out := write base im ys.reverse
    Rep ((out.put (.hdr .sp) (base + index r.outputs)).put (.hdr .pc) (s.pc + 1))
      (commit s r ys) := by
  obtain ⟨_, _, split, bound⟩ := preflight_ok pre
  have hp : r.args.length ≤ s.data.length := by simp [← split]
  have hn : s.data.length - r.args.length + ys.reverse.length < 2^32 := by
    simpa [← split, arity] using Nat.lt_of_le_of_lt bound b.data.isLt
  simpa [arity, ← split, commit] using replace h hw hp ys.reverse hn

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
