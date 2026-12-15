module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Spec

/-! # Layout of structured blocks and their resident dictionary -/

namespace Silmaril.Wasm.Execution.ForthEngine.Source.Proofs

variable {r : Resident} {i : Nat} {ws vs : List InstrPair}

public theorem length_emit (d : Directory) (b : Block) (i : Nat) :
    (b.emit d i).length = b.width := by
  induction b generalizing i <;> simp [Block.emit, Block.width, *] <;> omega

private theorem length_all (d : Directory) (bs : List (String × Block)) (i : Nat) :
    (emitAll d i bs).length = (bs.map (fun (_, b) => b.width + 1)).sum := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => cases b; simp [emitAll, length_emit, ih]; omega

private theorem splitSpan (s : Span r i (ws ++ vs)) :
    Span r i ws ∧ Span r (i + ws.length) vs := by
  constructor
  · intro j w h
    exact s j w ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose).trans h)
  · intro j w h
    rw [Nat.add_assoc]
    apply s
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact h

private theorem consSpan {w : InstrPair} (s : Span r i (w :: ws)) :
    r.code[i]? = some w ∧ Span r (i+1) ws := by
  refine ⟨s 0 w rfl, ?_⟩
  exact (splitSpan (ws := [w]) (vs := ws) s).2

private theorem splitCheck {a b : Except Error Unit}
    (h : (a >>= fun _ => b) = .ok ()) : a = .ok () ∧ b = .ok () := by
  cases a with
  | error e => cases h
  | ok u => exact ⟨rfl, h⟩

/-- This lemma also discharges the obligation each time control traverses
a back edge. Its induction is on syntax, never on an iteration count. -/
public theorem located_start (b : Block) {k : Cont}
    (s : Span r i (b.emit r.directory i)) (h : b.check r.directory.size = .ok ())
    (l : Located r k (i+b.width)) : Located r (b.start k) i := by
  induction b generalizing i k with
  | empty => exact l
  | act a => exact .act (consSpan s).1 l
  | exit => exact .ret (consSpan s).1
  | call n =>
    simp [Block.check] at h
    exact .call (consSpan s).1 h l
  | seq a b ia ib =>
    obtain ⟨sa, sb⟩ := splitSpan s
    rw [length_emit] at sb
    obtain ⟨ha, hb⟩ := splitCheck h
    exact ia sa ha (ib sb hb (by simpa [Block.width, Nat.add_assoc] using l))
  | «until» a ia =>
    obtain ⟨sa, sj⟩ := splitSpan s
    rw [length_emit] at sj
    exact ia sa h (.test (consSpan sj).1 s h l (by simpa [Block.width, Nat.add_assoc] using l))
  | again a ia =>
    obtain ⟨sa, sj⟩ := splitSpan s
    rw [length_emit] at sj
    exact ia sa h (.back (consSpan sj).1 s h l)
  | branch a b ia ib =>
    simp only [Block.emit, List.append_assoc, List.singleton_append] at s
    obtain ⟨c, s⟩ := consSpan s
    obtain ⟨sa, s⟩ := splitSpan s
    rw [length_emit] at s
    obtain ⟨j, sb⟩ := consSpan s
    obtain ⟨ha, hb⟩ := splitCheck h
    have lk : Located r k (i + 1 + a.width + 1 + b.width) := by
      convert l using 1; simp only [Block.width]; omega
    exact .choose c (ia sa ha (.join j lk)) (ib sb hb lk)
  | whileDo a b ia ib =>
    have full := s
    simp only [Block.emit, List.append_assoc, List.singleton_append] at s
    obtain ⟨sa, s⟩ := splitSpan s
    rw [length_emit] at s
    obtain ⟨c, s⟩ := consSpan s
    obtain ⟨sb, sj⟩ := splitSpan s
    rw [length_emit] at sj
    obtain ⟨ha, hb⟩ := splitCheck h
    have lk : Located r k (i + a.width + 1 + b.width + 1) := by
      convert l using 1; simp only [Block.width]; omega
    exact ia sa ha (.choose c (ib sb hb (.back (consSpan sj).1 full h l)) lk)

private theorem installed_start (bs : List (String × Block))
    (hs : Span r i (emitAll r.directory i bs)) (hc : checkAll r.directory.size bs = .ok ()) :
    Installed r bs (offsets i bs) := by
  induction bs generalizing i with
  | nil => exact .nil
  | cons x bs ih =>
    rcases x with ⟨n, b⟩
    obtain ⟨h, hc⟩ := splitCheck hc
    simp only [emitAll, List.append_assoc, List.singleton_append] at hs
    obtain ⟨sb, hs⟩ := splitSpan hs
    rw [length_emit] at hs
    obtain ⟨ret, rest⟩ := consSpan hs
    exact .cons (located_start b sb h (.ret ret)) (ih rest hc)

private theorem length_offsets (bs : List (String × Block)) (i : Nat) :
    (offsets i bs).length = bs.length := by
  induction bs generalizing i with
  | nil => rfl
  | cons x bs ih => cases x; simp [offsets, ih]

public theorem assemble_success_iff (p : Program) (limit : Nat) :
    (∃ r, assemble p limit = .ok r) ↔
      p.size ≤ min limit maxSlots.toNat ∧ checkAll p.blocks.length p.blocks = .ok () := by
  simp only [assemble, List.size_toArray, length_offsets]
  by_cases h : p.size > min limit maxSlots.toNat
  · simp only [h, ↓reduceIte, Nat.not_le.mpr h, false_and, iff_false]
    rintro ⟨x, hx⟩; cases hx
  · simp only [h, ↓reduceIte, Nat.le_of_not_gt h, true_and]
    cases checkAll p.blocks.length p.blocks <;> simp [bind, Except.bind]
    exact ⟨_, rfl⟩

public theorem assemble_layout {p : Program} {limit : Nat} (ok : assemble p limit = .ok r) :
    Layout p r ∧ r.code.length ≤ limit := by
  simp only [assemble] at ok
  split at ok
  · cases ok
  rename_i small
  let d := (offsets 0 p.blocks).toArray
  change (checkAll d.size p.blocks >>= fun _ => .ok ⟨emitAll d 0 p.blocks, d⟩) = .ok r at ok
  cases hc : checkAll d.size p.blocks with
  | error e => rw [hc] at ok; cases ok
  | ok t =>
    rw [hc] at ok
    cases ok
    let r : Resident := ⟨emitAll d 0 p.blocks, d⟩
    have sz : r.code.length = p.size := length_all d p.blocks 0
    have cover : Span r 0 (emitAll d 0 p.blocks) := by intro j w hw; simpa [r] using hw
    have ins := installed_start p.blocks cover hc
    have main : Located r (p.main.start .ret) 0 := by
      cases ins with | cons entry _ => exact entry
    have hi : Installed r p.blocks r.directory.toList := by simpa [r, d] using ins
    change Layout p r ∧ r.code.length ≤ limit
    exact ⟨⟨sz, by omega, main, hi⟩, by omega⟩

public theorem located_lt {k : Cont} (l : Located r k i) : i < r.code.length := by
  cases l <;> exact (List.getElem?_eq_some_iff.mp (by assumption)).choose

private theorem installed_index {bs ds} (h : Installed r bs ds) (n : Nat) (hn : n < ds.length) :
    ∃ name b j, bs[n]? = some (name, b) ∧ ds[n]? = some (name, j) ∧ Located r (b.start .ret) j := by
  induction h generalizing n with
  | nil => simp at hn
  | cons hb _ ih =>
    cases n with
    | zero => exact ⟨_, _, _, rfl, rfl, hb⟩
    | succ n => exact ih n (by simpa using hn)

public theorem resolved {p : Program} (l : Layout p r) {n : Nat} (hn : n < r.directory.size) :
    ∃ name b, p.blocks[n]? = some (name, b) ∧ Located r (b.start .ret) (position r.directory n) := by
  obtain ⟨name, b, j, h, hj, hb⟩ := installed_index l.definitions n (by simpa using hn)
  rw [Array.getElem?_toList] at hj
  exact ⟨name, b, h, by simpa [position, hj] using hb⟩

private theorem installed_append {as bs ds es}
    (a : Installed r as ds) (b : Installed r bs es) : Installed r (as ++ bs) (ds ++ es) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

private theorem installed_reverse {bs ds} (h : Installed r bs ds) :
    Installed r bs.reverse ds.reverse := by
  induction h with
  | nil => exact .nil
  | cons hb _ ih => simp only [List.reverse_cons]; exact installed_append ih (.cons hb .nil)

open Silmaril.Calculi.Forth (lookup) in
private theorem installed_lookup {bs ds} (h : Installed r bs ds) (name : String) :
    (lookup name bs = none ∧ lookup name ds = none) ∨
    ∃ b j, lookup name bs = some b ∧ lookup name ds = some j ∧ Located r (b.start .ret) j := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons key b j bs ds hb _ ih =>
    by_cases he : name = key
    · exact .inr ⟨b, j, by simp [lookup, he], by simp [lookup, he], hb⟩
    · simpa [lookup, he] using ih

public theorem named {p : Program} (l : Layout p r) (name : String) :
    (p.body? name = none ∧ r.entry? name = none) ∨
    ∃ b j, p.body? name = some b ∧ r.entry? name = some (addr j) ∧ Located r (b.start .ret) j := by
  rcases installed_lookup (installed_reverse l.definitions) name.toLower with ⟨a, b⟩ | ⟨b, j, a, h, hj⟩
  · exact .inl ⟨a, by simp [Resident.entry?, b]⟩
  · exact .inr ⟨b, j, a, by simp [Resident.entry?, h], hj⟩

public theorem compile_layout {ws : Words.Table} {text : String} {limit : Nat}
    (ok : compile ws text limit = .ok r) :
    ∃ p, parse ws text = .ok p ∧ Layout p r ∧ r.code.length ≤ limit := by
  unfold compile at ok
  cases h : parse ws text with
  | error e => rw [h] at ok; cases ok
  | ok p => rw [h] at ok; exact ⟨p, rfl, assemble_layout ok⟩

public theorem fetch {k : Cont} (l : Located r k i) : Fetch r k.view i := by
  cases l with
  | ret h => exact .ret h
  | act h rest => exact .act h rest
  | call h valid rest => exact .call h valid rest
  | choose h y n => exact .choose h y n
  | join h dst => exact .jump h dst
  | back h s ok rest => exact .jump h (located_start _ s ok rest)
  | test h s ok rest next => exact .choose h next (located_start _ s ok rest)

public theorem addr_nat {p : Program} (l : Layout p r) {k : Cont}
    (h : Located r k i) : (addr i).toNat = i := by
  have := located_lt h
  have := l.fits
  change r.code.length ≤ 268435455 at this
  exact Nat.mod_eq_of_lt (by omega)

end Silmaril.Wasm.Execution.ForthEngine.Source.Proofs
