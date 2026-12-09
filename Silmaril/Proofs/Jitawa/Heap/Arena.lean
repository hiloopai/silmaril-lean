module

public import Silmaril.Jitawa.Heap.Defs

/-!
# Proofs: dense syntax arenas

Proofs for the arena part of `Silmaril.Jitawa.Heap.Thms`: decoding, injectivity on canonical
arenas, and hash-consing interning. Nothing imports this module except the `Heap` proof modules
and that header.
-/

public section

namespace Silmaril.Proofs.Jitawa.Heap

open Silmaril.Jitawa.Heap

variable {D : Type}

theorem zero_one_bijection :
    (∀ i, ofOneBased (toOneBased i) = some i) ∧
      (∀ j i, ofOneBased j = some i → toOneBased i = j) ∧ ofOneBased 0 = none := by
  refine ⟨fun _ => rfl, ?_, rfl⟩
  intro j i h
  cases j with
  | zero => cases h
  | succ j => cases h; rfl

/-! ## Lists -/

theorem getElem?_of_prefix {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : Nat} {x : α}
    (hi : l₁[i]? = some x) : l₂[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.getElem?_append_left hlt, hi]

theorem lt_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    i < l.length := (List.getElem?_eq_some_iff.mp h).1

theorem idx_eq_of_nodup {α : Type} {l : List α} (hl : l.Nodup) {i j : Nat} {x : α}
    (hi : l[i]? = some x) (hj : l[j]? = some x) : i = j :=
  (List.Nodup.getElem?_inj (lt_of_getElem? hi) hl).mp (hi.trans hj.symm)

theorem internIdx_get {α : Type} [DecidableEq α] (l : List α) (x : α) :
    (internIdx l x).1[(internIdx l x).2]? = some x := by
  unfold internIdx
  split
  · rename_i hx
    have hlt := List.idxOf_lt_length_of_mem hx
    rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  · exact List.getElem?_concat_length

theorem internIdx_prefix {α : Type} [DecidableEq α] (l : List α) (x : α) :
    l <+: (internIdx l x).1 := by
  unfold internIdx
  split
  · exact List.prefix_refl l
  · exact List.prefix_append l [x]

theorem internIdx_nodup {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) (x : α) :
    (internIdx l x).1.Nodup := by
  unfold internIdx
  split
  · exact hl
  · rename_i hx
    refine List.nodup_append.mpr ⟨hl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb; subst hab; exact hx ha

/-- The new entry, if any, is `x` at index `l.length`. -/
theorem internIdx_getElem? {α : Type} [DecidableEq α] (l : List α) (x : α) {i : Nat} {y : α}
    (h : (internIdx l x).1[i]? = some y) : l[i]? = some y ∨ (i = l.length ∧ y = x) := by
  unfold internIdx at h
  split at h
  · exact .inl h
  · rcases Nat.lt_or_ge i l.length with hi | hi
    · rw [List.getElem?_append_left hi] at h; exact .inl h
    · rw [List.getElem?_append_right hi] at h
      have hlt := lt_of_getElem? h
      simp only [List.length_singleton] at hlt
      have : i = l.length := by omega
      subst this
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      exact .inr ⟨rfl, h.symm⟩

/-! ## Decoding -/

/-- What node `i` must hold for `decodeWith res a i` to return `e`. -/
@[expose] def DecodesTo (res : D → Option (SExp D)) (a : DenseArena D) (i : NodeId) (e : SExp D) :
    SyntaxNode → Prop
  | .nil => e = .nil
  | .sym k => ∃ s, a.syms[k]? = some s ∧ e = .sym s
  | .int k => ∃ n, a.ints[k]? = some n ∧ e = .int n
  | .str k => ∃ s, a.strs[k]? = some s ∧ e = .str s
  | .cons x y => x < i ∧ y < i ∧ ∃ ex ey, a.decodeWith res x = some ex ∧
      a.decodeWith res y = some ey ∧ e = .cons ex ey
  | .importRef k => ∃ d, a.imports[k]? = some d ∧ res d = some e

theorem decodeWith_eq_some {res : D → Option (SExp D)} {a : DenseArena D} {i : NodeId}
    {e : SExp D} (h : a.decodeWith res i = some e) :
    ∃ n, a.nodes[i]? = some n ∧ DecodesTo res a i e n := by
  rw [DenseArena.decodeWith] at h
  cases hn : a.nodes[i]? with
  | none => simp [hn] at h
  | some n =>
    refine ⟨n, rfl, ?_⟩
    rw [hn] at h
    cases n with
    | cons x y =>
      simp only [DecodesTo]
      simp only at h
      split at h
      · rename_i hxy
        refine ⟨hxy.1, hxy.2, ?_⟩
        split at h
        · cases h; exact ⟨_, _, by assumption, by assumption, rfl⟩
        · cases h
      · cases h
    | _ =>
      simp only [DecodesTo]
      simp at h
      first
        | exact h.symm
        | exact Option.bind_eq_some_iff.mp h
        | (obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, rfl⟩)

theorem decodeWith_cons_eq {res : D → Option (SExp D)} {a : DenseArena D} {i x y : NodeId}
    (h : a.nodes[i]? = some (.cons x y)) (hx : x < i) (hy : y < i) :
    a.decodeWith res i =
      (a.decodeWith res x).bind fun ex => (a.decodeWith res y).map (SExp.cons ex) := by
  rw [DenseArena.decodeWith, h]
  simp only [hx, hy, and_self, dite_true]
  cases a.decodeWith res x <;> cases a.decodeWith res y <;> rfl

/-- `DecodesTo` is also sufficient. -/
theorem decodeWith_of_decodesTo {res : D → Option (SExp D)} {a : DenseArena D} {i : NodeId}
    {e : SExp D} {n : SyntaxNode} (hn : a.nodes[i]? = some n) (h : DecodesTo res a i e n) :
    a.decodeWith res i = some e := by
  cases n with
  | cons x y =>
    obtain ⟨hx, hy, ex, ey, hex, hey, rfl⟩ := h
    rw [decodeWith_cons_eq hn hx hy, hex, hey]; rfl
  | nil => rw [DenseArena.decodeWith, hn]; exact congrArg some h.symm
  | sym k => obtain ⟨s, hs, rfl⟩ := h; rw [DenseArena.decodeWith, hn]; simp [hs]
  | int k => obtain ⟨s, hs, rfl⟩ := h; rw [DenseArena.decodeWith, hn]; simp [hs]
  | str k => obtain ⟨s, hs, rfl⟩ := h; rw [DenseArena.decodeWith, hn]; simp [hs]
  | importRef k =>
    obtain ⟨d, hd, he⟩ := h; rw [DenseArena.decodeWith, hn]; simp [hd, he]

theorem decode_total_of_wf {a : DenseArena D} (ha : a.WellFormed) {i : NodeId}
    (hi : i < a.nodes.length) : ∃ e, a.decode i = some e := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hn : a.nodes[i]? = some a.nodes[i] := List.getElem?_eq_getElem hi
    have hok := ha i _ hn
    unfold DenseArena.decode
    generalize a.nodes[i] = n at hn hok
    cases n with
    | nil => exact ⟨_, decodeWith_of_decodesTo hn rfl⟩
    | sym k =>
      exact ⟨_, decodeWith_of_decodesTo hn ⟨_, List.getElem?_eq_getElem hok, rfl⟩⟩
    | int k =>
      exact ⟨_, decodeWith_of_decodesTo hn ⟨_, List.getElem?_eq_getElem hok, rfl⟩⟩
    | str k =>
      exact ⟨_, decodeWith_of_decodesTo hn ⟨_, List.getElem?_eq_getElem hok, rfl⟩⟩
    | importRef k =>
      exact ⟨_, decodeWith_of_decodesTo hn ⟨_, List.getElem?_eq_getElem hok, rfl⟩⟩
    | cons x y =>
      obtain ⟨hx, hy⟩ := hok
      obtain ⟨ex, hex⟩ := ih x hx (Nat.lt_trans hx hi)
      obtain ⟨ey, hey⟩ := ih y hy (Nat.lt_trans hy hi)
      exact ⟨_, decodeWith_of_decodesTo hn ⟨hx, hy, ex, ey, hex, hey, rfl⟩⟩

theorem decode_injective_of_canonical {a : DenseArena D} (ha : a.Canonical) {e : SExp D} :
    ∀ {i j : NodeId}, a.decode i = some e → a.decode j = some e → i = j := by
  obtain ⟨hn, hs, hi, hst, him⟩ := ha
  induction e with
  | nil =>
    intro i j h₁ h₂
    obtain ⟨n₁, h₁n, h₁d⟩ := decodeWith_eq_some h₁
    obtain ⟨n₂, h₂n, h₂d⟩ := decodeWith_eq_some h₂
    cases n₁ <;> simp [DecodesTo] at h₁d <;> cases n₂ <;> simp [DecodesTo] at h₂d
    exact idx_eq_of_nodup hn h₁n h₂n
  | sym s =>
    intro i j h₁ h₂
    obtain ⟨n₁, h₁n, h₁d⟩ := decodeWith_eq_some h₁
    obtain ⟨n₂, h₂n, h₂d⟩ := decodeWith_eq_some h₂
    cases n₁ <;> simp [DecodesTo] at h₁d <;> cases n₂ <;> simp [DecodesTo] at h₂d
    rename_i k₁ k₂
    obtain rfl := idx_eq_of_nodup hs h₁d h₂d
    exact idx_eq_of_nodup hn h₁n h₂n
  | int z =>
    intro i j h₁ h₂
    obtain ⟨n₁, h₁n, h₁d⟩ := decodeWith_eq_some h₁
    obtain ⟨n₂, h₂n, h₂d⟩ := decodeWith_eq_some h₂
    cases n₁ <;> simp [DecodesTo] at h₁d <;> cases n₂ <;> simp [DecodesTo] at h₂d
    rename_i k₁ k₂
    obtain rfl := idx_eq_of_nodup hi h₁d h₂d
    exact idx_eq_of_nodup hn h₁n h₂n
  | str s =>
    intro i j h₁ h₂
    obtain ⟨n₁, h₁n, h₁d⟩ := decodeWith_eq_some h₁
    obtain ⟨n₂, h₂n, h₂d⟩ := decodeWith_eq_some h₂
    cases n₁ <;> simp [DecodesTo] at h₁d <;> cases n₂ <;> simp [DecodesTo] at h₂d
    rename_i k₁ k₂
    obtain rfl := idx_eq_of_nodup hst h₁d h₂d
    exact idx_eq_of_nodup hn h₁n h₂n
  | ref d =>
    intro i j h₁ h₂
    obtain ⟨n₁, h₁n, h₁d⟩ := decodeWith_eq_some h₁
    obtain ⟨n₂, h₂n, h₂d⟩ := decodeWith_eq_some h₂
    cases n₁ <;> simp [DecodesTo] at h₁d <;> cases n₂ <;> simp [DecodesTo] at h₂d
    rename_i k₁ k₂
    obtain rfl := idx_eq_of_nodup him h₁d h₂d
    exact idx_eq_of_nodup hn h₁n h₂n
  | cons x y ihx ihy =>
    intro i j h₁ h₂
    obtain ⟨n₁, h₁n, h₁d⟩ := decodeWith_eq_some h₁
    obtain ⟨n₂, h₂n, h₂d⟩ := decodeWith_eq_some h₂
    cases n₁ <;> simp [DecodesTo] at h₁d <;> cases n₂ <;> simp [DecodesTo] at h₂d
    obtain ⟨-, -, hx₁, hy₁⟩ := h₁d
    obtain ⟨-, -, hx₂, hy₂⟩ := h₂d
    obtain rfl := ihx hx₁ hx₂
    obtain rfl := ihy hy₁ hy₂
    exact idx_eq_of_nodup hn h₁n h₂n

/-! ## Extension -/

theorem extends_refl (a : DenseArena D) : a.Extends a :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _⟩

theorem extends_trans {a b c : DenseArena D} (h₁ : a.Extends b) (h₂ : b.Extends c) :
    a.Extends c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.1.trans h₂.2.2.2.1,
    h₁.2.2.2.2.trans h₂.2.2.2.2⟩

theorem decodeWith_of_extends {res : D → Option (SExp D)} {a b : DenseArena D}
    (hab : a.Extends b) {i : NodeId} {e : SExp D} (h : a.decodeWith res i = some e) :
    b.decodeWith res i = some e := by
  induction i using Nat.strongRecOn generalizing e with
  | ind i ih =>
    obtain ⟨n, hn, hd⟩ := decodeWith_eq_some h
    refine decodeWith_of_decodesTo (getElem?_of_prefix hab.1 hn) ?_
    cases n with
    | nil => exact hd
    | sym k => obtain ⟨s, hs, rfl⟩ := hd; exact ⟨s, getElem?_of_prefix hab.2.1 hs, rfl⟩
    | int k => obtain ⟨s, hs, rfl⟩ := hd; exact ⟨s, getElem?_of_prefix hab.2.2.1 hs, rfl⟩
    | str k => obtain ⟨s, hs, rfl⟩ := hd; exact ⟨s, getElem?_of_prefix hab.2.2.2.1 hs, rfl⟩
    | importRef k =>
      obtain ⟨d, hd, he⟩ := hd; exact ⟨d, getElem?_of_prefix hab.2.2.2.2 hd, he⟩
    | cons x y =>
      obtain ⟨hx, hy, ex, ey, hex, hey, rfl⟩ := hd
      exact ⟨hx, hy, ex, ey, ih x hx hex, ih y hy hey, rfl⟩

/-! ## Interning -/

section Intern

theorem internNode_get (a : DenseArena D) (n : SyntaxNode) :
    (a.internNode n).1.nodes[(a.internNode n).2]? = some n := internIdx_get a.nodes n

theorem internNode_extends (a : DenseArena D) (n : SyntaxNode) : a.Extends (a.internNode n).1 :=
  ⟨internIdx_prefix a.nodes n, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _⟩

theorem nodeOk_mono {a b : DenseArena D} (hs : a.syms.length ≤ b.syms.length)
    (hi : a.ints.length ≤ b.ints.length) (hst : a.strs.length ≤ b.strs.length)
    (him : a.imports.length ≤ b.imports.length) {i : NodeId} {n : SyntaxNode}
    (h : a.NodeOk i n) : b.NodeOk i n := by
  cases n <;> simp only [DenseArena.NodeOk] at h ⊢ <;> first | exact h | omega

theorem wf_of_tables {a b : DenseArena D} (ha : a.WellFormed) (hn : b.nodes = a.nodes)
    (hs : a.syms.length ≤ b.syms.length) (hi : a.ints.length ≤ b.ints.length)
    (hst : a.strs.length ≤ b.strs.length) (him : a.imports.length ≤ b.imports.length) :
    b.WellFormed := by
  intro i n h
  rw [hn] at h
  exact nodeOk_mono hs hi hst him (ha i n h)

theorem internNode_wf {a : DenseArena D} (ha : a.WellFormed) {n : SyntaxNode}
    (hn : a.NodeOk a.nodes.length n) : (a.internNode n).1.WellFormed := by
  intro i m h
  rcases internIdx_getElem? a.nodes n h with h' | ⟨rfl, rfl⟩
  · exact ha i m h'
  · exact hn

theorem internNode_canonical {a : DenseArena D} (ha : a.Canonical) (n : SyntaxNode) :
    (a.internNode n).1.Canonical :=
  ⟨internIdx_nodup ha.1 n, ha.2⟩

variable [DecidableEq D]

/-- Everything `intern` establishes, by induction on the expression. -/
theorem intern_spec (e : SExp D) : ∀ a : DenseArena D,
    a.Extends (a.intern e).1 ∧
      (∃ n, (a.intern e).1.nodes[(a.intern e).2]? = some n) ∧
      (a.Canonical → (a.intern e).1.Canonical) ∧
      (a.WellFormed → (a.intern e).1.WellFormed ∧ (a.intern e).1.decode (a.intern e).2 = some e) := by
  induction e with
  | nil =>
    intro a
    refine ⟨internNode_extends a _, ⟨_, internNode_get a _⟩, fun h => internNode_canonical h _,
      fun ha => ⟨internNode_wf ha trivial, ?_⟩⟩
    exact decodeWith_of_decodesTo (internNode_get a _) rfl
  | sym s =>
    intro a
    have hp := internIdx_prefix a.syms s
    have hg := internIdx_get a.syms s
    have hx : a.Extends { a with syms := (internIdx a.syms s).1 } :=
      ⟨List.prefix_refl _, hp, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
    have hc : a.Canonical → ({ a with syms := (internIdx a.syms s).1 } : DenseArena D).Canonical :=
      fun h => ⟨h.1, internIdx_nodup h.2.1 s, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    have hw : a.WellFormed → ({ a with syms := (internIdx a.syms s).1 } : DenseArena D).WellFormed :=
      fun ha => wf_of_tables ha rfl hp.length_le (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    simp only [DenseArena.intern]
    exact ⟨extends_trans hx (internNode_extends _ _), ⟨_, internNode_get _ _⟩,
      fun h => internNode_canonical (hc h) _,
      fun ha => ⟨internNode_wf (hw ha) (lt_of_getElem? hg),
        decodeWith_of_decodesTo (internNode_get _ _) ⟨s, hg, rfl⟩⟩⟩
  | int z =>
    intro a
    have hp := internIdx_prefix a.ints z
    have hg := internIdx_get a.ints z
    have hx : a.Extends { a with ints := (internIdx a.ints z).1 } :=
      ⟨List.prefix_refl _, List.prefix_refl _, hp, List.prefix_refl _, List.prefix_refl _⟩
    have hc : a.Canonical → ({ a with ints := (internIdx a.ints z).1 } : DenseArena D).Canonical :=
      fun h => ⟨h.1, h.2.1, internIdx_nodup h.2.2.1 z, h.2.2.2.1, h.2.2.2.2⟩
    have hw : a.WellFormed → ({ a with ints := (internIdx a.ints z).1 } : DenseArena D).WellFormed :=
      fun ha => wf_of_tables ha rfl (Nat.le_refl _) hp.length_le (Nat.le_refl _) (Nat.le_refl _)
    simp only [DenseArena.intern]
    exact ⟨extends_trans hx (internNode_extends _ _), ⟨_, internNode_get _ _⟩,
      fun h => internNode_canonical (hc h) _,
      fun ha => ⟨internNode_wf (hw ha) (lt_of_getElem? hg),
        decodeWith_of_decodesTo (internNode_get _ _) ⟨z, hg, rfl⟩⟩⟩
  | str s =>
    intro a
    have hp := internIdx_prefix a.strs s
    have hg := internIdx_get a.strs s
    have hx : a.Extends { a with strs := (internIdx a.strs s).1 } :=
      ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, hp, List.prefix_refl _⟩
    have hc : a.Canonical → ({ a with strs := (internIdx a.strs s).1 } : DenseArena D).Canonical :=
      fun h => ⟨h.1, h.2.1, h.2.2.1, internIdx_nodup h.2.2.2.1 s, h.2.2.2.2⟩
    have hw : a.WellFormed → ({ a with strs := (internIdx a.strs s).1 } : DenseArena D).WellFormed :=
      fun ha => wf_of_tables ha rfl (Nat.le_refl _) (Nat.le_refl _) hp.length_le (Nat.le_refl _)
    simp only [DenseArena.intern]
    exact ⟨extends_trans hx (internNode_extends _ _), ⟨_, internNode_get _ _⟩,
      fun h => internNode_canonical (hc h) _,
      fun ha => ⟨internNode_wf (hw ha) (lt_of_getElem? hg),
        decodeWith_of_decodesTo (internNode_get _ _) ⟨s, hg, rfl⟩⟩⟩
  | ref d =>
    intro a
    have hp := internIdx_prefix a.imports d
    have hg := internIdx_get a.imports d
    have hx : a.Extends { a with imports := (internIdx a.imports d).1 } :=
      ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, hp⟩
    have hc : a.Canonical → ({ a with imports := (internIdx a.imports d).1 } : DenseArena D).Canonical :=
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, internIdx_nodup h.2.2.2.2 d⟩
    have hw : a.WellFormed → ({ a with imports := (internIdx a.imports d).1 } : DenseArena D).WellFormed :=
      fun ha => wf_of_tables ha rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hp.length_le
    simp only [DenseArena.intern]
    exact ⟨extends_trans hx (internNode_extends _ _), ⟨_, internNode_get _ _⟩,
      fun h => internNode_canonical (hc h) _,
      fun ha => ⟨internNode_wf (hw ha) (lt_of_getElem? hg),
        decodeWith_of_decodesTo (internNode_get _ _) ⟨d, hg, rfl⟩⟩⟩
  | cons x y ihx ihy =>
    intro a
    obtain ⟨hex, ⟨nx, hgx⟩, hcx, hwx⟩ := ihx a
    obtain ⟨hey, ⟨ny, hgy⟩, hcy, hwy⟩ := ihy (a.intern x).1
    have hext := internNode_extends ((a.intern x).1.intern y).1
      (.cons (a.intern x).2 ((a.intern x).1.intern y).2)
    simp only [DenseArena.intern]
    refine ⟨extends_trans hex (extends_trans hey hext), ⟨_, internNode_get _ _⟩,
      fun h => internNode_canonical (hcy (hcx h)) _, fun ha => ?_⟩
    obtain ⟨hwx', hdx⟩ := hwx ha
    obtain ⟨hwy', hdy⟩ := hwy hwx'
    have hok : ((a.intern x).1.intern y).1.NodeOk ((a.intern x).1.intern y).1.nodes.length
        (.cons (a.intern x).2 ((a.intern x).1.intern y).2) :=
      ⟨Nat.lt_of_lt_of_le (lt_of_getElem? hgx) hey.1.length_le, lt_of_getElem? hgy⟩
    have hwf := internNode_wf hwy' hok
    refine ⟨hwf, ?_⟩
    have hget := internNode_get ((a.intern x).1.intern y).1
      (.cons (a.intern x).2 ((a.intern x).1.intern y).2)
    obtain ⟨hlx, hly⟩ := hwf _ _ hget
    exact decodeWith_of_decodesTo hget ⟨hlx, hly, x, y,
      decodeWith_of_extends (extends_trans hey hext) hdx, decodeWith_of_extends hext hdy, rfl⟩

theorem intern_preserves_wf {a : DenseArena D} (ha : a.WellFormed) (e : SExp D) :
    (a.intern e).1.WellFormed := ((intern_spec e a).2.2.2 ha).1

theorem intern_preserves_canonical {a : DenseArena D} (ha : a.Canonical) (e : SExp D) :
    (a.intern e).1.Canonical := (intern_spec e a).2.2.1 ha

theorem intern_preserves_existing (a : DenseArena D) (e : SExp D) :
    a.Extends (a.intern e).1 ∧
      (∀ i x, a.decode i = some x → (a.intern e).1.decode i = some x) :=
  ⟨(intern_spec e a).1, fun _ _ h => decodeWith_of_extends (intern_spec e a).1 h⟩

theorem intern_sound {a : DenseArena D} (ha : a.WellFormed) (e : SExp D) :
    (a.intern e).2 < (a.intern e).1.nodes.length ∧ (a.intern e).1.decode (a.intern e).2 = some e :=
  ⟨let ⟨_, h⟩ := (intern_spec e a).2.1; lt_of_getElem? h, ((intern_spec e a).2.2.2 ha).2⟩

end Intern

end Silmaril.Proofs.Jitawa.Heap
