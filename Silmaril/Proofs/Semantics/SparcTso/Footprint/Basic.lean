module

public import Silmaril.Semantics.SparcTso.Footprint.Defs

/-!
# Proofs: buffered states and footprints of actions

Pointwise algebra of partial states, associativity and units of `◁`,
commutativity and associativity of `∥`, finiteness of every footprint, and the
characterisation of environment footprints `⟦L⟧*` behind Prop. 3.9.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Footprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso BState Footstep

universe v w

variable {Loc : Type v} {Val : Type w}

/-! ## Buffer entries -/

theorem rel_equivalence : Equivalence (BEntry.Rel (Val := Val)) where
  refl _ := ⟨rfl, Or.inl rfl⟩
  symm := by
    rintro ⟨v, n⟩ ⟨v', m⟩ ⟨h, h'⟩
    simp only at h h'
    subst h
    exact ⟨rfl, h'.imp Eq.symm id⟩
  trans := by
    rintro ⟨v, n⟩ ⟨v', m⟩ ⟨v'', k⟩ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    simp only at h₁ h₁' h₂ h₂'
    subst h₁ h₂
    refine ⟨rfl, ?_⟩
    rcases h₁' with rfl | h
    · exact h₂'
    · exact Or.inr h

theorem mk_eq_mk_iff (v v' : Val) (n m : ℕ) :
    BEntry.mk v n = BEntry.mk v' m ↔ BEntry.Rel (v, n) (v', m) := by
  cases n <;> cases m <;> simp [BEntry.mk, BEntry.Rel, and_comm]

theorem count_mk (v : Val) (n : ℕ) : (BEntry.mk v n).count = n := by
  cases n <;> rfl

theorem mk_surjective (v₀ : Val) (e : BEntry Val) : ∃ v n, BEntry.mk v n = e := by
  cases e with
  | zero => exact ⟨v₀, 0, rfl⟩
  | succ v n => exact ⟨v, n + 1, rfl⟩

/-! ## Pointwise algebra -/

/-- Pointwise consistency of two optional values. -/
def OC {α : Type w} (a b : Option α) : Prop := ∀ x y, a = some x → b = some y → x = y

theorem compat_iff {σ τ : BState Loc Val} : Compat σ τ ↔ ∀ l, OC (σ l) (τ l) := Iff.rfl

@[simp] theorem empty_apply (l : Locs Loc) : (empty : BState Loc Val) l = none := rfl

@[simp] theorem union_apply (σ τ : BState Loc Val) (l : Locs Loc) :
    union σ τ l = (σ l).or (τ l) := rfl

@[simp] theorem sdiff_apply (σ τ : BState Loc Val) (l : Locs Loc) :
    sdiff σ τ l = if (τ l).isSome then none else σ l := rfl

@[simp] theorem upd_apply (σ τ : BState Loc Val) (l : Locs Loc) :
    upd σ τ l = (τ l).or (σ l) := by
  simp only [upd, union_apply, sdiff_apply]
  cases τ l <;> cases σ l <;> rfl

theorem compat_symm {σ τ : BState Loc Val} (h : Compat σ τ) : Compat τ σ :=
  fun l a b ha hb => (h l b a hb ha).symm

theorem compat_empty_left (σ : BState Loc Val) : Compat empty σ := by
  intro l a b ha; simp at ha

theorem compat_empty_right (σ : BState Loc Val) : Compat σ empty := by
  intro l a b _ hb; simp at hb

theorem union_comm {σ τ : BState Loc Val} (h : Compat σ τ) : union σ τ = union τ σ := by
  funext l
  have := h l
  simp only [union_apply]
  cases hσ : σ l <;> cases hτ : τ l <;> simp_all

theorem union_assoc (σ₁ σ₂ σ₃ : BState Loc Val) :
    union (union σ₁ σ₂) σ₃ = union σ₁ (union σ₂ σ₃) := by
  funext l; simp only [union_apply]; cases σ₁ l <;> rfl

@[simp] theorem union_empty (σ : BState Loc Val) : union σ empty = σ := by
  funext l; simp only [union_apply, empty_apply]; cases σ l <;> rfl

@[simp] theorem empty_union (σ : BState Loc Val) : union empty σ = σ := rfl

@[simp] theorem sdiff_empty (σ : BState Loc Val) : sdiff σ empty = σ := rfl

@[simp] theorem empty_sdiff (σ : BState Loc Val) : sdiff empty σ = empty := by
  funext l; simp

@[simp] theorem upd_empty (σ : BState Loc Val) : upd σ empty = σ := by
  funext l; simp

@[simp] theorem empty_upd (σ : BState Loc Val) : upd empty σ = σ := by
  funext l; simp only [upd_apply, empty_apply]; cases σ l <;> rfl

/-- The union in `[σ|τ] = (σ \ dom τ) ∪ τ` is a union of consistent states. -/
theorem compat_sdiff_self (σ τ : BState Loc Val) : Compat (sdiff σ τ) τ := by
  intro l a b ha hb
  simp [hb] at ha

/-- Under the side condition of `◁`, the union `σ₁ ∪ (σ₂ \ dom τ₁)` is a union of
consistent states. -/
theorem compat_of_seqOk {s₁ s₂ : Footstep Loc Val} (h : SeqOk s₁ s₂) :
    Compat s₁.1 (sdiff s₂.1 s₁.2) := by
  intro l a b ha hb
  simp only [sdiff_apply] at hb
  cases ht : s₁.2 l with
  | some _ => simp [ht] at hb
  | none =>
    simp only [ht] at hb
    exact h l a b (by simp [ht, ha]) (by simpa using hb)

/-! ## Sequential composition `◁` -/

theorem oc_seq_assoc {α : Type w} (s₁ t₁ s₂ t₂ s₃ : Option α) :
    (OC (t₁.or s₁) s₂ ∧
        OC ((t₂.or t₁).or (s₁.or (if t₁.isSome then none else s₂))) s₃) ↔
      (OC (t₂.or s₂) s₃ ∧ OC (t₁.or s₁) (s₂.or (if t₂.isSome then none else s₃))) := by
  cases s₁ <;> cases t₁ <;> cases s₂ <;> cases t₂ <;> cases s₃ <;>
    simp [OC] <;> aesop

theorem seqOk_assoc (a b c : Footstep Loc Val) :
    (SeqOk a b ∧ SeqOk (a.seq b) c) ↔ (SeqOk b c ∧ SeqOk a (b.seq c)) := by
  simp only [SeqOk, compat_iff, ← forall_and]
  refine forall_congr' fun l => ?_
  simpa [Footstep.seq] using oc_seq_assoc (a.1 l) (a.2 l) (b.1 l) (b.2 l) (c.1 l)

theorem seq_assoc (a b c : Footstep Loc Val) : (a.seq b).seq c = a.seq (b.seq c) := by
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;>
    simp only [Footstep.seq, union_apply, sdiff_apply, upd_apply] <;>
    cases a.1 l <;> cases a.2 l <;> cases b.1 l <;> cases b.2 l <;> cases c.1 l <;>
    cases c.2 l <;> rfl

theorem seq_unit_left (s : Footstep Loc Val) : Footstep.seq (empty, empty) s = s := by
  simp [Footstep.seq]

theorem seq_unit_right (s : Footstep Loc Val) : s.seq (empty, empty) = s := by
  simp [Footstep.seq]

theorem seqFp_assoc (A B C : Set (Footstep Loc Val)) :
    seqFp (seqFp A B) C = seqFp A (seqFp B C) := by
  ext s
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, c, hc, habc, rfl⟩
    have h := (seqOk_assoc a b c).1 ⟨hab, habc⟩
    exact ⟨a, ha, b.seq c, ⟨b, hb, c, hc, h.1, rfl⟩, h.2, (seq_assoc a b c)⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, hbc, rfl⟩, habc, rfl⟩
    have h := (seqOk_assoc a b c).2 ⟨hbc, habc⟩
    exact ⟨a.seq b, ⟨a, ha, b, hb, h.1, rfl⟩, c, hc, h.2, (seq_assoc a b c).symm⟩

theorem unitFp_seqFp (S : Set (Footstep Loc Val)) : seqFp unitFp S = S := by
  ext s
  constructor
  · rintro ⟨_, rfl, s', hs', -, rfl⟩
    rwa [seq_unit_left]
  · intro hs
    refine ⟨_, rfl, s, hs, ?_, (seq_unit_left s).symm⟩
    simpa [SeqOk] using compat_empty_left s.1

theorem seqFp_unitFp (S : Set (Footstep Loc Val)) : seqFp S unitFp = S := by
  ext s
  constructor
  · rintro ⟨s', hs', _, rfl, -, rfl⟩
    rwa [seq_unit_right]
  · intro hs
    exact ⟨s, hs, _, rfl, compat_empty_right _, (seq_unit_right s).symm⟩

theorem seqFp_mono {A A' B B' : Set (Footstep Loc Val)} (hA : A ⊆ A') (hB : B ⊆ B') :
    seqFp A B ⊆ seqFp A' B' := by
  rintro _ ⟨a, ha, b, hb, h, rfl⟩
  exact ⟨a, hA ha, b, hB hb, h, rfl⟩

theorem envFp_append [DecidableEq Loc] (L₁ L₂ : List (Loc × Val)) :
    envFp (L₁ ++ L₂) = seqFp (envFp L₁) (envFp L₂) := by
  induction L₁ with
  | nil => exact (unitFp_seqFp _).symm
  | cons p L ih =>
    obtain ⟨x, v⟩ := p
    simp only [List.cons_append, envFp, ih, seqFp_assoc]

/-! ## Parallel composition `∥` (Prop. 3.8) -/

theorem zeta_union {σ τ : BState Loc Val} (hσ : Zeta σ) (hτ : Zeta τ) :
    Zeta (union σ τ) := by
  intro x e h
  simp only [union_apply] at h
  cases hs : σ (.buf x) with
  | some a =>
    rw [hs] at h
    cases h
    exact hσ x _ hs
  | none => rw [hs] at h; exact hτ x e (by simpa using h)

theorem compat_union_left {σ₁ σ₂ τ : BState Loc Val} (h₁₂ : Compat σ₁ σ₂) :
    Compat (union σ₁ σ₂) τ ↔ Compat σ₁ τ ∧ Compat σ₂ τ := by
  constructor
  · intro h
    refine ⟨fun l a b ha hb => h l a b (by simp [ha]) hb, fun l a b ha hb => ?_⟩
    cases h₁ : σ₁ l with
    | none => exact h l a b (by simp [h₁, ha]) hb
    | some c =>
      have := h₁₂ l c a h₁ ha
      subst this
      exact h l c b (by simp [h₁]) hb
  · rintro ⟨h₁, h₂⟩ l a b ha hb
    simp only [union_apply] at ha
    cases h : σ₁ l with
    | some c => rw [h] at ha; exact h₁ l a b (by simpa using h ▸ ha) hb
    | none => rw [h] at ha; exact h₂ l a b (by simpa using ha) hb

theorem compat_union_right {σ τ₁ τ₂ : BState Loc Val} (h₁₂ : Compat τ₁ τ₂) :
    Compat σ (union τ₁ τ₂) ↔ Compat σ τ₁ ∧ Compat σ τ₂ := by
  constructor
  · intro h
    have := (compat_union_left h₁₂).1 (compat_symm h)
    exact ⟨compat_symm this.1, compat_symm this.2⟩
  · rintro ⟨h₁, h₂⟩
    exact compat_symm ((compat_union_left h₁₂).2 ⟨compat_symm h₁, compat_symm h₂⟩)

theorem parFp_comm (A B : Set (Footstep Loc Val)) : parFp A B = parFp B A := by
  ext s
  constructor <;>
  · rintro ⟨a, ha, b, hb, za₁, za₂, zb₁, zb₂, c₁, c₂, rfl⟩
    exact ⟨b, hb, a, ha, zb₁, zb₂, za₁, za₂, compat_symm c₁, compat_symm c₂,
      by rw [union_comm c₁, union_comm c₂]⟩

theorem parFp_assoc (A B C : Set (Footstep Loc Val)) :
    parFp (parFp A B) C = parFp A (parFp B C) := by
  ext s
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, za₁, za₂, zb₁, zb₂, cab₁, cab₂, rfl⟩, c, hc, -, -, zc₁, zc₂,
      cabc₁, cabc₂, rfl⟩
    obtain ⟨cac₁, cbc₁⟩ := (compat_union_left cab₁).1 cabc₁
    obtain ⟨cac₂, cbc₂⟩ := (compat_union_left cab₂).1 cabc₂
    refine ⟨a, ha, (union b.1 c.1, union b.2 c.2), ⟨b, hb, c, hc, zb₁, zb₂, zc₁, zc₂, cbc₁,
      cbc₂, rfl⟩, za₁, za₂, zeta_union zb₁ zc₁, zeta_union zb₂ zc₂,
      (compat_union_right cbc₁).2 ⟨cab₁, cac₁⟩, (compat_union_right cbc₂).2 ⟨cab₂, cac₂⟩, ?_⟩
    simp only [union_assoc]
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, zb₁, zb₂, zc₁, zc₂, cbc₁, cbc₂, rfl⟩, za₁, za₂, -, -,
      cabc₁, cabc₂, rfl⟩
    obtain ⟨cab₁, cac₁⟩ := (compat_union_right cbc₁).1 cabc₁
    obtain ⟨cab₂, cac₂⟩ := (compat_union_right cbc₂).1 cabc₂
    refine ⟨(union a.1 b.1, union a.2 b.2), ⟨a, ha, b, hb, za₁, za₂, zb₁, zb₂, cab₁, cab₂, rfl⟩,
      c, hc, zeta_union za₁ zb₁, zeta_union za₂ zb₂, zc₁, zc₂,
      (compat_union_left cab₁).2 ⟨cac₁, cbc₁⟩, (compat_union_left cab₂).2 ⟨cac₂, cbc₂⟩, ?_⟩
    simp only [union_assoc]

/-! ## Finiteness: footprints lie in `Σ × Σ` -/

theorem dom_union_subset (σ τ : BState Loc Val) : (union σ τ).dom ⊆ σ.dom ∪ τ.dom := by
  intro l hl
  simp only [dom, Set.mem_ofPred_eq, union_apply, Set.mem_union] at hl ⊢
  cases h : σ l <;> simp_all

theorem finite_empty : (empty : BState Loc Val).Finite := by
  simp [BState.Finite, dom]

theorem finite_union {σ τ : BState Loc Val} (hσ : σ.Finite) (hτ : τ.Finite) :
    (union σ τ).Finite :=
  (hσ.union hτ).subset (dom_union_subset σ τ)

theorem finite_sdiff {σ : BState Loc Val} (τ : BState Loc Val) (hσ : σ.Finite) :
    (sdiff σ τ).Finite := by
  refine hσ.subset fun l hl => ?_
  simp only [dom, Set.mem_ofPred_eq, sdiff_apply] at hl ⊢
  split at hl <;> simp_all

theorem finite_upd {σ τ : BState Loc Val} (hσ : σ.Finite) (hτ : τ.Finite) :
    (upd σ τ).Finite :=
  finite_union (finite_sdiff τ hσ) hτ

theorem finite_gl [DecidableEq Loc] (x : Loc) (v : Val) : (gl x v).Finite := by
  refine (Set.finite_singleton (Locs.glob x)).subset fun l hl => ?_
  cases l with
  | glob y => by_cases h : y = x <;> simp_all [dom, gl]
  | buf y => simp [dom, gl] at hl

theorem finite_bf [DecidableEq Loc] (x : Loc) (e : BEntry Val) : (bf x e).Finite := by
  refine (Set.finite_singleton (Locs.buf x)).subset fun l hl => ?_
  cases l with
  | glob y => simp [dom, bf] at hl
  | buf y => by_cases h : y = x <;> simp_all [dom, bf]

theorem finiteFp_unitFp : FiniteFp (unitFp : Set (Footstep Loc Val)) := by
  rintro _ rfl; exact ⟨finite_empty, finite_empty⟩

theorem finiteFp_seqFp {A B : Set (Footstep Loc Val)} (hA : FiniteFp A) (hB : FiniteFp B) :
    FiniteFp (seqFp A B) := by
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  exact ⟨finite_union (hA a ha).1 (finite_sdiff _ (hB b hb).1),
    finite_upd (hA a ha).2 (hB b hb).2⟩

theorem finiteFp_parFp {A B : Set (Footstep Loc Val)} (hA : FiniteFp A) (hB : FiniteFp B) :
    FiniteFp (parFp A B) := by
  rintro _ ⟨a, ha, b, hb, -, -, -, -, -, -, rfl⟩
  exact ⟨finite_union (hA a ha).1 (hB b hb).1, finite_union (hA a ha).2 (hB b hb).2⟩

theorem finiteFp_footprint [DecidableEq Loc] (a : Act Loc Val) : FiniteFp a.footprint := by
  cases a with
  | read x v =>
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact ⟨finite_union (finite_gl _ _) (finite_bf _ _), finite_empty⟩
    · exact ⟨finite_bf _ _, finite_empty⟩
  | bufWrite x v =>
    rintro _ ⟨v', n, rfl⟩
    exact ⟨finite_bf _ _, finite_bf _ _⟩
  | write x v =>
    rintro _ ⟨v', v'', n, rfl⟩
    exact ⟨finite_union (finite_gl _ _) (finite_bf _ _),
      finite_union (finite_gl _ _) (finite_bf _ _)⟩
  | skip => exact finiteFp_unitFp

theorem finiteFp_envFp [DecidableEq Loc] (L : List (Loc × Val)) : FiniteFp (envFp L) := by
  induction L with
  | nil => exact finiteFp_unitFp
  | cons p L ih =>
    obtain ⟨x, v⟩ := p
    refine finiteFp_seqFp ?_ ih
    rintro _ ⟨v', rfl⟩
    exact ⟨finite_gl _ _, finite_gl _ _⟩

end Silmaril.Proofs.Semantics.SparcTso.Footprint
