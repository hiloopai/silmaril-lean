module

public import Silmaril.Semantics.SparcTso.Soundness.Defs
public import Silmaril.Semantics.SparcTso.Axioms.Defs

/-!
# The candidate order of Theorem 4.4: order axioms

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1. Positions in environments, the
representatives `Balancing.rep`, and axioms O, L, S, F and J for
`Balancing.candOrder` over any injective rank that is strictly monotone for `<_P`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe u v w

variable {Loc : Type v} {Val : Type w}

/-! ## Positions -/

section Pos

variable {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (h : Gamma P Λ)

theorem pos_spec (e : P.E) :
    ∃ hi : h.pos e < Λ.length, Λ.get ⟨h.pos e, hi⟩ = .inl e :=
  ⟨(h.1 e).exists.choose.isLt, (h.1 e).exists.choose_spec⟩

theorem pos_lt_length (e : P.E) : h.pos e < Λ.length := (pos_spec h e).1

theorem get_pos (e : P.E) : Λ.get ⟨h.pos e, pos_lt_length h e⟩ = .inl e := (pos_spec h e).2

theorem pos_eq_of_get {i : Fin Λ.length} {e : P.E} (hi : Λ.get i = .inl e) : h.pos e = i.val := by
  obtain ⟨_, _, hu⟩ := h.1 e
  have h₁ := hu i hi
  have h₂ := hu _ (get_pos h e)
  exact (congrArg Fin.val (h₂.trans h₁.symm))

theorem pos_injective : Function.Injective h.pos := by
  intro a b hab
  have ha := get_pos h a
  have hb := get_pos h b
  have : (⟨h.pos a, pos_lt_length h a⟩ : Fin Λ.length) = ⟨h.pos b, pos_lt_length h b⟩ :=
    Fin.ext hab
  rw [this, hb] at ha
  exact (Sum.inl.inj ha).symm

theorem pos_lt_of_lt {a b : P.E} (hab : P.lt a b) : h.pos a < h.pos b :=
  h.2 ⟨_, pos_lt_length h a⟩ ⟨_, pos_lt_length h b⟩ a b (get_pos h a) (get_pos h b) hab

/-- The events of `P` are finite when `P` has an environment. -/
theorem finite_of_gamma (h : Gamma P Λ) : Finite P.E :=
  Finite.of_injective (fun e => (⟨h.pos e, pos_lt_length h e⟩ : Fin Λ.length))
    fun _ _ hab => pos_injective h (congrArg Fin.val hab)

end Pos

/-! ## Labels of `U(P)` -/

section Labels

variable {P : TPomset Loc Val}

theorem unbuffer_label (e : (unbuffer P).E) :
    (unbuffer P).label e = Act.unbuffer (P.label e.1) := rfl

theorem not_isWrite (e : (unbuffer P).E) : ¬ (P.label e.1).IsWrite := e.2

theorem unbuffer_isWrite_iff (e : (unbuffer P).E) :
    ((unbuffer P).label e).IsWrite ↔ (P.label e.1).IsBufWrite := by
  have := not_isWrite e
  rw [unbuffer_label]
  revert this
  cases P.label e.1 <;> simp [Act.unbuffer, Act.IsWrite, Act.IsBufWrite]

theorem unbuffer_isRead_iff (e : (unbuffer P).E) :
    ((unbuffer P).label e).IsRead ↔ (P.label e.1).IsRead := by
  rw [unbuffer_label]
  cases P.label e.1 <;> simp [Act.unbuffer, Act.IsRead]

theorem unbuffer_label_eq_read {e : (unbuffer P).E} {x : Loc} {v : Val} :
    (unbuffer P).label e = .read x v ↔ P.label e.1 = .read x v := by
  rw [unbuffer_label]
  cases P.label e.1 <;> simp [Act.unbuffer]

theorem unbuffer_isWriteTo_iff (e : (unbuffer P).E) (x : Loc) :
    ((unbuffer P).label e).IsWriteTo x ↔ ∃ v, P.label e.1 = .bufWrite x v := by
  have := not_isWrite e
  rw [unbuffer_label]
  revert this
  cases P.label e.1 <;> simp [Act.unbuffer, Act.IsWrite, Act.IsWriteTo, eq_comm]

theorem unbuffer_lt {a b : (unbuffer P).E} : (unbuffer P).lt a b ↔ P.lt a.1 b.1 := Iff.rfl

theorem unbuffer_le {a b : (unbuffer P).E} : (unbuffer P).le a b ↔ P.le a.1 b.1 := by
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr h

theorem unbuffer_incomparable {a b : (unbuffer P).E} :
    (unbuffer P).Incomparable a b ↔ P.Incomparable a.1 b.1 := by
  unfold Pomset.Incomparable
  rw [unbuffer_le, unbuffer_le]

/-- The survivor of an event of `P` that is not a global write. -/
def survivor (e : P.E) (he : ¬ (P.label e).IsWrite) : (unbuffer P).E := ⟨e, he⟩

theorem not_isWrite_of_isBufWrite {e : P.E} (he : (P.label e).IsBufWrite) :
    ¬ (P.label e).IsWrite := by
  revert he; cases P.label e <;> simp [Act.IsWrite, Act.IsBufWrite]

end Labels

/-! ## `ω` on events -/

namespace Img

variable {P : TPomset Loc Val} (ω : Balancing P)

theorem img_of_not {e : P.E} (he : ¬ (P.label e).IsBufWrite) : ω.img e = e := by
  simp [Balancing.img, he]

theorem img_of_buf {e : P.E} (he : (P.label e).IsBufWrite) :
    ω.img e = (ω.toIso.toEquiv ⟨e, he⟩).1 := by
  simp [Balancing.img, he]

theorem label_img {e : P.E} (he : (P.label e).IsBufWrite) :
    P.label (ω.img e) = Act.unbuffer (P.label e) := by
  rw [img_of_buf ω he]
  exact ω.toIso.label_eq ⟨e, he⟩

theorem isWrite_img {e : P.E} (he : (P.label e).IsBufWrite) : (P.label (ω.img e)).IsWrite := by
  rw [label_img ω he]
  revert he; cases P.label e <;> simp [Act.IsWrite, Act.IsBufWrite, Act.unbuffer]

theorem lt_img {e : P.E} (he : (P.label e).IsBufWrite) : P.lt e (ω.img e) := by
  rw [img_of_buf ω he]
  exact ω.lt_apply ⟨e, he⟩

theorem le_img (e : P.E) : P.le e (ω.img e) := by
  by_cases he : (P.label e).IsBufWrite
  · exact Or.inr (lt_img ω he)
  · exact Or.inl (img_of_not ω he).symm

theorem img_lt_img_iff {a b : P.E} (ha : (P.label a).IsBufWrite) (hb : (P.label b).IsBufWrite) :
    P.lt (ω.img a) (ω.img b) ↔ P.lt a b := by
  rw [img_of_buf ω ha, img_of_buf ω hb]
  exact ω.toIso.lt_iff ⟨a, ha⟩ ⟨b, hb⟩

theorem img_inj_buf {a b : P.E} (ha : (P.label a).IsBufWrite) (hb : (P.label b).IsBufWrite)
    (h : ω.img a = ω.img b) : a = b := by
  rw [img_of_buf ω ha, img_of_buf ω hb] at h
  have := ω.toIso.toEquiv.injective (Subtype.ext h)
  exact congrArg Subtype.val this

/-- Every global write is `ω(b)` for a buffer write `b`. -/
theorem exists_img {g : P.E} (hg : (P.label g).IsWrite) :
    ∃ b, (P.label b).IsBufWrite ∧ ω.img b = g := by
  let b := ω.toIso.toEquiv.symm ⟨g, hg⟩
  refine ⟨b.1, b.2, ?_⟩
  rw [img_of_buf ω b.2]
  exact congrArg Subtype.val (ω.toIso.toEquiv.apply_symm_apply ⟨g, hg⟩)

/-- Every event with a label in `A_PO` is a representative. -/
theorem exists_rep {e : P.E} (he : (P.label e).IsPo) : ∃ a, ω.rep a = e := by
  by_cases hw : (P.label e).IsWrite
  · obtain ⟨b, hb, hbe⟩ := exists_img ω hw
    exact ⟨⟨b, not_isWrite_of_isBufWrite hb⟩, hbe⟩
  · refine ⟨⟨e, hw⟩, img_of_not ω ?_⟩
    revert he; cases P.label e <;> simp [Act.IsPo, Act.IsBufWrite]

theorem label_rep (a : (unbuffer P).E) : P.label (ω.rep a) = (unbuffer P).label a := by
  unfold Balancing.rep
  rw [unbuffer_label]
  by_cases hb : (P.label a.1).IsBufWrite
  · exact label_img ω hb
  · rw [img_of_not ω hb]
    revert hb; cases P.label a.1 <;> simp [Act.unbuffer, Act.IsBufWrite]

theorem rep_injective : Function.Injective ω.rep := by
  intro a b hab
  unfold Balancing.rep at hab
  apply Subtype.ext
  by_cases ha : (P.label a.1).IsBufWrite <;> by_cases hb : (P.label b.1).IsBufWrite
  · exact img_inj_buf ω ha hb hab
  · exfalso
    rw [img_of_not ω hb] at hab
    exact not_isWrite b (hab ▸ isWrite_img ω ha)
  · exfalso
    rw [img_of_not ω ha] at hab
    exact not_isWrite a (hab ▸ isWrite_img ω hb)
  · rwa [img_of_not ω ha, img_of_not ω hb] at hab

end Img

/-! ## Order axioms for `candOrder` -/

section Order

variable {P : TPomset Loc Val} (ω : Balancing P) {rk : P.E → ℕ}
  (hinj : Function.Injective rk) (hmono : ∀ a b, P.lt a b → rk a < rk b)

include hmono in
theorem rk_le_of_le {a b : P.E} (h : P.le a b) : rk a ≤ rk b := by
  rcases h with rfl | h
  · exact le_rfl
  · exact (hmono _ _ h).le

include hmono in
/-- An event that is not a buffer write keeps its `<_P` successors in `<_T`. -/
theorem candOrder_of_lt_of_not_buf {a b : (unbuffer P).E} (ha : ¬ (P.label a.1).IsBufWrite)
    (hab : P.lt a.1 b.1) : ω.candOrder rk a b := by
  unfold Balancing.candOrder Balancing.rep
  rw [Img.img_of_not ω ha]
  exact lt_of_lt_of_le (hmono _ _ hab) (rk_le_of_le hmono (Img.le_img ω b.1))

include hmono in
theorem candOrder_of_img_lt {a b : (unbuffer P).E} (hab : P.lt (ω.img a.1) b.1) :
    ω.candOrder rk a b :=
  lt_of_lt_of_le (hmono _ _ hab) (rk_le_of_le hmono (Img.le_img ω b.1))

theorem candOrder_irrefl (a : (unbuffer P).E) : ¬ ω.candOrder rk a a := Nat.lt_irrefl _

theorem candOrder_trans {a b c : (unbuffer P).E} :
    ω.candOrder rk a b → ω.candOrder rk b c → ω.candOrder rk a c := Nat.lt_trans

include hinj in
theorem candOrder_total {a b : (unbuffer P).E} (hab : a ≠ b) :
    ω.candOrder rk a b ∨ ω.candOrder rk b a := by
  rcases Nat.lt_trichotomy (rk (ω.rep a)) (rk (ω.rep b)) with h | h | h
  · exact Or.inl h
  · exact absurd (Img.rep_injective ω (hinj h)) hab
  · exact Or.inr h

include hinj in
theorem axO : AxO (unbuffer P) (ω.candOrder rk) :=
  fun _ _ _ _ hne => candOrder_total ω hinj hne

theorem not_buf_of_read {a : (unbuffer P).E} (ha : ((unbuffer P).label a).IsRead) :
    ¬ (P.label a.1).IsBufWrite := by
  rw [unbuffer_isRead_iff] at ha
  revert ha; cases P.label a.1 <;> simp [Act.IsRead, Act.IsBufWrite]

include hmono in
theorem axL : AxL (unbuffer P) (ω.candOrder rk) :=
  fun _ _ hr hlt => candOrder_of_lt_of_not_buf ω hmono (not_buf_of_read hr) hlt

include hmono in
theorem axS : AxS (unbuffer P) (ω.candOrder rk) := by
  intro w w' hw hw' hlt
  rw [unbuffer_isWrite_iff] at hw hw'
  exact hmono _ _ ((Img.img_lt_img_iff ω hw hw').2 hlt)

include hmono in
theorem axF (hF : ω.ForkFlushed) : AxF (unbuffer P) (ω.candOrder rk) := by
  intro a₁ a₂ a₃ h₂ h₃ hinc
  by_cases hb : (P.label a₁.1).IsBufWrite
  · obtain ⟨k₂, k₃⟩ := hF a₁.1 a₂.1 a₃.1 hb (not_isWrite a₂) (not_isWrite a₃) h₂ h₃
      (unbuffer_incomparable.1 hinc)
    exact ⟨candOrder_of_img_lt ω hmono k₂, candOrder_of_img_lt ω hmono k₃⟩
  · exact ⟨candOrder_of_lt_of_not_buf ω hmono hb h₂, candOrder_of_lt_of_not_buf ω hmono hb h₃⟩

include hmono in
/-- One half of axiom J: the left element precedes the join. -/
theorem axJ_left (hJ : ω.JoinFlushed) {a₁ a₂ a₃ : (unbuffer P).E}
    (h₁ : (unbuffer P).lt a₁ a₃) (h₂ : (unbuffer P).lt a₂ a₃)
    (hinc : (unbuffer P).Incomparable a₁ a₂) : ω.candOrder rk a₁ a₃ := by
  by_cases hb : (P.label a₁.1).IsBufWrite
  · exact candOrder_of_img_lt ω hmono
      (hJ a₁.1 a₂.1 a₃.1 hb (not_isWrite a₂) (not_isWrite a₃) h₁ h₂
        (unbuffer_incomparable.1 hinc))
  · exact candOrder_of_lt_of_not_buf ω hmono hb h₁

include hmono in
theorem axJ (hJ : ω.JoinFlushed) : AxJ (unbuffer P) (ω.candOrder rk) := by
  intro a₁ a₂ a₃ h₁ h₂ hinc
  refine ⟨axJ_left ω hmono hJ h₁ h₂ hinc, axJ_left ω hmono hJ h₂ h₁ ?_⟩
  exact ⟨hinc.2, hinc.1⟩

end Order

end Silmaril.Proofs.Semantics.SparcTso.Soundness
