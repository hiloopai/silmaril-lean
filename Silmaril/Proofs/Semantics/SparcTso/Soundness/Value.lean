module

public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Order
import Mathlib.Data.Fintype.Lattice

/-!
# The candidate order of Theorem 4.4: axiom V

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1. For `Λ ∈ Lin(P)` and the order
`candOrder ω (pos)`, each read of `U(P)` satisfies Va, Vb or Vc. The case split
chooses the witness; the values come from the footprint facts of Lemmas 4.2 and 4.3
and the Vc step, taken here as hypotheses about this `P`, `Λ` and footstep.

* If some buffer write to `x` below `r` is flushed after `r` in `Λ`, the one whose
  flush comes last is `<_P`-maximal among the buffer writes to `x` below `r`, and
  Lemma 4.3 gives Vb.
* Otherwise every such buffer write is flushed below `r` (by `ReadComparable`). If a
  global write to `x` precedes `r` in `Λ`, the last one is `ω(b)` for a buffer write
  `b`, and Lemma 4.2 gives Va with witness `b`.
* Otherwise the Vc step gives `σ(x) = v`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

variable {P : TPomset Loc Val} (ω : Balancing P) {Λ : List (Slot P)} (hΛ : Lin P Λ)
  (σ : Loc → Option Val)

/-- Lemma 4.2 for this `P`, `Λ` and footstep. -/
def Lemma42At : Prop :=
  ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
    (∀ b v₁, P.label b = .bufWrite x v₁ → P.lt b r → P.lt (ω.img b) r) →
    ∀ (i : Fin Λ.length) (v' : Val), i.val < hΛ.1.pos r → (Λ.get i).label = .write x v' →
    (∀ j : Fin Λ.length, j.val < hΛ.1.pos r → (Λ.get j).label.IsWriteTo x → j ≤ i) →
    v' = v

/-- Lemma 4.3 for this `P` and footstep. -/
def Lemma43At : Prop :=
  ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
    ∀ (b : P.E) (v' : Val), P.label b = .bufWrite x v' → P.lt b r →
    (∀ b' v₁, P.label b' = .bufWrite x v₁ → P.lt b' r → ¬ P.lt b b') →
    P.lt r (ω.img b) → v' = v

/-- The Vc step for this `P`, `Λ` and initial state. -/
def ReadInitialAt : Prop :=
  ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
    (∀ j : Fin Λ.length, j.val < hΛ.1.pos r → ¬ (Λ.get j).label.IsWriteTo x) →
    (∀ b v₁, P.label b = .bufWrite x v₁ → ¬ P.lt b r) →
    σ x = some v

theorem isBufWrite_of_eq {a : Act Loc Val} {x : Loc} {v : Val} (h : a = .bufWrite x v) :
    a.IsBufWrite := by
  subst h; trivial

theorem slot_label_inl (e : P.E) : (Slot.label (.inl e : Slot P)) = P.label e := rfl

/-- Every entry of `Λ ∈ Lin(P)` is an event. -/
theorem exists_inl_get (hΛ : Lin P Λ) (i : Fin Λ.length) : ∃ e, Λ.get i = .inl e := by
  cases h : Λ.get i with
  | inl e => exact ⟨e, rfl⟩
  | inr w => exact absurd (h ▸ List.get_mem Λ i) (hΛ.2 w)

theorem rep_of_read {r : (unbuffer P).E} {x : Loc} {v : Val} (hr : P.label r.1 = .read x v) :
    ω.rep r = r.1 := by
  unfold Balancing.rep
  exact Img.img_of_not ω (by rw [hr]; simp [Act.IsBufWrite])

theorem pos_rep_lt_length (e : (unbuffer P).E) : hΛ.1.pos (ω.rep e) < Λ.length :=
  pos_lt_length hΛ.1 _

theorem isWriteTo_get_rep {e : (unbuffer P).E} {x : Loc}
    (he : ((unbuffer P).label e).IsWriteTo x) :
    (Λ.get ⟨hΛ.1.pos (ω.rep e), pos_rep_lt_length ω hΛ e⟩).label.IsWriteTo x := by
  rw [get_pos hΛ.1, slot_label_inl]
  obtain ⟨v₁, hv⟩ := (unbuffer_isWriteTo_iff e x).1 he
  unfold Balancing.rep
  rw [Img.label_img ω (isBufWrite_of_eq hv), hv]
  simp [Act.unbuffer, Act.IsWriteTo]

/-- Axiom V for the candidate order. -/
theorem axV (hC : ω.ReadComparable) (h42 : Lemma42At ω hΛ) (h43 : Lemma43At ω)
    (hc : ReadInitialAt hΛ σ) : AxV (unbuffer P) (ω.candOrder hΛ.1.pos) σ := by
  have hinj := pos_injective hΛ.1
  have hmono : ∀ a b, P.lt a b → hΛ.1.pos a < hΛ.1.pos b := fun _ _ => pos_lt_of_lt hΛ.1
  have := finite_of_gamma hΛ.1
  have : Finite (unbuffer P).E :=
    Finite.of_injective (fun e : (unbuffer P).E => e.1) fun _ _ h => Subtype.ext h
  intro r x v hrl
  have hr : P.label r.1 = .read x v := unbuffer_label_eq_read.1 hrl
  have hrep : ω.rep r = r.1 := rep_of_read ω hr
  -- `U`-writes to `x` below `r` whose flush comes after `r` in `Λ`.
  let Late : (unbuffer P).E → Prop := fun b =>
    ((unbuffer P).label b).IsWriteTo x ∧ P.lt b.1 r.1 ∧ hΛ.1.pos r.1 < hΛ.1.pos (ω.rep b)
  by_cases hlate : ∃ b, Late b
  · -- Case Vb.
    right; left
    have : Nonempty {b // Late b} := let ⟨b, hb⟩ := hlate; ⟨⟨b, hb⟩⟩
    obtain ⟨⟨b, hbw, hblt, hbpos⟩, hmax⟩ :=
      Finite.exists_max (fun b : {b // Late b} => hΛ.1.pos (ω.rep b.1))
    obtain ⟨v', hv'⟩ := (unbuffer_isWriteTo_iff b x).1 hbw
    have hbbuf := isBufWrite_of_eq hv'
    -- `b` is `<_P`-maximal among the buffer writes to `x` below `r`.
    have hPmax : ∀ (b' : P.E) (v₁ : Val), P.label b' = .bufWrite x v₁ → P.lt b' r.1 →
        ¬ P.lt b.1 b' := by
      intro b' v₁ hb' hb'r hbb'
      have hb'buf := isBufWrite_of_eq hb'
      let s : (unbuffer P).E := ⟨b', not_isWrite_of_isBufWrite hb'buf⟩
      have himg : hΛ.1.pos (ω.img b.1) < hΛ.1.pos (ω.img b') :=
        hmono _ _ ((Img.img_lt_img_iff ω hbbuf hb'buf).2 hbb')
      have hs : Late s :=
        ⟨(unbuffer_isWriteTo_iff s x).2 ⟨v₁, hb'⟩, hb'r, lt_trans hbpos himg⟩
      exact absurd (hmax ⟨s, hs⟩) (not_le.2 himg)
    have hrω : P.lt r.1 (ω.img b.1) := by
      rcases hC b.1 r.1 hbbuf (by rw [hr]; trivial) hblt with h | h
      · exact absurd (hmono _ _ h) (by rw [← hrep] at hbpos ⊢; exact not_lt.2 hbpos.le)
      · exact h
    have hvv := h43 r.1 x v hr b.1 v' hv' hblt hPmax hrω
    refine ⟨b, ?_, Or.inr hblt, ?_, ?_⟩
    · rw [unbuffer_label, hv', hvv]; rfl
    · intro w' hw' hle hww'
      rcases unbuffer_le.1 hle with heq | hlt'
      · obtain ⟨v₁, hv₁⟩ := (unbuffer_isWriteTo_iff w' x).1 hw'
        rw [heq, hr] at hv₁; cases hv₁
      · obtain ⟨v₁, hv₁⟩ := (unbuffer_isWriteTo_iff w' x).1 hw'
        exact hPmax w'.1 v₁ hv₁ hlt' hww'
    · show hΛ.1.pos (ω.rep r) < hΛ.1.pos (ω.rep b)
      rw [hrep]; exact hbpos
  · -- Every buffer write to `x` below `r` is flushed below `r`.
    have hflushed : ∀ (b : P.E) (v₁ : Val), P.label b = .bufWrite x v₁ → P.lt b r.1 →
        P.lt (ω.img b) r.1 := by
      intro b v₁ hb hbr
      have hbbuf := isBufWrite_of_eq hb
      rcases hC b r.1 hbbuf (by rw [hr]; trivial) hbr with h | h
      · exact h
      · exfalso
        let s : (unbuffer P).E := ⟨b, not_isWrite_of_isBufWrite hbbuf⟩
        exact hlate ⟨s, (unbuffer_isWriteTo_iff s x).2 ⟨v₁, hb⟩, hbr, by
          show hΛ.1.pos r.1 < hΛ.1.pos (ω.img b); exact hmono _ _ h⟩
    -- Positions of writes to `x` before `r`.
    let W : Fin Λ.length → Prop := fun j =>
      j.val < hΛ.1.pos r.1 ∧ (Λ.get j).label.IsWriteTo x
    by_cases hW : ∃ j, W j
    · -- Case Va.
      left
      have : Nonempty {j // W j} := let ⟨j, hj⟩ := hW; ⟨⟨j, hj⟩⟩
      obtain ⟨⟨i, hipos, hiw⟩, himax⟩ := Finite.exists_max (fun j : {j // W j} => j.1)
      obtain ⟨g, hg⟩ := exists_inl_get hΛ i
      have hgpos : hΛ.1.pos g = i.val := pos_eq_of_get hΛ.1 hg
      rw [hg, slot_label_inl] at hiw
      have hgw : (P.label g).IsWrite := by
        revert hiw; cases P.label g <;> simp [Act.IsWriteTo, Act.IsWrite]
      obtain ⟨b, hbbuf, hbg⟩ := Img.exists_img ω hgw
      obtain ⟨v', hgl⟩ : ∃ v', P.label g = .write x v' := by
        revert hiw; cases P.label g <;> simp [Act.IsWriteTo]
      have hbl : P.label b = .bufWrite x v' := by
        have := Img.label_img ω hbbuf
        rw [hbg, hgl] at this
        revert this hbbuf; cases P.label b <;> simp [Act.unbuffer, Act.IsBufWrite]
        intro h₁ h₂; exact ⟨h₁.symm, h₂.symm⟩
      have hmaxW : ∀ j : Fin Λ.length, j.val < hΛ.1.pos r.1 →
          (Λ.get j).label.IsWriteTo x → j ≤ i := fun j hj hjw => himax ⟨j, hj, hjw⟩
      have hvv : v' = v :=
        h42 r.1 x v hr hflushed i v' hipos
          (by rw [hg]; exact hgl) hmaxW
      let wb : (unbuffer P).E := ⟨b, not_isWrite_of_isBufWrite hbbuf⟩
      have hrepw : ω.rep wb = g := hbg
      have hwr : ω.candOrder hΛ.1.pos wb r := by
        show hΛ.1.pos (ω.rep wb) < hΛ.1.pos (ω.rep r)
        rw [hrepw, hrep, hgpos]; exact hipos
      -- A `U`-write to `x` before `r` in `<_T` is at or before `i`.
      have hbefore : ∀ w' : (unbuffer P).E, ((unbuffer P).label w').IsWriteTo x →
          ω.candOrder hΛ.1.pos w' r → hΛ.1.pos (ω.rep w') ≤ i.val := by
        intro w' hw' hw'r
        have hw'r' : hΛ.1.pos (ω.rep w') < hΛ.1.pos r.1 := by
          have := hw'r; unfold Balancing.candOrder at this; rwa [hrep] at this
        exact himax ⟨⟨_, pos_rep_lt_length ω hΛ w'⟩, hw'r', isWriteTo_get_rep ω hΛ hw'⟩
      refine ⟨wb, ?_, Or.inr hwr, ?_, ?_⟩
      · rw [unbuffer_label]; show Act.unbuffer (P.label b) = _; rw [hbl, hvv]; rfl
      · intro w' hw' hle hww'
        rcases hle with heq | hlt'
        · subst heq
          obtain ⟨v₁, hv₁⟩ := (unbuffer_isWriteTo_iff w' x).1 hw'
          rw [hr] at hv₁; cases hv₁
        · have h₁ := hbefore w' hw' hlt'
          have h₂ : hΛ.1.pos (ω.rep wb) < hΛ.1.pos (ω.rep w') := hww'
          rw [hrepw, hgpos] at h₂
          exact absurd h₁ (not_le.2 h₂)
      · intro w' hw' hle
        rcases unbuffer_le.1 hle with heq | hlt'
        · obtain ⟨v₁, hv₁⟩ := (unbuffer_isWriteTo_iff w' x).1 hw'
          rw [heq, hr] at hv₁; cases hv₁
        · obtain ⟨v₁, hv₁⟩ := (unbuffer_isWriteTo_iff w' x).1 hw'
          have hfl := hflushed w'.1 v₁ hv₁ hlt'
          have hw'r : ω.candOrder hΛ.1.pos w' r := by
            show hΛ.1.pos (ω.img w'.1) < hΛ.1.pos (ω.rep r)
            rw [hrep]; exact hmono _ _ hfl
          have h₁ := hbefore w' hw' hw'r
          rw [← hgpos, ← hrepw] at h₁
          rcases lt_or_eq_of_le h₁ with h | h
          · exact Or.inr h
          · exact Or.inl (Img.rep_injective ω (hinj h))
    · -- Case Vc.
      right; right
      have hnoW : ∀ j : Fin Λ.length, j.val < hΛ.1.pos r.1 →
          ¬ (Λ.get j).label.IsWriteTo x := fun j hj hjw => hW ⟨j, hj, hjw⟩
      have hnoT : ∀ w' : (unbuffer P).E, ((unbuffer P).label w').IsWriteTo x →
          ¬ ω.candOrder hΛ.1.pos w' r := by
        intro w' hw' hw'r
        have hw'r' : hΛ.1.pos (ω.rep w') < hΛ.1.pos r.1 := by
          have := hw'r; unfold Balancing.candOrder at this; rwa [hrep] at this
        exact hnoW _ hw'r' (isWriteTo_get_rep ω hΛ hw')
      have hnoP : ∀ (b : P.E) (v₁ : Val), P.label b = .bufWrite x v₁ → ¬ P.lt b r.1 := by
        intro b v₁ hb hbr
        let s : (unbuffer P).E := ⟨b, not_isWrite_of_isBufWrite (isBufWrite_of_eq hb)⟩
        refine hnoT s ((unbuffer_isWriteTo_iff s x).2 ⟨v₁, hb⟩) ?_
        show hΛ.1.pos (ω.img b) < hΛ.1.pos (ω.rep r)
        rw [hrep]; exact hmono _ _ (hflushed b v₁ hb hbr)
      refine ⟨?_, ?_, hc r.1 x v hr hnoW hnoP⟩
      · intro w' hw' hle
        rcases hle with heq | hlt'
        · subst heq
          obtain ⟨v₁, hv₁⟩ := (unbuffer_isWriteTo_iff w' x).1 hw'
          rw [hr] at hv₁; cases hv₁
        · exact hnoT w' hw' hlt'
      · intro w' hw' hle
        obtain ⟨v₁, hv₁⟩ := (unbuffer_isWriteTo_iff w' x).1 hw'
        rcases unbuffer_le.1 hle with heq | hlt'
        · rw [heq, hr] at hv₁; cases hv₁
        · exact hnoP w'.1 v₁ hv₁ hlt'

end Silmaril.Proofs.Semantics.SparcTso.Soundness
