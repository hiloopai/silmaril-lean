module

public import Silmaril.Semantics.Pomset.Defs
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Pomsets: proofs of the algebraic laws

Proofs behind `Silmaril.Semantics.Pomset.Thms`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Pomset

open Silmaril.Semantics Silmaril.Semantics.Pomset

universe u v w x

variable {L : Type v}

/-! ## Isomorphisms -/

def isoRefl (P : Pomset.{u} L) : Iso P P where
  toEquiv := Equiv.refl _
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

def isoSymm {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) : Iso Q P where
  toEquiv := e.toEquiv.symm
  lt_iff a b := by
    rw [← e.lt_iff]; simp
  label_eq a := by
    rw [← e.label_eq]; simp

def isoTrans {P : Pomset.{u} L} {Q : Pomset.{w} L} {R : Pomset.{x} L}
    (e : Iso P Q) (f : Iso Q R) : Iso P R where
  toEquiv := e.toEquiv.trans f.toEquiv
  lt_iff a b := by simp [f.lt_iff, e.lt_iff]
  label_eq a := by simp [f.label_eq, e.label_eq]

/-! ## Parallel composition -/

def parComm (P Q : Pomset.{u} L) : Iso (par P Q) (par Q P) where
  toEquiv := Equiv.sumComm _ _
  lt_iff a b := by cases a <;> cases b <;> rfl
  label_eq a := by cases a <;> rfl

def parAssoc (P Q R : Pomset.{u} L) : Iso (par (par P Q) R) (par P (par Q R)) where
  toEquiv := Equiv.sumAssoc _ _ _
  lt_iff a b := by
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> rfl
  label_eq a := by rcases a with (a | a) | a <;> rfl

def parEmpty (P : Pomset.{u} L) : Iso (par P empty) P where
  toEquiv := Equiv.sumEmpty _ _
  lt_iff a b := by
    rcases a with a | a
    · rcases b with b | b
      · rfl
      · exact b.elim
    · exact a.elim
  label_eq a := by
    rcases a with a | a
    · rfl
    · exact a.elim

def emptyPar (P : Pomset.{u} L) : Iso (par empty P) P :=
  isoTrans (parComm _ _) (parEmpty P)

def parCongr {P P' Q Q' : Pomset.{u} L} (e : Iso P P') (f : Iso Q Q') :
    Iso (par P Q) (par P' Q') where
  toEquiv := Equiv.sumCongr e.toEquiv f.toEquiv
  lt_iff a b := by
    rcases a with a | a <;> rcases b with b | b
    · exact e.lt_iff a b
    · exact Iff.rfl
    · exact Iff.rfl
    · exact f.lt_iff a b
  label_eq a := by
    rcases a with a | a
    · exact e.label_eq a
    · exact f.label_eq a

/-! ## Concatenation -/

def concatAssoc (P Q R : Pomset.{u} L) : Iso (concat (concat P Q) R) (concat P (concat Q R)) where
  toEquiv := Equiv.sumAssoc _ _ _
  lt_iff a b := by
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> rfl
  label_eq a := by rcases a with (a | a) | a <;> rfl

def concatEmpty (P : Pomset.{u} L) : Iso (concat P empty) P where
  toEquiv := Equiv.sumEmpty _ _
  lt_iff a b := by
    rcases a with a | a
    · rcases b with b | b
      · rfl
      · exact b.elim
    · exact a.elim
  label_eq a := by
    rcases a with a | a
    · rfl
    · exact a.elim

def emptyConcat (P : Pomset.{u} L) : Iso (concat empty P) P where
  toEquiv := Equiv.emptySum _ _
  lt_iff a b := by
    rcases a with a | a
    · exact a.elim
    · rcases b with b | b
      · exact b.elim
      · rfl
  label_eq a := by
    rcases a with a | a
    · exact a.elim
    · rfl

def concatCongr {P P' Q Q' : Pomset.{u} L} (e : Iso P P') (f : Iso Q Q') :
    Iso (concat P Q) (concat P' Q') where
  toEquiv := Equiv.sumCongr e.toEquiv f.toEquiv
  lt_iff a b := by
    rcases a with a | a <;> rcases b with b | b
    · exact e.lt_iff a b
    · exact Iff.rfl
    · exact Iff.rfl
    · exact f.lt_iff a b
  label_eq a := by
    rcases a with a | a
    · exact e.label_eq a
    · exact f.label_eq a

/-! ## Sequential composition -/

/-- The induced sub-pomset on all events is the pomset itself. -/
def inducedTop (P : Pomset.{u} L) (S : P.E → Prop) (h : ∀ e, S e) : Iso (P.induced S) P where
  toEquiv := Equiv.subtypeUnivEquiv h
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

def seqOfFinite (P Q : Pomset.{u} L) (h : Finite P.E) : Iso (seq P Q) (concat P Q) :=
  inducedTop _ _ fun _ => Or.inr h

/-- When the left operand is infinite only its events survive. -/
def seqOfInfinite (P Q : Pomset.{u} L) (h : ¬ Finite P.E) : Iso (seq P Q) P where
  toEquiv :=
    { toFun := fun s => Sum.getLeft s.1 (by
          rcases s with ⟨s, hs⟩
          rcases hs with hs | hs
          · exact hs
          · exact (h hs).elim)
      invFun := fun a => ⟨.inl a, Or.inl rfl⟩
      left_inv := by
        rintro ⟨s, hs⟩
        rcases s with s | s
        · rfl
        · rcases hs with hs | hs
          · simp at hs
          · exact (h hs).elim
      right_inv := fun _ => rfl }
  lt_iff a b := by
    rcases a with ⟨a | a, ha⟩
    · rcases b with ⟨b | b, hb⟩
      · rfl
      · rcases hb with hb | hb
        · simp at hb
        · exact (h hb).elim
    · rcases ha with ha | ha
      · simp at ha
      · exact (h ha).elim
  label_eq a := by
    rcases a with ⟨a | a, ha⟩
    · rfl
    · rcases ha with ha | ha
      · simp at ha
      · exact (h ha).elim

/-! ## Lists -/

/-- Positions of `l₁ ++ l₂` split into positions of `l₁` and of `l₂`. -/
def appendPos (l₁ l₂ : List L) : Fin (l₁ ++ l₂).length ≃ Fin l₁.length ⊕ Fin l₂.length :=
  (finCongr (List.length_append)).trans finSumFinEquiv.symm

theorem appendPos_symm_inl (l₁ l₂ : List L) (a : Fin l₁.length) :
    ((appendPos l₁ l₂).symm (.inl a)).val = a.val := by
  simp [appendPos]

theorem appendPos_symm_inr (l₁ l₂ : List L) (b : Fin l₂.length) :
    ((appendPos l₁ l₂).symm (.inr b)).val = l₁.length + b.val := by
  simp [appendPos]

theorem appendPos_lt (l₁ l₂ : List L) (i j : Fin (l₁ ++ l₂).length) :
    concatLt (ofList l₁) (ofList l₂) (appendPos l₁ l₂ i) (appendPos l₁ l₂ j) ↔ i < j := by
  obtain ⟨s, rfl⟩ := (appendPos l₁ l₂).symm.surjective i
  obtain ⟨t, rfl⟩ := (appendPos l₁ l₂).symm.surjective j
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.lt_def]
  rcases s with a | a <;> rcases t with b | b <;>
    simp only [concatLt, ofList, Fin.lt_def, appendPos_symm_inl, appendPos_symm_inr, true_iff,
      false_iff] <;> omega

theorem appendPos_label (l₁ l₂ : List L) (i : Fin (l₁ ++ l₂).length) :
    Sum.elim (ofList l₁).label (ofList l₂).label (appendPos l₁ l₂ i) = (l₁ ++ l₂).get i := by
  obtain ⟨s, rfl⟩ := (appendPos l₁ l₂).symm.surjective i
  rw [Equiv.apply_symm_apply]
  rcases s with a | b
  · simp only [List.get_eq_getElem, appendPos_symm_inl]
    exact (List.getElem_append_left a.2).symm
  · simp only [List.get_eq_getElem, appendPos_symm_inr]
    rw [List.getElem_append_right (by omega)]
    simp [ofList]

/-- `ofList (l₁ ++ l₂) ≅ ofList l₁ · ofList l₂`. -/
def ofListAppend (l₁ l₂ : List L) : Iso (ofList (l₁ ++ l₂)) (concat (ofList l₁) (ofList l₂)) where
  toEquiv := appendPos l₁ l₂
  lt_iff i j := appendPos_lt l₁ l₂ i j
  label_eq i := appendPos_label l₁ l₂ i

/-! ## Laws of sequential composition

`seq` is not unconditionally `concat`: when the left operand is infinite it drops the
right operand. The laws below hold up to `Iso` by splitting on finiteness. -/

theorem finite_iff_of_iso {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) :
    Finite P.E ↔ Finite Q.E :=
  ⟨fun _ => Finite.of_equiv _ e.toEquiv, fun _ => Finite.of_equiv _ e.toEquiv.symm⟩

instance finite_empty : Finite (empty.{u} (L := L)).E := inferInstanceAs (Finite PEmpty)

theorem not_finite_concat_right {P Q : Pomset.{u} L} (h : ¬ Finite Q.E) :
    ¬ Finite (concat P Q).E := fun hf =>
  h (@Finite.of_injective _ _ hf (Sum.inr : Q.E → P.E ⊕ Q.E) Sum.inr_injective)

theorem finite_concat {P Q : Pomset.{u} L} (hP : Finite P.E) (hQ : Finite Q.E) :
    Finite (concat P Q).E := inferInstanceAs (Finite (P.E ⊕ Q.E))

open Classical in
noncomputable def seqCongr {P P' Q Q' : Pomset.{u} L} (e : Iso P P') (f : Iso Q Q') :
    Iso (seq P Q) (seq P' Q') :=
  if h : Finite P.E then
    isoTrans (seqOfFinite P Q h)
      (isoTrans (concatCongr e f) (isoSymm (seqOfFinite P' Q' ((finite_iff_of_iso e).1 h))))
  else
    isoTrans (seqOfInfinite P Q h)
      (isoTrans e (isoSymm (seqOfInfinite P' Q' (fun h' => h ((finite_iff_of_iso e).2 h')))))

open Classical in
noncomputable def seqEmpty (P : Pomset.{u} L) : Iso (seq P empty) P :=
  if h : Finite P.E then isoTrans (seqOfFinite P empty h) (concatEmpty P)
  else seqOfInfinite P empty h

def emptySeq (P : Pomset.{u} L) : Iso (seq empty P) P :=
  isoTrans (seqOfFinite empty P inferInstance) (emptyConcat P)

open Classical in
noncomputable def seqAssoc (P Q R : Pomset.{u} L) : Iso (seq (seq P Q) R) (seq P (seq Q R)) :=
  if hP : Finite P.E then
    if hQ : Finite Q.E then
      have hPQ : Finite (seq P Q).E :=
        (finite_iff_of_iso (seqOfFinite P Q hP)).2 (finite_concat hP hQ)
      isoTrans (seqOfFinite _ R hPQ)
        (isoTrans (concatCongr (seqOfFinite P Q hP) (isoRefl R))
          (isoTrans (concatAssoc P Q R)
            (isoTrans (concatCongr (isoRefl P) (isoSymm (seqOfFinite Q R hQ)))
              (isoSymm (seqOfFinite P _ hP)))))
    else
      have hPQ : ¬ Finite (seq P Q).E := fun hf =>
        not_finite_concat_right hQ ((finite_iff_of_iso (seqOfFinite P Q hP)).1 hf)
      isoTrans (seqOfInfinite _ R hPQ)
        (isoTrans (seqOfFinite P Q hP)
          (isoTrans (concatCongr (isoRefl P) (isoSymm (seqOfInfinite Q R hQ)))
            (isoSymm (seqOfFinite P _ hP))))
  else
    have hPQ : ¬ Finite (seq P Q).E := fun hf =>
      hP ((finite_iff_of_iso (seqOfInfinite P Q hP)).1 hf)
    isoTrans (seqOfInfinite _ R hPQ)
      (isoTrans (seqOfInfinite P Q hP) (isoSymm (seqOfInfinite P _ hP)))

/-! ## Unfolding ω-fold sequential composition -/

theorem omegaLt_same (Q : ℕ → Pomset.{u} L) (n : ℕ) (a b : (Q n).E) :
    omegaLt Q ⟨n, a⟩ ⟨n, b⟩ ↔ (Q n).lt a b := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact absurd h (Nat.lt_irrefl n)
    · exact h
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem omegaLt_ne (Q : ℕ → Pomset.{u} L) {n m : ℕ} (hnm : n ≠ m) (a : (Q n).E) (b : (Q m).E) :
    omegaLt Q ⟨n, a⟩ ⟨m, b⟩ ↔ n < m := by
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact absurd h hnm
  · exact Or.inl

/-- `Q 0; Q 1; … ≅ Q 0; (Q 1; Q 2; …)`. -/
def omegaSeqUnfold (Q : ℕ → Pomset.{u} L) :
    Iso (omegaSeq Q) (seq (Q 0) (omegaSeq fun n => Q (n + 1))) where
  toEquiv :=
    { toFun := fun x => match x with
        | ⟨⟨0, a⟩, _⟩ => ⟨.inl a, Or.inl rfl⟩
        | ⟨⟨n + 1, a⟩, h⟩ =>
            ⟨.inr ⟨⟨n, a⟩, fun m hm => h (m + 1) (Nat.succ_lt_succ hm)⟩,
              Or.inr (h 0 (Nat.succ_pos n))⟩
      invFun := fun y => match y with
        | ⟨.inl a, _⟩ => ⟨⟨0, a⟩, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
        | ⟨.inr ⟨⟨n, a⟩, h⟩, hf⟩ => ⟨⟨n + 1, a⟩, fun m hm => match m with
            | 0 => hf.resolve_left Bool.false_ne_true
            | m + 1 => h m (Nat.lt_of_succ_lt_succ hm)⟩
      left_inv := by
        rintro ⟨⟨_ | n, a⟩, h⟩ <;> rfl
      right_inv := by
        rintro ⟨a | ⟨⟨n, a⟩, h⟩, hf⟩
        · rfl
        · rfl }
  lt_iff x y := by
    rcases x with ⟨⟨_ | n, a⟩, hx⟩ <;> rcases y with ⟨⟨_ | m, b⟩, hy⟩
    · exact (omegaLt_same Q 0 a b).symm
    · exact ⟨fun _ => (omegaLt_ne Q (Nat.succ_ne_zero m).symm a b).2 (Nat.succ_pos m),
        fun _ => trivial⟩
    · exact ⟨False.elim, fun h => absurd ((omegaLt_ne Q (Nat.succ_ne_zero n) a b).1 h)
        (Nat.not_lt_zero _)⟩
    · show omegaLt (fun n => Q (n + 1)) ⟨n, a⟩ ⟨m, b⟩ ↔ omegaLt Q ⟨n + 1, a⟩ ⟨m + 1, b⟩
      by_cases h : n = m
      · subst h
        rw [omegaLt_same, omegaLt_same]
      · rw [omegaLt_ne _ h, omegaLt_ne _ (fun h' => h (Nat.succ.inj h'))]
        omega
  label_eq x := by
    rcases x with ⟨⟨_ | n, a⟩, hx⟩ <;> rfl

/-! ## Finite height and linearity -/

theorem finiteHeight_of_iso {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q)
    (h : P.FiniteHeight) : Q.FiniteHeight := by
  intro b
  have hb := h (e.toEquiv.symm b)
  refine Finite.of_surjective (fun a : P.below (e.toEquiv.symm b) => (⟨e.toEquiv a.1, ?_⟩ :
    Q.below b)) ?_
  · have := (e.lt_iff a.1 (e.toEquiv.symm b)).2 a.2
    simpa [below] using this
  · rintro ⟨c, hc⟩
    refine ⟨⟨e.toEquiv.symm c, ?_⟩, by simp⟩
    show P.lt _ _
    rw [← e.lt_iff]
    simpa using (show Q.lt c b from hc)

theorem finiteHeight_par {P Q : Pomset.{u} L} (hP : P.FiniteHeight) (hQ : Q.FiniteHeight) :
    (par P Q).FiniteHeight := by
  intro b
  rcases b with b | b
  · have := hP b
    refine Finite.of_surjective (fun a : P.below b => (⟨.inl a.1, a.2⟩ : (par P Q).below (.inl b)))
      ?_
    rintro ⟨c | c, hc⟩
    · exact ⟨⟨c, hc⟩, rfl⟩
    · exact hc.elim
  · have := hQ b
    refine Finite.of_surjective (fun a : Q.below b => (⟨.inr a.1, a.2⟩ : (par P Q).below (.inr b)))
      ?_
    rintro ⟨c | c, hc⟩
    · exact hc.elim
    · exact ⟨⟨c, hc⟩, rfl⟩

theorem finiteHeight_concat {P Q : Pomset.{u} L} [hfin : Finite P.E] (hP : P.FiniteHeight)
    (hQ : Q.FiniteHeight) : (concat P Q).FiniteHeight := by
  intro b
  rcases b with b | b
  · have := hP b
    refine Finite.of_surjective
      (fun a : P.below b => (⟨.inl a.1, a.2⟩ : (concat P Q).below (.inl b))) ?_
    rintro ⟨c | c, hc⟩
    · exact ⟨⟨c, hc⟩, rfl⟩
    · exact hc.elim
  · have := hQ b
    refine Finite.of_surjective
      (fun a : P.E ⊕ Q.below b => match a with
        | .inl a => (⟨.inl a, trivial⟩ : (concat P Q).below (.inr b))
        | .inr a => ⟨.inr a.1, a.2⟩) ?_
    rintro ⟨c | c, hc⟩
    · exact ⟨.inl c, rfl⟩
    · exact ⟨.inr ⟨c, hc⟩, rfl⟩

theorem finiteHeight_induced {P : Pomset.{u} L} (S : P.E → Prop) (hP : P.FiniteHeight) :
    (P.induced S).FiniteHeight := by
  intro b
  have := hP b.1
  refine Finite.of_injective (fun a : (P.induced S).below b => (⟨a.1.1, a.2⟩ : P.below b.1)) ?_
  rintro ⟨⟨a, ha⟩, _⟩ ⟨⟨c, hc⟩, _⟩ h
  have h' : a = c := congrArg Subtype.val h
  subst h'
  rfl

theorem finiteHeight_seq {P Q : Pomset.{u} L} (hP : P.FiniteHeight) (hQ : Q.FiniteHeight) :
    (seq P Q).FiniteHeight := by
  by_cases h : Finite P.E
  · exact finiteHeight_of_iso (isoSymm (seqOfFinite P Q h)) (finiteHeight_concat hP hQ)
  · exact finiteHeight_of_iso (isoSymm (seqOfInfinite P Q h)) hP

theorem isLinear_ofList (l : List L) : (ofList l).IsLinear := by
  intro a b
  rcases lt_trichotomy (α := Fin l.length) a b with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

theorem finiteHeight_ofList (l : List L) : (ofList l).FiniteHeight := fun _ =>
  Subtype.finite (α := Fin l.length)

theorem finiteHeight_omegaSeq {Q : ℕ → Pomset.{u} L} (hQ : ∀ n, (Q n).FiniteHeight) :
    (omegaSeq Q).FiniteHeight := by
  rintro ⟨⟨n, a⟩, ha⟩
  have hfin : ∀ m : Fin n, Finite (Q m).E := fun m => ha m m.2
  have := hQ n a
  refine Finite.of_surjective
    (fun x : (Σ m : Fin n, (Q m).E) ⊕ (Q n).below a => match x with
      | .inl ⟨m, b⟩ => (⟨⟨⟨m, b⟩, fun k hk => ha k (Nat.lt_trans hk m.2)⟩, Or.inl m.2⟩ :
          (omegaSeq Q).below ⟨⟨n, a⟩, ha⟩)
      | .inr b => ⟨⟨⟨n, b.1⟩, ha⟩, Or.inr ⟨rfl, b.2⟩⟩) ?_
  rintro ⟨⟨⟨m, b⟩, hb⟩, hlt⟩
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · exact ⟨.inl ⟨⟨m, hlt⟩, b⟩, rfl⟩
  · exact ⟨.inr ⟨b, hlt⟩, rfl⟩

/-- `omegaSeq` respects componentwise isomorphism. -/
def omegaSeqCongr {Q : ℕ → Pomset.{u} L} {Q' : ℕ → Pomset.{w} L} (e : ∀ n, Iso (Q n) (Q' n)) :
    Iso (omegaSeq Q) (omegaSeq Q') where
  toEquiv := (Equiv.sigmaCongrRight fun n => (e n).toEquiv).subtypeEquiv fun _ =>
    forall₂_congr fun m _ => finite_iff_of_iso (e m)
  lt_iff := by
    rintro ⟨⟨n, a⟩, ha⟩ ⟨⟨m, b⟩, hb⟩
    change omegaLt Q' ⟨n, (e n).toEquiv a⟩ ⟨m, (e m).toEquiv b⟩ ↔ omegaLt Q ⟨n, a⟩ ⟨m, b⟩
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, ((e n).lt_iff a b).1 h⟩
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, ((e n).lt_iff a b).2 h⟩
  label_eq := by
    rintro ⟨⟨n, a⟩, ha⟩
    exact (e n).label_eq a

end Silmaril.Proofs.Semantics.Pomset
