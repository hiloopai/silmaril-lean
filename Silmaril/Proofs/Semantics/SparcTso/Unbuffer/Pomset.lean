module

public import Silmaril.Semantics.SparcTso.Unbuffer.Defs
public import Silmaril.Semantics.Pomset.Thms
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma

/-!
# `U` and the pomset operations

`U` commutes with `∥`, with `;` and with ω-fold `;` up to `Iso`, provided `U` does
not turn an infinite left operand into a finite one (`Reflects`). Flushed buffers
vanish under `U`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Unbuffer

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

/-- `U(P)` is finite only when `P` is: deleting global writes never turns an
infinite pomset into a finite one. -/
def Reflects (P : TPomset Loc Val) : Prop := Finite (unbuffer P).E → Finite P.E

theorem unbuffer_E (P : TPomset Loc Val) :
    (unbuffer P).E = {e : P.E // ¬ (P.label e).IsWrite} := rfl

theorem unbuffer_lt (P : TPomset Loc Val) (a b : (unbuffer P).E) :
    (unbuffer P).lt a b ↔ P.lt a.1 b.1 := Iff.rfl

theorem unbuffer_label (P : TPomset Loc Val) (a : (unbuffer P).E) :
    (unbuffer P).label a = (P.label a.1).unbuffer := rfl

/-- An isomorphism out of `U(P)`, from an equivalence on the non-global-write events. -/
def isoMk {P : TPomset Loc Val} {Q : TPomset Loc Val}
    (f : {e : P.E // ¬ (P.label e).IsWrite} ≃ Q.E)
    (hlt : ∀ a b, Q.lt (f a) (f b) ↔ P.lt a.1 b.1)
    (hlabel : ∀ a, Q.label (f a) = (P.label a.1).unbuffer) : Iso (unbuffer P) Q where
  toEquiv := f
  lt_iff := hlt
  label_eq := hlabel

theorem finite_unbuffer {P : TPomset Loc Val} (h : Finite P.E) : Finite (unbuffer P).E :=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem reflects_of_finite {P : TPomset Loc Val} (h : Finite P.E) : Reflects P := fun _ => h

/-- `U` respects isomorphism. -/
def unbufferCongr {P Q : TPomset Loc Val} (e : Iso P Q) : Iso (unbuffer P) (unbuffer Q) where
  toEquiv := e.toEquiv.subtypeEquiv fun a => by rw [e.label_eq]
  lt_iff a b := e.lt_iff a.1 b.1
  label_eq a := by
    change (Q.label (e.toEquiv a.1)).unbuffer = (P.label a.1).unbuffer
    rw [e.label_eq]

theorem reflects_of_iso {P Q : TPomset Loc Val} (e : Iso P Q) (h : Reflects P) : Reflects Q :=
  fun hQ => (finite_iff_of_iso e).1 (h ((finite_iff_of_iso (unbufferCongr e)).2 hQ))

/-- `U({a}) ≅ {a}` relabelled, for `a` not a global write. -/
def unbufferSingle {a : Act Loc Val} (ha : ¬ a.IsWrite) :
    Iso (unbuffer (single a)) (single a.unbuffer) :=
  isoMk (Equiv.subtypeUnivEquiv fun _ => ha) (fun _ _ => Iff.rfl) fun _ => rfl

/-- Flushed writes vanish under `U`. -/
def unbufferBuf (L : Buf Loc Val) : Iso (unbuffer (Buf.pomset L)) empty :=
  isoMk
    { toFun := fun e => absurd (by simp [Buf.pomset, ofList, Act.IsWrite]) e.2
      invFun := fun e => e.elim
      left_inv := fun e => absurd (by simp [Buf.pomset, ofList, Act.IsWrite]) e.2
      right_inv := fun e => e.elim }
    (fun e => absurd (by simp [Buf.pomset, ofList, Act.IsWrite]) e.2)
    (fun e => absurd (by simp [Buf.pomset, ofList, Act.IsWrite]) e.2)

/-- The carrier equivalence shared by `∥` and concatenation. -/
def sumEquiv (P Q : TPomset Loc Val) :
    {s : P.E ⊕ Q.E // ¬ (Sum.elim P.label Q.label s).IsWrite} ≃
      {e : P.E // ¬ (P.label e).IsWrite} ⊕ {e : Q.E // ¬ (Q.label e).IsWrite} where
  toFun s := match s with
    | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
    | ⟨.inr a, h⟩ => .inr ⟨a, h⟩
  invFun s := match s with
    | .inl a => ⟨.inl a.1, a.2⟩
    | .inr a => ⟨.inr a.1, a.2⟩
  left_inv s := by rcases s with ⟨a | a, h⟩ <;> rfl
  right_inv s := by rcases s with a | a <;> rfl

def unbufferPar (P Q : TPomset Loc Val) :
    Iso (unbuffer (par P Q)) (par (unbuffer P) (unbuffer Q)) :=
  isoMk (sumEquiv P Q)
    (by rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> exact Iff.rfl)
    (by rintro ⟨a | a, ha⟩ <;> rfl)

def unbufferConcat (P Q : TPomset Loc Val) :
    Iso (unbuffer (concat P Q)) (concat (unbuffer P) (unbuffer Q)) :=
  isoMk (sumEquiv P Q)
    (by rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> exact Iff.rfl)
    (by rintro ⟨a | a, ha⟩ <;> rfl)

/-- `U(P;Q) ≅ U(P);U(Q)` when `U(P)` is infinite exactly when `P` is. -/
noncomputable def unbufferSeq {P : TPomset Loc Val} (hP : Reflects P) (Q : TPomset Loc Val) :
    Iso (unbuffer (seq P Q)) (seq (unbuffer P) (unbuffer Q)) := by
  classical
  by_cases h : Finite P.E
  · exact (unbufferCongr (seqOfFinite P Q h)).trans
      ((unbufferConcat P Q).trans (seqOfFinite _ _ (finite_unbuffer h)).symm)
  · exact (unbufferCongr (seqOfInfinite P Q h)).trans
      (seqOfInfinite _ _ fun h' => h (hP h')).symm

theorem reflects_single (a : Act Loc Val) : Reflects (single a) :=
  reflects_of_finite (inferInstanceAs (Finite PUnit))

theorem reflects_buf (L : Buf Loc Val) : Reflects (Buf.pomset L) :=
  reflects_of_finite (inferInstanceAs (Finite (Fin _)))

theorem reflects_par {P Q : TPomset Loc Val} (hP : Reflects P) (hQ : Reflects Q) :
    Reflects (par P Q) := fun h => by
  have h' := (finite_iff_of_iso (unbufferPar P Q)).1 h
  have hP' : Finite P.E := hP (@Finite.of_injective _ _ h' Sum.inl Sum.inl_injective)
  have hQ' : Finite Q.E := hQ (@Finite.of_injective _ _ h' Sum.inr Sum.inr_injective)
  exact inferInstanceAs (Finite (P.E ⊕ Q.E))

theorem reflects_seq {P Q : TPomset Loc Val} (hP : Reflects P) (hQ : Reflects Q) :
    Reflects (seq P Q) := fun h => by
  classical
  by_cases hf : Finite P.E
  · have h' := (finite_iff_of_iso ((unbufferCongr (seqOfFinite P Q hf)).trans
      (unbufferConcat P Q))).1 h
    have hQ' : Finite Q.E := hQ (@Finite.of_injective _ _ h' Sum.inr Sum.inr_injective)
    exact (finite_iff_of_iso (seqOfFinite P Q hf)).2 (inferInstanceAs (Finite (P.E ⊕ Q.E)))
  · exact absurd (hP ((finite_iff_of_iso (unbufferCongr (seqOfInfinite P Q hf))).1 h)) hf

/-! ## ω-fold sequential composition -/

/-- `U` commutes with ω-fold `;` when it preserves infiniteness of every component. -/
def unbufferOmegaSeq {Q : ℕ → TPomset Loc Val} (hQ : ∀ n, Reflects (Q n)) :
    Iso (unbuffer (omegaSeq Q)) (omegaSeq fun n => unbuffer (Q n)) :=
  isoMk
    (Q := omegaSeq fun n => unbuffer (Q n))
    { toFun := fun a => ⟨(⟨a.1.1.1, (⟨a.1.1.2, a.2⟩ : (unbuffer (Q a.1.1.1)).E)⟩ :
          Σ n, (unbuffer (Q n)).E), fun m hm => finite_unbuffer (a.1.2 m hm)⟩
      invFun := fun a => ⟨⟨⟨a.1.1, a.1.2.1⟩, fun m hm => hQ m (a.2 m hm)⟩, a.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (by
      rintro ⟨⟨⟨n, a⟩, ha⟩, hwa⟩ ⟨⟨⟨m, b⟩, hb⟩, hwb⟩
      change omegaLt (fun n => unbuffer (Q n)) ⟨n, (⟨a, hwa⟩ : (unbuffer (Q n)).E)⟩
        ⟨m, (⟨b, hwb⟩ : (unbuffer (Q m)).E)⟩ ↔ omegaLt Q ⟨n, a⟩ ⟨m, b⟩
      constructor
      · rintro (h | ⟨rfl, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, h⟩
      · rintro (h | ⟨rfl, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, h⟩)
    (by rintro ⟨⟨⟨n, a⟩, ha⟩, hwa⟩; rfl)

open Classical in
/-- ω-fold `;` of non-empty components is infinite. -/
theorem not_finite_omegaSeq {Q : ℕ → TPomset Loc Val} (hne : ∀ n, Nonempty (Q n).E) :
    ¬ Finite (omegaSeq Q).E := by
  intro hf
  by_cases hall : ∀ n, Finite (Q n).E
  · let f : ℕ → (omegaSeq Q).E := fun n => ⟨⟨n, (hne n).some⟩, fun m _ => hall m⟩
    have : Function.Injective f := by
      intro n m h
      exact congrArg (fun a : (omegaSeq Q).E => a.1.1) h
    exact @not_finite ℕ _ (Finite.of_injective f this)
  · have hex : ∃ n, ¬ Finite (Q n).E := not_forall.1 hall
    let m := Nat.find hex
    let f : (Q m).E → (omegaSeq Q).E := fun a =>
      ⟨⟨m, a⟩, fun k hk => not_not.1 (Nat.find_min hex hk)⟩
    have : Function.Injective f := by
      intro a b h
      have := congrArg (fun a : (omegaSeq Q).E => a.1) h
      simp only [f] at this
      exact eq_of_heq (Sigma.mk.inj this).2
    exact Nat.find_spec hex (Finite.of_injective f this)

/-- An ω-fold `;` whose components are all non-empty under `U` satisfies `Reflects`. -/
theorem reflects_omegaSeq {Q : ℕ → TPomset Loc Val} (hQ : ∀ n, Reflects (Q n))
    (hne : ∀ n, Nonempty (unbuffer (Q n)).E) : Reflects (omegaSeq Q) := fun h =>
  absurd ((finite_iff_of_iso (unbufferOmegaSeq hQ)).1 h) (not_finite_omegaSeq hne)

/-! ## Flushes around a phrase -/

/-- `U([L₁];P;[L₄]) ≅ U(P)`. -/
noncomputable def unbufferFlushed (L₁ L₄ : Buf Loc Val) {P : TPomset Loc Val} (hP : Reflects P) :
    Iso (unbuffer (seq (seq (Buf.pomset L₁) P) (Buf.pomset L₄))) (unbuffer P) :=
  (unbufferSeq (reflects_seq (reflects_buf L₁) hP) _).trans <|
    (seqCongr ((unbufferSeq (reflects_buf L₁) P).trans
      ((seqCongr (unbufferBuf L₁) (Iso.refl _)).trans (emptySeq _))) (unbufferBuf L₄)).trans
      (seqEmpty _)

theorem reflects_flushed (L₁ L₄ : Buf Loc Val) {P : TPomset Loc Val} (hP : Reflects P) :
    Reflects (seq (seq (Buf.pomset L₁) P) (Buf.pomset L₄)) :=
  reflects_seq (reflects_seq (reflects_buf L₁) hP) (reflects_buf L₄)

/-- `U(L;(P ∥ Q)) ≅ U(P) ∥ U(Q)`: the fork/join shape. -/
noncomputable def unbufferForkJoin (L : Buf Loc Val) (P Q : TPomset Loc Val) :
    Iso (unbuffer (seq (Buf.pomset L) (par P Q))) (par (unbuffer P) (unbuffer Q)) :=
  (unbufferSeq (reflects_buf L) _).trans <|
    (seqCongr (unbufferBuf L) (unbufferPar P Q)).trans (emptySeq _)

theorem nonempty_seq_left {P Q : TPomset Loc Val} (h : Nonempty P.E) : Nonempty (seq P Q).E :=
  ⟨⟨.inl h.some, Or.inl rfl⟩⟩

theorem nonempty_par_left {P Q : TPomset Loc Val} (h : Nonempty P.E) : Nonempty (par P Q).E :=
  ⟨.inl h.some⟩

end Silmaril.Proofs.Semantics.SparcTso.Unbuffer
