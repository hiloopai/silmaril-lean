module

public import Silmaril.Formats.Compression.Lossless.Core.Defs
public import Silmaril.Logic.Institution.Basic
public import Mathlib.CategoryTheory.Discrete.Basic

/-! # The institution of named lawful families

An institution (`Silmaril.Logic.Institution`: a functor `Sig ⥤ Room`) whose
models are named families of lawful codes, for a fixed plaintext type `α`.
It follows the tokenizer institution (`Formats.Tokenization.Institution`).

| component | here |
| --- | --- |
| signatures | `Sig`: a type of names |
| morphisms | `Sig.Hom`: renamings of names (plain functions) |
| models | `Model α A`: a lawful code `Lossless α` for every name, a *named lawful family* (discrete) |
| reduct | `Model.reduct σ M`: precompose the family with the renaming |
| sentences | `Sen A`: equations `t ≐ u` between terms `(name, bytes)` |
| translation | rename the names of both terms; bytes are preserved |
| satisfaction | `M ⊨ t ≐ u`: both terms decode, to an equal plaintext |

A term `⟨n, b⟩` reads the stored bytes `b` with the code named `n`. An
equation holds when some plaintext is denoted by both sides. Each code is
lawful, so the two plaintexts are then unique. An equation with both sides at
the same name is the code's byte PER (`Thms.sat_same_name_iff`).

**Byte specialization with a null name.** For byte plaintexts, `NullSen A`
lets a term also use the null name `none`. It always denotes the identity
codec (`Lossless.identity`), so `⟨none, b⟩` denotes the literal bytes `b`.
`nullInst` is the resulting institution. Renamings act on `Option` names by
`Option.map`, and the null name is preserved. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Inst

open CategoryTheory

/-- A signature: a type of names. -/
structure Sig where
  Name : Type

/-- A signature morphism: a renaming of names. -/
@[ext] structure Sig.Hom (A B : Sig) where
  rename : A.Name → B.Name

instance : Category Sig where
  Hom := Sig.Hom
  id _ := ⟨id⟩
  comp σ τ := ⟨τ.rename ∘ σ.rename⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A term: stored bytes read with a named code. -/
structure Term (N : Type) where
  name : N
  bytes : Bytes

/-- Rename a term. -/
def Term.map {N N' : Type} (f : N → N') (t : Term N) : Term N' := ⟨f t.name, t.bytes⟩

/-- Sentences: equations between terms. -/
abbrev Sen (A : Sig) := Term A.Name × Term A.Name

/-- Sentence translation: rename both terms, keep the bytes. -/
def Sen.map {A B : Sig} (σ : A ⟶ B) (φ : Sen A) : Sen B := (φ.1.map σ.rename, φ.2.map σ.rename)

/-- A named lawful family: a lawful code for every name. -/
structure Model (α : Type) (A : Sig) : Type 1 where
  code : A.Name → Lossless α

/-- Reduct along a renaming: precompose the family. -/
def Model.reduct {α : Type} {A B : Sig} (σ : A ⟶ B) (M : Model α B) : Model α A := ⟨M.code ∘ σ.rename⟩

/-- Two terms denote a common plaintext under a family of codes. -/
def Agree {α N : Type} (code : N → Lossless α) (t u : Term N) : Prop :=
  ∃ x, (code t.name).rel t.bytes x ∧ (code u.name).rel u.bytes x

/-- Satisfaction: both sides decode, to an equal plaintext. -/
def Sat {α : Type} {A : Sig} (M : Model α A) (φ : Sen A) : Prop := Agree M.code φ.1 φ.2

/-! ### Byte specialization with a null name -/

/-- Sentences whose terms may use the null name `none`. -/
abbrev NullSen (A : Sig) := Term (Option A.Name) × Term (Option A.Name)

/-- Translation keeps the null name. -/
def NullSen.map {A B : Sig} (σ : A ⟶ B) (φ : NullSen A) : NullSen B :=
  (φ.1.map (Option.map σ.rename), φ.2.map (Option.map σ.rename))

/-- The family extended by the null name, read as the identity codec. -/
def withNull {N : Type} (code : N → Lossless Bytes) : Option N → Lossless Bytes
  | none => Lossless.identity
  | some n => code n

/-- Satisfaction with the null name as literal identity. -/
def NullSat {A : Sig} (M : Model Bytes A) (φ : NullSen A) : Prop := Agree (withNull M.code) φ.1 φ.2

end Silmaril.Formats.Compression.Lossless.Inst
