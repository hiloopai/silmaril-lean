module

public import Init

@[expose] public section

namespace Silmaril.Milawa
universe u v

/-- Ordered proof objects indexed by their conclusions. The family can be the
baseline derivation type or a family of checked proof references in one context. -/
inductive ProofList {Formula : Type u} (Proof : Formula → Type v) : List Formula → Type (max u v)
  | nil : ProofList Proof []
  | cons {f : Formula} {fs : List Formula} :
      Proof f → ProofList Proof fs → ProofList Proof (f :: fs)

namespace ProofList

variable {Formula : Type u} {Proof : Formula → Type v}

def find [DecidableEq Formula] (claim : Formula) {available : List Formula} :
    ProofList Proof available → Option (Proof claim)
  | .nil => none
  | @cons _ _ f _ witness rest =>
      if h : f = claim then some (h ▸ witness) else rest.find claim

/-- Select a witness for each requested formula, in request order and with
repeated requests retained. For each request use the first matching proof. -/
def select [DecidableEq Formula] {available : List Formula} (proofs : ProofList Proof available) :
    (needed : List Formula) → Option (ProofList Proof needed)
  | [] => some .nil
  | f :: fs =>
    match proofs.find f, proofs.select fs with
    | some witness, some witnesses => some (.cons witness witnesses)
    | _, _ => none

end ProofList

/-- Milawa's `remove-duplicates` retains the last occurrence of each element. -/
def keepLast {α : Type u} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then keepLast as else a :: keepLast as

/-- Several rewrite rules place the residual proof, when present, before the
ordered forced proofs. -/
structure RulePremises (Formula : Type u) where
  residual : Option Formula
  forced : List Formula

namespace RulePremises

variable {Formula : Type u}

def ordered (premises : RulePremises Formula) : List Formula :=
  premises.residual.toList ++ premises.forced

/-- Split an ordered proof vector before any formula lookup. The residual
and a forced proof may have the same claim and occupy distinct slots. -/
def split {Proof : Type v} (premises : RulePremises Formula) (proofs : List Proof) :
    Option Proof × List Proof :=
  match premises.residual with
  | none => (none, proofs)
  | some _ => (proofs.head?, proofs.drop 1)

def forcedProofs {Proof : Formula → Type v} (premises : RulePremises Formula) :
    ProofList Proof premises.ordered → ProofList Proof premises.forced :=
  match premises with
  | ⟨none, _⟩ => fun proofs => proofs
  | ⟨some _, _⟩ => fun | .cons _ proofs => proofs

/-- Reuse a residual proof when its conclusion is already the exact claim. -/
def reuseResidual [DecidableEq Formula] {Proof : Formula → Type v}
    (premises : RulePremises Formula) (claim : Formula) :
    ProofList Proof premises.ordered → Option (Proof claim) :=
  match premises with
  | ⟨none, _⟩ => fun _ => none
  | ⟨some residual, _⟩ => fun
    | .cons witness _ =>
      if h : residual = claim then some (h ▸ witness) else none

end RulePremises

end Silmaril.Milawa
