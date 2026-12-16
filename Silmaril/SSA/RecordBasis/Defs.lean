module

public import Silmaril.SSA.RecordSaturation.Names.Thms
public import Silmaril.SSA.BaseRecordEquality.Argument.Thms
import Silmaril.Proofs.SSA.RecordBasis.Paths

/-! # Minimal owned heaps for Neel Krishnaswami’s base record equations

New definitions for *ssa-v2* §4.11. See `NOTICES/KrishnaswamiSSA`.
All predicates here are equivariant assertions of the original model.
-/

@[expose] public noncomputable section

namespace SSA.RecordBasis

open Ref Nom SepAlg SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Difference at the given environment and owned heap. -/
def diff (P Q : Assn (model N) Γ) : Assn (model N) Γ :=
  ⟨fun γ => P.sat γ \ Q.sat γ, fun π γ w h =>
    ⟨P.smul_mem π γ w h.1, fun b => h.2 ((Q.mem_smul_iff ..).mp b)⟩⟩

/-- Remove every heap with a strictly smaller admitted part. -/
def basis (P : Assn (model N) Γ) : Assn (model N) Γ :=
  diff P (P.star (diff .top .emp))

/-- At each environment, no two admitted heaps are proper extensions of one another. -/
def Antichain (P : Assn (model N) Γ) : Prop :=
  ∀ γ p f w, p ∈ P.sat γ → w ∈ P.sat γ → Join p f w → f = emp

/-- Both owned parts can occur in a common framed state. -/
def Compatible (p q : Heap N) : Prop := ∃ w f g, Join f p w ∧ Join g q w

open RecordObstruction Relation in
theorem path_smul (P : Assn (model N) Γ) (π : FinPerm N) {γ : (model N).env Γ} {p q : Heap N}
    (h : ReflTransGen (Edge (P.sat γ)) p q) :
    ReflTransGen (Edge (P.sat (π • γ))) (π • p) (π • q) :=
  Proofs.path_smul P π h

/-- Select whole components of the common-frame graph of R. -/
def spread (R seed : Assn (model N) Γ) : Assn (model N) Γ where
  sat γ := {w | w ∈ R.sat γ ∧ ∃ p ∈ seed.sat γ,
    Relation.ReflTransGen (RecordObstruction.Edge (R.sat γ)) p w}
  smul_mem π _ _ h := let ⟨p, hp, path⟩ := h.2
    ⟨R.smul_mem π _ _ h.1, π • p, seed.smul_mem π _ _ hp, path_smul R π path⟩

/-- Left footprints with a compatible right footprint at the same input. -/
def boundary (P Q : Assn (model N) Γ) : Assn (model N) Γ where
  sat γ := {p | p ∈ P.sat γ ∧ ∃ q ∈ Q.sat γ, Compatible p q}
  smul_mem π _ _ h := let ⟨q, b, _, _, _, j, k⟩ := h.2
    ⟨P.smul_mem π _ _ h.1, π • q, Q.smul_mem π _ _ b, _, _, _,
      NomSepAlg.join_smul π j, NomSepAlg.join_smul π k⟩

variable {A : sig.Ty}

/-- Inputs whose argument cannot be inferred uniquely from framed ownership. -/
def ambiguous (R : Assn (model N) (A :: Γ)) : Assn (model N) (A :: Γ) where
  sat δ := {p | p ∈ R.sat δ ∧ ∃ y ≠ δ.2, ∃ q ∈ R.sat (δ.1, y), Compatible p q}
  smul_mem π _ _ h := let ⟨y, ne, q, b, _, _, _, j, k⟩ := h.2
    ⟨R.smul_mem π _ _ h.1, π • y, fun e => ne (smul_left_cancel π e), π • q,
      R.smul_mem π _ _ b, _, _, _, NomSepAlg.join_smul π j, NomSepAlg.join_smul π k⟩

/-- Arguments with no names beyond those of the old environment. -/
def known (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A : sig.Ty) :
    Assn (model N) (A :: Γ) :=
  .pure (fun δ => supp (𝔸 := N) δ.2 ⊆ supp δ.1)
    (fun _ _ h _ a => mem_supp_smul.mpr (h (mem_supp_smul.mp a)))

/-- The joint basis with the support-preserving inputs removed. -/
def unknown (P Q : Assn (model N) (A :: Γ)) : Assn (model N) (A :: Γ) :=
  diff (basis (P.or Q)) (known N Γ A)

/-- Give an overlapping minimal footprint to the first premise.
Discard components where choosing a side is unproblematic. -/
def mixed (P Q : Assn (model N) (A :: Γ)) : Assn (model N) (A :: Γ) :=
  let R := unknown P Q
  spread R (boundary (R.and P) (diff R P))

/-- Keep only the components with a possible ambiguity of the argument. -/
def core (P Q : Assn (model N) (A :: Γ)) : Assn (model N) (A :: Γ) :=
  let R := mixed P Q
  spread R (ambiguous R)

/-- One arrow of the original calculus with no entry grade promise. -/
abbrev EqAt {l : sig.LTy} (L : LTyR (model N) Γ l) (t u : RTm (model N) Γ l (.lab (.arr A)))
    (P : Assn (model N) (A :: Γ)) : Prop :=
  Der (specs N) (HeapTypicality.effects N) (.eqLab L t u (.arr A P .none))

/-- Normal form for the *domains* of a candidate separation.
Every retained component has a conflicting edge and an ambiguous argument.
There are no restrictions on the two programs or their proofs. -/
structure Reduced (P Q : Assn (model N) (A :: Γ)) : Prop where
  antichain : Antichain (P.or Q)
  disjoint : ∀ δ, Disjoint (P.sat δ) (Q.sat δ)
  missing : ∀ δ, ((P.or Q).sat δ).Nonempty → ¬ supp (𝔸 := N) δ.2 ⊆ supp δ.1
  conflict : (P.or Q).Entails (spread (P.or Q) (boundary P Q))
  ambiguity : (P.or Q).Entails (spread (P.or Q) (ambiguous (P.or Q)))

/-- Disjoint, witness-free inputs at one entry and one unrestricted exit. -/
def ReducedFailure (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) : Prop :=
  ∃ (C A : sig.Ty) (t u : RTm (model N) Γ (.arr C) (.lab (.arr A)))
    (P Q : Assn (model N) (A :: Γ)),
    let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
    Reduced P Q ∧ EqAt L t u P ∧ EqAt L t u Q ∧ ¬ EqAt L t u (P.or Q)

end SSA.RecordBasis
