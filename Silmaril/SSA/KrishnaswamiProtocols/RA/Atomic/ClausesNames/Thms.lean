module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Clauses.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.ClausesNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/ClausesNames.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# The clauses of the atomic operations, and names (notes/concurrent/ra/cas.md 3.4, 5.2)

The three properties of a clause of `RA/Atomic/SafeNames.lean`, for the four clauses of the stage
(`RA/Atomic/Clauses.lean`).  The meaning `semR` and the application `app` of a family to a value are
asked to be equivariant where a permutation is used.

* `smul_acell`, `smul_hpt`, `supp_acell_subset`, `supp_hpt_subset`: the part with one cell and the
  part with one history, permuted, and their names.
* `allocAtCl_equiv`, `casCl_equiv`, `xchgCl_equiv`, `unshareCl_equiv`, `atFam_equiv`: the four
  clauses are equivariant.
* `allocAtCl_names`, `casCl_names`, `xchgCl_names`, `unshareCl_names`, `atFam_names`: at the exits
  of the four clauses the names of the part are known.
* `casCl_forget`, `xchgCl_forget`, `unshareCl_forget`, `allocAtCl_forget`, `atFam_forget`: the four
  clauses can forget names.  For `alloc_at`, a new location that is one of the names forgotten is
  exchanged for one that is not, and the family with it.  The clause chooses the family after the
  location for this: the clause that chooses a family first, among those whose names are known,
  cannot forget names (cas.md 3.4).
* `Protocols.ASafe.smul`, `Protocols.ASafe.names`, `Protocols.ASafe.forget_names`: RA-safety for the stage is equivariant, at the
  end the names of the part are known, and names can be forgotten.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## One cell and one history, permuted -/

/-- The part with one cell, permuted. -/
theorem smul_acell (π : FinPerm 𝔸) (l : 𝔸) (c : ACell Fam) :
    π • acell Fml l c = acell Fml (π l) (π • c) :=
  proof_smul_acell π l c

/-- The part with one history, permuted. -/
theorem smul_hpt (π : FinPerm 𝔸) (l : 𝔸) (h : Hist 𝔸) :
    π • hpt Fam Fml l h = hpt Fam Fml (π l) (π • h) :=
  proof_smul_hpt π l h

/-- The names of the part with one cell: the location and the names of the family. -/
theorem supp_acell_subset (l : 𝔸) (c : ACell Fam) :
    supp (𝔸 := 𝔸) (acell Fml l c) ⊆ insert l (supp c.fam) :=
  proof_supp_acell_subset l c

/-- The names of the part with one history: the location and the names of the history. -/
theorem supp_hpt_subset (l : 𝔸) (h : Hist 𝔸) :
    supp (𝔸 := 𝔸) (hpt Fam Fml l h) ⊆ insert l (supp h) :=
  proof_supp_hpt_subset l h

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}

/-! ## The four clauses are equivariant -/

section Equiv

variable
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), p ∈ semR φ V →
    π • p ∈ semR (π • φ) (π • V))
  (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)

include hsem happ

/-- The clause of `alloc_at` is equivariant. -/
theorem allocAtCl_equiv : (Protocols.allocAtCl semR app).Equiv :=
  proof_allocAtCl_equiv hsem happ

/-- The clause of `cas` is equivariant. -/
theorem casCl_equiv : (casCl semR app).Equiv :=
  proof_casCl_equiv hsem happ

/-- The clause of `xchg` is equivariant. -/
theorem xchgCl_equiv : (xchgCl semR app).Equiv :=
  proof_xchgCl_equiv hsem happ

/-- The clause of `unshare` is equivariant. -/
theorem unshareCl_equiv : (unshareCl semR app).Equiv :=
  proof_unshareCl_equiv hsem happ

/-- The clauses of the stage are equivariant. -/
theorem atFam_equiv : XFam.Equiv (Protocols.atFam semR app) :=
  proof_atFam_equiv hsem happ

end Equiv

/-! ## At the exits of the four clauses the names of the part are known -/

/-- At the exit of `alloc_at` the names of the part are known: those of the rest of the part, the
new location and the names of the family. -/
theorem allocAtCl_names : (Protocols.allocAtCl semR app).Names :=
  proof_allocAtCl_names

/-- At the exits of `cas` the names of the part are known: the part itself if it failed, a part of
the product with the part of the cell if it wrote. -/
theorem casCl_names : (casCl semR app).Names :=
  proof_casCl_names

/-- At the exit of `xchg` the names of the part are known. -/
theorem xchgCl_names : (xchgCl semR app).Names :=
  proof_xchgCl_names

/-- At the exit of `unshare` the names of the part are known.  The new history has the view of the
thread in its entry: the names of the view at the entry are used. -/
theorem unshareCl_names : (unshareCl semR app).Names :=
  proof_unshareCl_names

/-- At the exits of the clauses of the stage the names of the part are known. -/
theorem atFam_names : XFam.Names (Protocols.atFam semR app) :=
  proof_atFam_names

/-! ## Forgetting names: `cas`, `xchg`, `unshare` -/

/-- The clause of `cas` can forget names.  It chooses no name and no syntax. -/
theorem casCl_forget : (casCl semR app).Forget :=
  proof_casCl_forget

/-- The clause of `xchg` can forget names. -/
theorem xchgCl_forget : (xchgCl semR app).Forget :=
  proof_xchgCl_forget

/-- The clause of `unshare` can forget names. -/
theorem unshareCl_forget : (unshareCl semR app).Forget :=
  proof_unshareCl_forget

/-! ## Forgetting names: `alloc_at` -/

section ForgetAlloc

variable
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), p ∈ semR φ V →
    π • p ∈ semR (π • φ) (π • V))
  (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)

include hsem happ

/-- **The clause of `alloc_at` can forget names.**  A new location that is one of the names
forgotten is exchanged for one that is not, and the family that the clause chose for that one is
exchanged with it: the family is chosen after the location, so it may be another for each. -/
theorem allocAtCl_forget : (Protocols.allocAtCl semR app).Forget :=
  proof_allocAtCl_forget hsem happ

/-- The clauses of the stage can forget names. -/
theorem atFam_forget : XFam.Forget (Protocols.atFam semR app) :=
  proof_atFam_forget hsem happ

end ForgetAlloc

/-! ## The laws for the stage -/

section Stage

variable {X : Type} [Nominal 𝔸 X]

/-- RA-safety for the stage is equivariant. -/
theorem Protocols.ASafe.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)
    {Q Q' : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp Sp' : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} {p : APart 𝔸 Fam Fml}
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : Protocols.ASafe semR app Q Sp D V c p) :
    Protocols.ASafe semR app Q' Sp' (D.map π.toEmbedding) (π • V) (π • c) (π • p) :=
  RSafeX.smul equivariantC (atFam_equiv hsem happ) hsem π hQ hSp hs

/-- **The law of known names**, for the stage. -/
theorem Protocols.ASafe.names {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} {p : APart 𝔸 Fam Fml}
    (hs : Protocols.ASafe semR app Q Sp D V c p) (hp : supp p ⊆ D) :
    Protocols.ASafe semR app (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D V c p :=
  RSafeX.names cmem_w1 atFam_names hs hp

/-- **Forgetting names**, for the stage. -/
theorem Protocols.ASafe.forget_names
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)
    {Q₀ : Set (X × RA.View 𝔸 × APart 𝔸 Fam Fml)} {S₀ : Set (RA.View 𝔸 × APart 𝔸 Fam Fml)}
    {D s : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    {p : APart 𝔸 Fam Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp p ⊆ D)
    (hs : Protocols.ASafe semR app (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p) :
    Protocols.ASafe semR app (namesPostR Q₀) (namesStopR S₀) D V c p :=
  RSafeX.forget_names equivariantC cmem_w1 (atFam_equiv hsem happ) (atFam_forget hsem happ) hsem
    hQ hS hc hV hp hs

end Stage

end Atomic

end RAV

end SSA
