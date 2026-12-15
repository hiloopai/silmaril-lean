module

public import Silmaril.SSA.Krishnaswami.Thread.SegNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PiSafeForget

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeForget.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `π`-safety: equivariance, and names that can be forgotten (notes/concurrent/model.md 5.12)

`π`-safety is equivariant, and a thread that knows the names of its part can forget the names that
are not names of its tree or of its part.  These are `SafeD.smul` and `SafeD.forget_names` of
`Thread/SafeDNames.lean`, for `π`-safety.

* `SafeDF.cast`, `SafeDF.smul`: one unfolding of safety with the split determined is equivariant,
  for any relation on the continuations that is.
* `PiSafe.smul`: `π`-safety is equivariant.
* `SegEnd.forget`: an end of a segment, for a thread that knows `D`, is an end for a thread that
  knows `D` and `s`, up to a permutation that fixes `D`.
* `SafeDF.forget_thr`: one unfolding of safety at a thread node, with names forgotten.
* `PiSafe.forget_names`: names that are not names of the tree or of the part can be forgotten, and
  at the end the names of the part are known.
* `segNames_det`, `segNames_ro`, `segNames_nb`: the three predicates on segments have `SegNames`.
  For `Ψ_nb`: `ARuns.weaken`, `AEnds.anti`, `NbAt.forget` (`ARuns.anti`, `ADiv.anti` are in
  `Par/AlongNom.lean`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

/-! ## The ends of a segment, with names forgotten -/

section Seg

variable {Z : Type u} [Nominal 𝔸 Z]

/-- An end of a segment, for a thread that knows `D`, is an end for a thread that knows `D` and
`s`, up to a permutation that fixes `D`: the names that the run makes are taken apart from `s`.
Uses (W1). -/
theorem SegEnd.forget (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {D D' : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h h' : W} (hx : M.SegEnd D c h D' z h') :
    ∀ s : Finset 𝔸, Supports (↑D : Set 𝔸) c → ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧
      M.SegEnd (D ∪ s) c h (D'.map π.toEmbedding ∪ s) (π • z) (π • h') :=
  SegEnd.proof_forget hE hW1 hx

end Seg

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

/-! ## One unfolding of safety is equivariant -/

section Smul

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}

/-- One unfolding of safety along equations. -/
theorem SafeDF.cast {R : SafeRelD 𝔸 S W Fml X} (hF : M.SafeDF sem R Q Sp D c p) (hD : D = D')
    (hc : c = c') (hp : p = p') : M.SafeDF sem R Q Sp D' c' p' :=
  SafeDF.proof_cast hF hD hc hp

/-- One unfolding of safety is equivariant, if the relation on the continuations is.  The
postconditions of the permuted thread have the permuted parts of the postconditions. -/
theorem SafeDF.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {R R' : SafeRelD 𝔸 S W Fml X}
    (hR : ∀ (Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml))
      (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) →
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) →
      R Q Sp D c p → R' Q' Sp' (D.map π.toEmbedding) (π • c) (π • p))
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hF : M.SafeDF sem R Q Sp D c p) :
    M.SafeDF sem R' Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) :=
  SafeDF.proof_smul hE hsem π hR hQ hSp hF

end Smul

/-! ## One unfolding of safety at a thread node, with names forgotten -/

/-- One unfolding of safety at a thread node, with names forgotten.  The continuations are in a
relation `R` that is equivariant, for a thread that knows `D` and `s`; with `s` forgotten they are
asked to be in `R'`, for the postconditions with the names of the part known.  Uses (W1). -/
theorem SafeDF.forget_thr (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R R' : SafeRelD 𝔸 S W Fml X}
    (hsmul : ∀ (π : FinPerm 𝔸) (Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
      (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) →
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) →
      R Q Sp D c p → R Q' Sp' (D.map π.toEmbedding) (π • c) (π • p))
    (hR' : ∀ (Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml))
      (Q₀ : Set (X × Part 𝔸 W Fml)) (S₀ : Set (Part 𝔸 W Fml)) (D s : Finset 𝔸)
      (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D', namesPost Q₀ D' ⊆ Q' D') → (∀ D', namesStop S₀ D' ⊆ Sp' D') →
      Supports (↑D : Set 𝔸) Q₀ → Supports (↑D : Set 𝔸) S₀ → Supports (↑D : Set 𝔸) c →
      supp p ⊆ D → R (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p → R' Q' Sp' D c p)
    {Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ' : ∀ D', namesPost Q₀ D' ⊆ Q' D') (hS' : ∀ D', namesStop S₀ D' ⊆ Sp' D')
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ))
    (hp : supp p ⊆ D)
    (hF : M.SafeDF sem R (fun _ => Q₀) (fun _ => S₀) (D ∪ s)
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p) :
    M.SafeDF sem R' Q' Sp' D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p :=
  SafeDF.proof_forget_thr hW1 hsem hsmul hR' hQ' hS' hQ hS hc hp hF

/-! ## `π`-safety -/

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

section PiSmul

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- `π`-safety is equivariant, for a predicate on segments and a predicate on generators that
are.  The postconditions of the permuted thread have the permuted parts of the postconditions. -/
theorem PiSafe.smul (hE : M.Equivariant) (hN : M.SegNames Ψ)
    (hgen : ∀ (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) (p : Part 𝔸 W Fml),
      gen a p → gen (π • a) (π • p))
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : M.PiSafe sem Ψ gen Q Sp D c p) :
    M.PiSafe sem Ψ gen Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) :=
  PiSafe.proof_smul hE hN hgen hsem π hQ hSp hs

end PiSmul

/-- Names that are not names of the tree or of the part can be forgotten, and at the end the names
of the part are known.  Uses (W1). -/
theorem PiSafe.forget_names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hN : M.SegNames Ψ)
    (hgen : ∀ (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) (p : Part 𝔸 W Fml),
      gen a p → gen (π • a) (π • p))
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.PiSafe sem Ψ gen (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p) :
    M.PiSafe sem Ψ gen (namesPost Q₀) (namesStop S₀) D c p :=
  PiSafe.proof_forget_names hE hW1 hN hgen hsem hQ hS hc hp hs

/-! ## The predicates on segments -/

section Preds

variable {Z : Type u} [Nominal 𝔸 Z]

/-- `Ψ_det` is equivariant, and it does not read the names known. -/
theorem segNames_det (hE : M.Equivariant) : M.SegNames (psiDet M) where
  smul := fun π _ _ _ hc => psiDet_smul hE π hc
  forget := fun _ _ hc => hc

/-- `Ψ_ro` is equivariant, and names can be forgotten in it.  Uses (W1). -/
theorem segNames_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    M.SegNames (psiRo M) :=
  proof_segNames_ro hE hI hW

/-! ### `Ψ_nb` -/

section Nb

variable {E : Env 𝔸 W}

/-- More names known, apart from the names that the run makes: the same run. -/
theorem ARuns.weaken {D : Finset 𝔸} {c c' : Tree S.R Z} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    ∀ {s : Finset 𝔸}, Disjoint (B ∪ N) s → M.ARuns E (D ∪ s) c h q B N c' h' q' :=
  @ARuns.proof_weaken 𝔸 _ _ S W _ _ _ M Z _ E D c c' h h' q q' B N r

/-- Fewer names known: the same runs that end. -/
theorem AEnds.anti {D D' : Finset 𝔸} {c : Tree S.R Z} {h : W} {q q' : E.Q}
    (he : M.AEnds E D c h q q') (hD : D' ⊆ D) : M.AEnds E D' c h q q' :=
  AEnds.proof_anti he hD

/-- Names that are not names of the tree can be forgotten: the names forgotten are taken apart from
those that the run makes, by a permutation that fixes the names known to the environment. -/
theorem NbAt.forget (hE : M.Equivariant) {D s : Finset 𝔸} {c : Tree S.R Z} {w : W}
    (hc : Supports (↑D : Set 𝔸) c) (hnb : M.NbAt (D ∪ s) c w) : M.NbAt D c w :=
  NbAt.proof_forget hE hc hnb

end Nb

/-- `Ψ_nb` is equivariant, and names can be forgotten in it. -/
theorem segNames_nb (hE : M.Equivariant) : M.SegNames (psiNb M) where
  smul := fun π _ _ _ hΨ => psiNb_smul hE π hΨ
  forget := fun hc _ hΨ g w hj => ⟨(hΨ g w hj).1, (hΨ g w hj).2.forget hE hc⟩

end Preds

end Machine

end SSA
