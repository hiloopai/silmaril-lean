module

public import Silmaril.SSA.Krishnaswami.Run.Holds.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Holds

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Holds.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Fx

section Restr

variable {X Y W : Type*} {π : Pred}

theorem restr_starPost [SepAlg W] (Q : Set (X × W)) (F : Set W) (e : X → Fx) :
    restr (SepAlg.starPost Q F) e π = SepAlg.starPost (restr Q e π) F :=
  proof_restr_starPost Q F e

/-- `Q^π` has the support of `Q`, when the effects of the exits are invariant. -/
theorem supports_restr {𝔸 : Type*} [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) W]
    {s : Set 𝔸} {Q : Set (X × W)} {e : X → Fx} (hQ : Supports s Q)
    (he : ∀ (σ : FinPerm 𝔸) x, e (σ • x) = e x) : Supports s (restr Q e π) :=
  proof_supports_restr hQ he

/-- The effects of the exits of a loop body are invariant when those of the exits and of the
labels are. -/
theorem sumElim_smul {𝔸 : Type*} [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y]
    {e : Y → Fx} {eI : X → Fx} (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y)
    (heI : ∀ (σ : FinPerm 𝔸) x, eI (σ • x) = eI x) (σ : FinPerm 𝔸) (z : Y ⊕ X) :
    Sum.elim e eI (σ • z) = Sum.elim e eI z :=
  proof_sumElim_smul he heI σ z

end Restr

end Fx

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem TripleM.triple {m : Mode} {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (h : M.TripleM m c P Q) : M.Triple c P Q :=
  TripleM.proof_triple h

theorem Holds.triple {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    {Q : Set (X × W)} (h : M.Holds m ε D₀ c P Q) : M.Triple c P Q :=
  Holds.proof_triple h

theorem TripleM.of_total {m : Mode} {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (h : M.TripleTotal c P Q) : M.TripleM m c P Q := by
  cases m with
  | part => exact h.1
  | tot => exact h

/-- forget-↓ -/
theorem Holds.forget {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    {Q : Set (X × W)} (h : M.Holds m ε D₀ c P Q) : M.Holds .part ε D₀ c P Q :=
  ⟨h.triple, h.2⟩

theorem TripleM.conseq (hE : M.Equivariant) {m : Mode} {c : Tree S.R X}
    {P P' : Set W} {Q Q' : Set (X × W)} {sQ sQ' : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQ' : Supports (↑sQ' : Set 𝔸) Q') (hT : M.TripleM m c P Q) (hP : P' ⊆ P) (hQQ : Q ⊆ Q') :
    M.TripleM m c P' Q' := by
  cases m with
  | part => exact Triple.conseq hE hQ hQ' hT hP hQQ
  | tot => exact ⟨Triple.conseq hE hQ hQ' hT.1 hP hQQ, fun h hh => hT.2 h (hP hh)⟩

/-- conseq and narrow -/
theorem Holds.conseq (hE : M.Equivariant) {m : Mode} {ε : Fx} {D₀ : Finset 𝔸}
    {c : Tree S.R X} {P P' : Set W} {Q Q' : Set (X × W)} {sQ sQ' : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQ' : Supports (↑sQ' : Set 𝔸) Q')
    (h : M.Holds m ε D₀ c P Q) (hP : P' ⊆ P) (hQQ : Q ⊆ Q') : M.Holds m ε D₀ c P' Q' :=
  ⟨h.1.conseq hE hQ hQ' hP hQQ, fun e => (h.2.1 e).mono hP, fun e => (h.2.2.1 e).mono hP,
    fun e => (h.2.2.2 e).mono hP⟩

/-- A stronger precondition. -/
theorem Holds.mono {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P P' : Set W}
    {Q : Set (X × W)} (h : M.Holds m ε D₀ c P Q) (hP : P' ⊆ P) : M.Holds m ε D₀ c P' Q :=
  Holds.proof_mono h hP

/-- sub-effect -/
theorem Holds.sub {m : Mode} {ε ε' : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    {Q : Set (X × W)} (h : M.Holds m ε D₀ c P Q) (hle : ε.le ε') : M.Holds m ε' D₀ c P Q :=
  ⟨h.1, fun e => h.2.1 (hle.1 e), fun e => h.2.2.1 (hle.2.1 e), fun e => h.2.2.2 (hle.2.2 e)⟩

/-- 4.2 (b): a union of preconditions.  The rules `∨` and `⊥`. -/
theorem Holds.union {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {ι : Sort*}
    {P : ι → Set W} {Q : Set (X × W)} (h : ∀ i, M.Holds m ε D₀ c (P i) Q) :
    M.Holds m ε D₀ c {w | ∃ i, w ∈ P i} Q :=
  Holds.proof_union h

/-- jump to the stoup -/
theorem Holds.ret (m : Mode) (ε : Fx) (D₀ : Finset 𝔸) {x : X} {P : Set W} {Q : Set (X × W)}
    {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) (hD : supp x ⊆ D₀)
    (hPQ : ∀ h ∈ P, (x, h) ∈ Q) : M.Holds m ε D₀ (Tree.ret x) P Q :=
  Holds.proof_ret m ε D₀ hQ hD hPQ

/-- frame -/
theorem Holds.frame (hW1 : NomSepAlg.W1 𝔸 W) {m : Mode} {ε : Fx} {D₀ : Finset 𝔸}
    {c : Tree S.R X} {P F : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F)
    (h : M.Holds m ε D₀ c P Q) : M.Holds m ε D₀ c (SepAlg.star P F) (SepAlg.starPost Q F) :=
  Holds.proof_frame hW1 hQ hF h

/-- stoup-let, and an action followed by its continuation -/
theorem Holds.bind (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {m : Mode}
    {ε ε' : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {d : X → Tree S.R Y} {P : Set W}
    {Q : Set (X × W)} {Q' : Set (Y × W)} {s sd sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQ' : Supports (↑sQ' : Set 𝔸) Q')
    (hc : M.Holds m ε D₀ c P Q) (hdd : ∀ x, M.Holds m ε' (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q} Q') :
    M.Holds m (ε.both ε') D₀ (Tree.bind c d) P Q' :=
  Holds.proof_bind hE hI hW1 hs hd hQ hQ' hc hdd

/-- eq-effect -/
theorem Holds.of_agree (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {m : Mode} {ε₀ ε : Fx} {D₀ : Finset 𝔸} {c c' : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (h : M.Holds m ε₀ D₀ c P Q) (hA : M.Agree c c' P) (h' : M.Holds .part ε D₀ c' P Q) :
    M.Holds m ε D₀ c P Q :=
  ⟨h.1, fun e => (h'.2.1 e).of_agree hA.symm, fun e => (h'.2.2.1 e).of_agree hA.symm,
    fun e => (h'.2.2.2 e).of_agree hE hW1 hA.symm⟩

/-- 4.2 (e): the set `D₀` of `Ψ_nb` can be shrunk to a support of the tree, for a family of
preconditions that is closed under the permutations fixing that support. -/
theorem Nb.shrink (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {D₁ : Finset 𝔸} {c : Tree S.R X}
    (hc : Supports (↑D₁ : Set 𝔸) c) {𝔉 : Set W → Finset 𝔸 → Prop}
    (hcl : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ P D, 𝔉 P D →
      𝔉 (π • P) (D.map π.toEmbedding))
    (hnb : ∀ P D, 𝔉 P D → M.Nb D c P) {P : Set W} {D : Finset 𝔸} (hF : 𝔉 P D) :
    M.Nb D₁ c P :=
  Nb.proof_shrink hI hW1 hc hcl hnb hF

/-- fix: a loop under an invariant. -/
theorem Holds.dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {ε : Fx} {D₀ : Finset 𝔸} {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
    {sc sQ sQI : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Holds .part ε (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I} (sumPost Q I)) (x : X) :
    M.Holds .part ε (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I} Q :=
  Holds.proof_dagger hE hI hW1 hcs hQ hQI hc x

/-- fix↓: a loop with a variant. -/
theorem Holds.daggerTotal (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {ε : Fx} {D₀ : Finset 𝔸} {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)}
    {sc sQ : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {ι : Type*} {r : ι → ι → Prop}
    (hwf : WellFounded r) {I : ι → Set (X × W)} {sU : Finset 𝔸} {sL : ι → Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hU : Supports (↑sU : Set 𝔸) {p | ∃ n, p ∈ I n})
    (hL : ∀ n, Supports (↑(sL n) : Set 𝔸) {p | ∃ m, r m n ∧ p ∈ I m})
    (hc : ∀ x n, M.Holds .tot ε (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I n}
      (sumPost Q {p | ∃ m, r m n ∧ p ∈ I m})) (x : X) (n : ι) :
    M.Holds .tot ε (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I n} Q :=
  Holds.proof_daggerTotal hE hI hW1 hcs hwf hQ hU hL hc x n

/-- ro-inv for a triple: a read-only tree keeps what held of its part. -/
theorem Triple.roInv (hE : M.Equivariant) {c : Tree S.R X} {P F' : Set W} {Q : Set (X × W)}
    {sQ sF : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F')
    (hT : M.Triple c P Q) (hro : M.Ro c P) : M.Triple c (P ∩ F') {q | q ∈ Q ∧ q.2 ∈ F'} :=
  Triple.proof_roInv hE hQ hF hT hro

/-- ro-inv, before the frame: a read-only tree keeps what held of its part. -/
theorem Holds.roInv (hE : M.Equivariant) {m : Mode} {ε : Fx} {D₀ : Finset 𝔸}
    {c : Tree S.R X} {P F' : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F')
    (h : M.Holds m ε D₀ c P Q) (hro : ε.ro) :
    M.Holds m ε D₀ c (P ∩ F') {q | q ∈ Q ∧ q.2 ∈ F'} :=
  Holds.proof_roInv hE hQ hF h hro

/-- `Ψ_nb` with a larger `D₀`. -/
theorem Nb.monoD {D₀ D₁ : Finset 𝔸} {c : Tree S.R X} {P : Set W} (h : M.Nb D₀ c P)
    (hD : D₀ ⊆ D₁) : M.Nb D₁ c P :=
  Nb.proof_monoD h hD

theorem Holds.monoD {m : Mode} {ε : Fx} {D₀ D₁ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    {Q : Set (X × W)} (h : M.Holds m ε D₀ c P Q) (hD : D₀ ⊆ D₁) : M.Holds m ε D₁ c P Q :=
  ⟨h.1, h.2.1, h.2.2.1, fun e => (h.2.2.2 e).monoD hD⟩

/-- 4.2 (e) for a family indexed by a ghost: the names of the ghost need not be counted. -/
theorem Nb.shrinkFam (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {c : Tree S.R X}
    (hc : Supports (↑D : Set 𝔸) c) {Z : Type*} [Nominal 𝔸 Z] {Pf : Z → Set W}
    (hPf : ∀ π : FinPerm 𝔸, (∀ b ∈ D, π b = b) → ∀ a, π • Pf a = Pf (π • a))
    (h : ∀ a, M.Nb (D ∪ supp a) c (Pf a)) (a : Z) : M.Nb D c (Pf a) :=
  Nb.proof_shrinkFam hI hW1 hc hPf h a

/-! ### The properties `Ψ`, for one predicate (theory 4.2 to 4.4) -/

section Psi

variable {π : Pred} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}

/-- Each `Ψ` is a property of the single states of the set. -/
theorem Psi.of_forall (h : ∀ w ∈ P, ∃ P', M.Psi π D₀ c P' ∧ w ∈ P') : M.Psi π D₀ c P :=
  Psi.proof_of_forall h

/-- 4.2 (a) -/
theorem Psi.mono {P' : Set W} (h : M.Psi π D₀ c P) (hP : P' ⊆ P) : M.Psi π D₀ c P' :=
  Psi.proof_mono h hP

/-- 4.2 (b) -/
theorem Psi.union {ι : Sort*} {P : ι → Set W} (h : ∀ i, M.Psi π D₀ c (P i)) :
    M.Psi π D₀ c {w | ∃ i, w ∈ P i} :=
  Psi.of_forall fun _ ⟨i, hw⟩ => ⟨P i, h i, hw⟩

theorem Psi.monoD {D₁ : Finset 𝔸} (h : M.Psi π D₀ c P) (hD : D₀ ⊆ D₁) : M.Psi π D₁ c P :=
  Psi.proof_monoD h hD

/-- 4.2 (c) -/
theorem Psi.of_agree (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {c' : Tree S.R X}
    (h : M.Psi π D₀ c P) (hA : M.Agree c c' P) : M.Psi π D₀ c' P :=
  Psi.proof_of_agree hE hW1 h hA

/-- 4.2 (d) -/
theorem Psi.frame (hW1 : NomSepAlg.W1 𝔸 W) (h : M.Psi π D₀ c P) (F : Set W) :
    M.Psi π D₀ c (SepAlg.star P F) :=
  Psi.proof_frame hW1 h F

/-- 4.2 (e) for a family indexed by a ghost. -/
theorem Psi.shrink (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    (hc : Supports (↑D : Set 𝔸) c) {Z : Type*} [Nominal 𝔸 Z] {Pf : Z → Set W}
    (hPf : ∀ π : FinPerm 𝔸, (∀ b ∈ D, π b = b) → ∀ a, π • Pf a = Pf (π • a))
    (h : ∀ a, M.Psi π (D ∪ supp a) c (Pf a)) (a : Z) : M.Psi π D c (Pf a) :=
  Psi.proof_shrink hI hW1 hc hPf h a

/-- 4.3 -/
theorem Psi.bind (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {d : X → Tree S.R Y} {Q : Set (X × W)} {s sd sQ : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple c P Q) (hc : M.Psi π D₀ c P)
    (hdd : ∀ x, M.Psi π (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q}) :
    M.Psi π D₀ (Tree.bind c d) P :=
  Psi.proof_bind hE hI hW1 hs hd hQ hT hc hdd

/-- 4.4 -/
theorem Psi.dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)} {sc sQ sQI : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hψ : ∀ x, M.Psi π (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I}) (x : X) :
    M.Psi π (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I} :=
  Psi.proof_dagger hE hI hW1 hcs hQ hQI hc hψ x

end Psi

theorem holds_iff {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    {Q : Set (X × W)} :
    M.Holds m ε D₀ c P Q ↔ M.TripleM m c P Q ∧ ∀ π, ε.has π → M.Psi π D₀ c P :=
  proof_holds_iff

theorem Holds.psi {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    {Q : Set (X × W)} (h : M.Holds m ε D₀ c P Q) {π : Pred} (hπ : ε.has π) : M.Psi π D₀ c P :=
  Holds.proof_psi h hπ

/-! ### Validity with an effect at each exit (theory 6.6) -/

section HoldsL

variable {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
  {e : X → Fx}

theorem HoldsL.holds (h : M.HoldsL m ε D₀ c P Q e) : M.Holds m ε D₀ c P Q :=
  HoldsL.proof_holds h

theorem HoldsL.triple (h : M.HoldsL m ε D₀ c P Q e) : M.Triple c P Q := h.1.triple

/-- forget-↓ -/
theorem HoldsL.forget (h : M.HoldsL m ε D₀ c P Q e) : M.HoldsL .part ε D₀ c P Q e :=
  ⟨h.triple, h.2⟩

/-- Validity of 6.1 is the case in which every exit has the effect `1`. -/
theorem holdsL_one_iff :
    M.HoldsL m ε D₀ c P Q (fun _ => Fx.one) ↔ M.Holds m ε D₀ c P Q := by
  refine ⟨HoldsL.holds, fun h => ⟨h.1, fun π hπ => ⟨h.psi hπ, ?_⟩⟩⟩
  rw [Fx.restr_one]
  exact h.triple

/-- With no predicate, validity is the triple: the effects of the exits are not looked at. -/
theorem holdsL_none_iff : M.HoldsL m Fx.none D₀ c P Q e ↔ M.TripleM m c P Q :=
  ⟨fun h => h.1, fun h => ⟨h, fun π hπ => (Fx.not_has_none π hπ).elim⟩⟩

/-- sub-effect -/
theorem HoldsL.sub {ε' : Fx} (h : M.HoldsL m ε D₀ c P Q e) (hle : ε.le ε') :
    M.HoldsL m ε' D₀ c P Q e :=
  ⟨h.1, fun π hπ => h.2 π (hle.has hπ)⟩

/-- A stronger precondition. -/
theorem HoldsL.mono {P' : Set W} (h : M.HoldsL m ε D₀ c P Q e) (hP : P' ⊆ P) :
    M.HoldsL m ε D₀ c P' Q e :=
  ⟨(h.holds.mono hP).1, fun π hπ => ⟨(h.2 π hπ).1.mono hP,
    fun h₀ hh => (h.2 π hπ).2 h₀ (hP hh)⟩⟩

theorem HoldsL.monoD {D₁ : Finset 𝔸} (h : M.HoldsL m ε D₀ c P Q e) (hD : D₀ ⊆ D₁) :
    M.HoldsL m ε D₁ c P Q e :=
  ⟨h.1, fun π hπ => ⟨(h.2 π hπ).1.monoD hD, (h.2 π hπ).2⟩⟩

/-- 4.2 (b): a union of preconditions.  The rules `∨` and `⊥`. -/
theorem HoldsL.union {ι : Sort*} {P : ι → Set W} (h : ∀ i, M.HoldsL m ε D₀ c (P i) Q e) :
    M.HoldsL m ε D₀ c {w | ∃ i, w ∈ P i} Q e :=
  ⟨(Holds.union fun i => (h i).holds).1, fun π hπ => ⟨Psi.union fun i => ((h i).2 π hπ).1,
    fun h₀ ⟨i, hh⟩ => ((h i).2 π hπ).2 h₀ hh⟩⟩

/-- 4.2 (e) for a family indexed by a ghost: the names of the ghost need not be counted. -/
theorem HoldsL.shrink (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    (hc : Supports (↑D : Set 𝔸) c) {Z : Type*} [Nominal 𝔸 Z] {Pf : Z → Set W}
    (hPf : ∀ π : FinPerm 𝔸, (∀ b ∈ D, π b = b) → ∀ a, π • Pf a = Pf (π • a))
    {Qf : Z → Set (X × W)} (h : ∀ a, M.HoldsL m ε (D ∪ supp a) c (Pf a) (Qf a) e) (a : Z) :
    M.HoldsL m ε D c (Pf a) (Qf a) e :=
  ⟨(h a).1, fun π hπ => ⟨Psi.shrink hI hW1 hc hPf (fun a => ((h a).2 π hπ).1) a,
    ((h a).2 π hπ).2⟩⟩

/-- jump to the stoup: each predicate of the effect holds of the effect of the exit. -/
theorem HoldsL.ret (m : Mode) (D₀ : Finset 𝔸) {x : X} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y)
    (hD : supp x ⊆ D₀) (hPQ : ∀ h ∈ P, (x, h) ∈ Q) (hε : (e x).le ε) :
    M.HoldsL m ε D₀ (Tree.ret x) P Q e :=
  have h0 := Holds.ret (M := M) m ε D₀ hQ hD hPQ
  ⟨h0.1, fun _ hπ => ⟨h0.psi hπ, Triple.ret (Fx.supports_restr hQ he) fun h hh =>
    ⟨hPQ h hh, hε.has hπ⟩⟩⟩

/-- conseq and narrow: an exit may have an effect with more predicates. -/
theorem HoldsL.conseq (hE : M.Equivariant) {P' : Set W} {Q' : Set (X × W)} {e' : X → Fx}
    {sQ sQ' : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) (hQ' : Supports (↑sQ' : Set 𝔸) Q')
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (he' : ∀ (σ : FinPerm 𝔸) y, e' (σ • y) = e' y)
    (h : M.HoldsL m ε D₀ c P Q e) (hP : P' ⊆ P) (hQQ : Q ⊆ Q') (hee : ∀ x, (e' x).le (e x)) :
    M.HoldsL m ε D₀ c P' Q' e' :=
  ⟨h.1.conseq hE hQ hQ' hP hQQ, fun π hπ => ⟨(h.2 π hπ).1.mono hP,
    Triple.conseq hE (Fx.supports_restr hQ he) (Fx.supports_restr hQ' he') (h.2 π hπ).2 hP
      (Fx.restr_mono hQQ fun x hx => (hee x).has hx)⟩⟩

/-- frame -/
theorem HoldsL.frame (hW1 : NomSepAlg.W1 𝔸 W) {F : Set W} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F)
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (h : M.HoldsL m ε D₀ c P Q e) :
    M.HoldsL m ε D₀ c (SepAlg.star P F) (SepAlg.starPost Q F) e :=
  ⟨(h.holds.frame hW1 hQ hF).1, fun π hπ => ⟨(h.2 π hπ).1.frame hW1 F, by
    rw [Fx.restr_starPost]
    exact Triple.frame (Fx.supports_restr hQ he) hF (h.2 π hπ).2⟩⟩

/-- then: what is done after the exits is put after the effect, and after that of each
exit. -/
theorem HoldsL.seq (h : M.HoldsL m ε D₀ c P Q e) (δ : Fx) :
    M.HoldsL m (ε.both δ) D₀ c P Q fun x => (e x).both δ :=
  HoldsL.proof_seq h δ

/-- eq-effect: the triple to the exits with `π` and `Ψ_π` are invariant under `≈`. -/
theorem HoldsL.of_agree (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {ε₀ : Fx} {e₀ : X → Fx}
    {c' : Tree S.R X} (h : M.HoldsL m ε₀ D₀ c P Q e₀) (hA : M.Agree c c' P)
    (h' : M.HoldsL .part ε D₀ c' P Q e) : M.HoldsL m ε D₀ c P Q e :=
  ⟨h.1, fun π hπ => ⟨(h'.2 π hπ).1.of_agree hE hW1 hA.symm, (h'.2 π hπ).2.of_agree hA.symm⟩⟩

/-- ro-inv, before the frame and `then`. -/
theorem HoldsL.roInv (hE : M.Equivariant) {F' : Set W} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F')
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (h : M.HoldsL m ε D₀ c P Q e) (hro : ε.ro) :
    M.HoldsL m ε D₀ c (P ∩ F') {q | q ∈ Q ∧ q.2 ∈ F'} e :=
  HoldsL.proof_roInv hE hQ hF he h hro

/-- 6.6 (b), stoup-let: the second tree is entered at an exit `x` of the first with the effect
`e x`. -/
theorem HoldsL.bind (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {d : X → Tree S.R Y} {Q' : Set (Y × W)} {e' : Y → Fx} {s sd sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQ' : Supports (↑sQ' : Set 𝔸) Q')
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (he' : ∀ (σ : FinPerm 𝔸) y, e' (σ • y) = e' y)
    (hc : M.HoldsL m ε D₀ c P Q e)
    (hdd : ∀ x, M.HoldsL m (e x) (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q} Q' e') :
    M.HoldsL m ε D₀ (Tree.bind c d) P Q' e' :=
  HoldsL.proof_bind hE hI hW1 hs hd hQ hQ' he he' hc hdd

/-- 6.6 (b) for an action followed by its continuation: the exits of the first tree have no
effects, and the continuations have one effect. -/
theorem Holds.bindL (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {ε' : Fx} {d : X → Tree S.R Y} {Q' : Set (Y × W)} {e' : Y → Fx} {s sd sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQ' : Supports (↑sQ' : Set 𝔸) Q')
    (he' : ∀ (σ : FinPerm 𝔸) y, e' (σ • y) = e' y) (hc : M.Holds m ε D₀ c P Q)
    (hdd : ∀ x, M.HoldsL m ε' (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q} Q' e') :
    M.HoldsL m (ε.both ε') D₀ (Tree.bind c d) P Q' e' :=
  Holds.proof_bindL hE hI hW1 hs hd hQ hQ' he' hc hdd

/-- 6.6 (c), fix: a loop under an invariant, with an effect for each label of the loop. -/
theorem HoldsL.dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
    {e : Y → Fx} {eI : X → Fx} {sc sQ sQI : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (heI : ∀ (σ : FinPerm 𝔸) x, eI (σ • x) = eI x)
    (hc : ∀ x, M.HoldsL .part (eI x) (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I} (sumPost Q I)
      (Sum.elim e eI)) (x : X) :
    M.HoldsL .part (eI x) (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I} Q e :=
  HoldsL.proof_dagger hE hI hW1 hcs hQ hQI he heI hc x

/-- 6.6 (c), fix↓: a loop with a variant.  The effect of a label does not depend on the
variant. -/
theorem HoldsL.daggerTotal (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {e : Y → Fx} {eI : X → Fx}
    {sc sQ : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {ι : Type*} {r : ι → ι → Prop}
    (hwf : WellFounded r) {I : ι → Set (X × W)} {sU : Finset 𝔸} {sL : ι → Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hU : Supports (↑sU : Set 𝔸) {p | ∃ n, p ∈ I n})
    (hL : ∀ n, Supports (↑(sL n) : Set 𝔸) {p | ∃ m, r m n ∧ p ∈ I m})
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (heI : ∀ (σ : FinPerm 𝔸) x, eI (σ • x) = eI x)
    (hc : ∀ x n, M.HoldsL .tot (eI x) (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I n}
      (sumPost Q {p | ∃ m, r m n ∧ p ∈ I m}) (Sum.elim e eI)) (x : X) (n : ι) :
    M.HoldsL .tot (eI x) (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I n} Q e :=
  HoldsL.proof_daggerTotal hE hI hW1 hcs hwf hQ hU hL he heI hc x n

end HoldsL

end Machine

end SSA
