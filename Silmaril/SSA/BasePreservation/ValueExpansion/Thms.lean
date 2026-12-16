module

public import Silmaril.SSA.BasePreservation.ValueExpansion.Defs
import Silmaril.Proofs.SSA.BasePreservation.ValueExpansion.Root

/-!
# Rewriting and reverse value β in the pinned base calculus

New proofs for Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-value-expansion.md`.
-/

public section

namespace SSA.BasePreservation.ValueExpansion

open Ref SSA.Std BaseStructure Escape Conservativity.Sequential RootBeta

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {A B : sig.Ty} {L : LTyR (model N) Γ l} {m : Mode} {σ τ : Subst Δ Γ}

/-! ## Regular source, arbitrary contracts, standard effects -/

section
variable {S : Specs (model N)} {F : Assn (model N) Γ}
local notation "D" => Der S (HeapTypicality.effects N)

/-- Frame a region and change its actual arguments at once. Preserve the whole grade. -/
theorem frame_reg {u : Reg sig Δ l} {P : Assn (model N) Γ} {ε : Fx}
    (d : On S (HeapTypicality.effects N) Regular (.reg m L ((embed (model N) u).subst σ) P ε))
    (h : Agree F σ τ) :
    D (.reg m (L.star F) ((embed (model N) u).subst τ) (P.star F) ε) :=
  Proofs.frame_reg d h

/-- Change the actuals of a label on a frame, preserving all entry grades. -/
theorem frame_lab {u : Lbl sig Δ l k} {M : LTyR (model N) Γ k}
    (d : On S (HeapTypicality.effects N) Regular (.lab m L ((embed (model N) u).subst σ) M))
    (h : Agree F σ τ) :
    D (.lab m (L.star F) ((embed (model N) u).subst τ) (M.star F)) :=
  Proofs.frame_lab d h

end

/-! ## Unrestricted derivations, original five contracts and empty equation table -/

variable {P : Assn (model N) Γ} {ε : Fx}

/-- One typing suffices for the pinned rewrite equation in either direction. -/
theorem change_arg {u : Reg sig (A :: Γ) l} {v w : Tm sig .pure Γ A}
    (h : ∀ γ, (P.sat γ).Nonempty → (model N).val v γ = (model N).val w γ)
    (d : Proven (.reg m L ((embed (model N) u).subst₁ v) P ε)) :
    Proven (.reg m L ((embed (model N) u).subst₁ w) P ε) ∧
      Proven (.eqReg L ((embed (model N) u).subst₁ v) ((embed (model N) u).subst₁ w) P) :=
  Proofs.change_arg h d

/-- Change a whole environment of pure actuals. Only inhabited inputs must agree. -/
theorem arguments {u : Reg sig Δ l} (h : Agree P σ τ)
    (d : Proven (.reg m L ((embed (model N) u).subst σ) P ε)) :
    Proven (.reg m L ((embed (model N) u).subst τ) P ε) ∧
      Proven (.eqReg L ((embed (model N) u).subst σ) ((embed (model N) u).subst τ) P) :=
  Proofs.arguments h d

/-- Recover the embedded body if evaluation of the original actuals recovers
the new environment on its enabled inputs. No syntactic section is required. -/
theorem graph {u : Reg sig Δ l} {ι : Subst Δ Γ} (σ : Subst Γ Δ) {Q : Assn (model N) Δ}
    (d : Proven (.reg m L ((embed (model N) u).subst ι) P ε))
    (hp : Q.Entails (P.substS σ))
    (hg : ∀ δ, (Q.sat δ).Nonempty → (model N).substEnv ι ((model N).substEnv σ δ) = δ) :
    Proven (.reg m (L.substS σ) (embed (model N) u) Q ε) :=
  Proofs.graph σ d hp hg

/-- Recover the body of a one-variable substitution on the graph of its actual. -/
theorem one {u : Reg sig (A :: Γ) l} {v : Tm sig .pure Γ A}
    (d : Proven (.reg m L ((embed (model N) u).subst₁ v) P ε)) :
    Proven (.reg m L.wk (embed (model N) u) (P.wk.and (Assn.eqTop v)) ε) :=
  Proofs.one d

/-- Recover both variables of a paired substitution, with all effect promises. -/
theorem two {u : Reg sig (B :: A :: Γ) l} {v : Tm sig .pure Γ A} {w : Tm sig .pure Γ B}
    (d : Proven (.reg m L ((embed (model N) u).subst₂ v w) P ε)) :
    Proven (.reg m L.wk.wk (embed (model N) u) (P.wk.wk.and (Assn.pairTop (.pair v w))) ε) :=
  Proofs.two d

/-- Introduce a left injection even when the unreachable alternative contains arbitrary ghosts. -/
theorem left {u : Reg sig (A :: Γ) l} (s : RTm (model N) (B :: Γ) l .reg) {v : Tm sig .pure Γ A}
    (d : Proven (.reg m L ((embed (model N) u).subst₁ v) P ε)) :
    Proven (.reg m L (.case (.inl v) (embed (model N) u) s) P ε) :=
  Proofs.left s d

/-- Introduce a right injection with an unrestricted other branch. -/
theorem right {u : Reg sig (B :: Γ) l} (s : RTm (model N) (A :: Γ) l .reg) {v : Tm sig .pure Γ B}
    (d : Proven (.reg m L ((embed (model N) u).subst₁ v) P ε)) :
    Proven (.reg m L (.case (.inr v) s (embed (model N) u)) P ε) :=
  Proofs.right s d

variable {u : Reg sig Γ l} {s : RTm (model N) Γ l .reg}

/-- All four root value lets and lambda application admit expansion at the same grade.
Only the expanded program needs to be given as an embedding. -/
theorem expand (b : ValueStep (embed (model N) u) s) (d : Proven (.reg m L s P ε)) :
    Proven (.reg m L (embed (model N) u) P ε) ∧ Proven (.eqReg L (embed (model N) u) s P) :=
  Proofs.expand b d

/-- Both directions in either mode. -/
theorem typing_iff (b : ValueStep (embed (model N) u) s) :
    Proven (.reg m L (embed (model N) u) P ε) ↔ Proven (.reg m L s P ε) :=
  ⟨fun d => (b.contract d).1, fun d => (expand b d).1⟩

end SSA.BasePreservation.ValueExpansion
