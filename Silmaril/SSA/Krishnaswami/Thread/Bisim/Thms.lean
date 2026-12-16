module

public import Silmaril.SSA.Krishnaswami.Thread.Bisim.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Bisim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Bisim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Ends

variable {R R' R₁ R₂ : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
  {e e' e'' : Tree.End 𝔸 Fml S X}

omit [Infinite 𝔸] in
/-- Two related pairs of ends with the same middle. -/
theorem EndBisim.comp (h₁ : EndBisim R₁ e e') (h₂ : EndBisim R₂ e' e'') :
    EndBisim (fun a b => ∃ m, R₁ a m ∧ R₂ m b) e e'' :=
  EndBisim.proof_comp h₁ h₂

omit [Infinite 𝔸] in
/-- Related ends, permuted. -/
theorem EndBisim.smul (π : FinPerm 𝔸) (hR : ∀ a b, R a b → R' (π • a) (π • b))
    (h : EndBisim R e e') : EndBisim R' (π • e) (π • e') :=
  EndBisim.proof_smul π hR h

end Ends

namespace Machine

variable (M : Machine 𝔸 S W)

variable {M}

variable {R R' : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X}

theorem BisimF.mono (hR : ∀ a b, R a b → R' a b) (h : M.BisimF R c c') : M.BisimF R' c c' :=
  BisimF.proof_mono hR h

theorem Bisim.unfold (h : M.Bisim c c') : M.BisimF M.Bisim c c' :=
  Bisim.proof_unfold h

theorem Bisim.fold (h : M.BisimF M.Bisim c c') : M.Bisim c c' :=
  ⟨fun c c' => M.BisimF M.Bisim c c', h, fun _ _ h => h.mono fun _ _ h => h.unfold⟩

/-- Coinduction. -/
theorem Bisim.coind (R : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop)
    (hstep : ∀ c c', R c c' → M.BisimF (fun a b => R a b ∨ M.Bisim a b) c c') (h : R c c') :
    M.Bisim c c' :=
  Bisim.proof_coind R hstep h

/-- `~` is symmetric. -/
theorem Bisim.symm (h : M.Bisim c c') : M.Bisim c' c :=
  Bisim.proof_symm h

/-! ## Reflexivity -/

/-- `~` is reflexive, on the trees with a finite support. -/
theorem Bisim.refl (hc : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) : M.Bisim c c :=
  Bisim.proof_refl hc

/-! ## Permutations -/

/-- `~` is equivariant. -/
theorem Bisim.smul (hE : M.Equivariant) (π : FinPerm 𝔸) (h : M.Bisim c c') :
    M.Bisim (π • c) (π • c') :=
  Bisim.proof_smul hE π h

/-! ## Coinduction up to names and permutations -/

/-- Coinduction up to names and permutations.  A relation is in `~` if two trees in it have finite
supports and their first segments agree at each state knowing *some* set of names, with ends
related by it or by `~`.  The relation need not be closed under permutations, and the set of
names need not support the trees: the names are forgotten by `RelNom.forget`. -/
theorem Bisim.coind_perm (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (R : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop)
    (hstep : ∀ c c', R c c' → (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) ∧
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c') ∧ ∀ h : W, ∃ D : Finset 𝔸,
        M.RelNom (fun _ e e' _ => EndBisim (fun a b => R a b ∨ M.Bisim a b) e e') D (Tree.cut c)
          (Tree.cut c') h)
    (h : R c c') : M.Bisim c c' :=
  Bisim.proof_coind_perm hE hI hW R hstep h

/-- `~` at every set of names that supports the two trees and the state is `~` at some set of
names: two trees with finite supports are related if and only if, at each state, their first
segments agree knowing some set of names, with ends related by `~`. -/
theorem bisim_iff_exists (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    M.Bisim c c' ↔ (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) ∧
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c') ∧ ∀ h : W, ∃ D : Finset 𝔸,
        M.RelNom (fun _ e e' _ => EndBisim M.Bisim e e') D (Tree.cut c) (Tree.cut c') h :=
  proof_bisim_iff_exists hE hI hW

/-! ## Transitivity -/

/-- `~` is transitive.  The middle tree has names of its own; the first segments are composed
knowing them, and they are forgotten. -/
theorem Bisim.trans (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (h₁ : M.Bisim c c') (h₂ : M.Bisim c' c'') : M.Bisim c c'' :=
  Bisim.proof_trans hE hI hW h₁ h₂

end Machine

end SSA
