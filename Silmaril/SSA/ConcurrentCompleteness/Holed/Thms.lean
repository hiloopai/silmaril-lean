module

public import Silmaril.SSA.ConcurrentCompleteness.Holed.Defs
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Map
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Simulation
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Contexts
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Standard

/-!
# Closed equality for Neel Krishnaswami's inductive programs with holes

The comparison below uses the original `Pool.Fill.CtxEq`. A common marker is
an intermediate tree family, never an extra observation. See the [guide](../README.md).
-/

public section

namespace SSA.ConcurrentCompleteness

open Nom SepAlg Ref Pool
open scoped ProdAlg

universe u

section

variable {𝔸 Fml X : Type u} {S : ActSig.{u}} (f : Fml → Fml)

/-- Replacing allocation formulas anywhere in a tree preserves its erasure. -/
theorem forget_mapLocks (c : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree.forget (mapLocks f c) = Tree.forget c :=
  Proofs.forget_mapLocks f c

end

section

variable {𝔸 Fml W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {ty : HoleTy 𝔸 W Fml H}
  {X : Type u} [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- Additional known names are admissible with monotone, weaker postconditions. -/
theorem holed_weaken (h : Holed M sem ty Φ Q Sp D p) :
    ∀ {G Q' Sp'}, D ⊆ G → Monotone Q' → Monotone Sp' →
      (∀ E, Q E ⊆ Q' E) → (∀ E, Sp E ⊆ Sp' E) → Holed M sem ty Φ Q' Sp' G p :=
  Proofs.holed_weaken h

variable {f : Fml → Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}

/-- A change limited to unsatisfiable annotations preserves the original safety judgement
and all four open observations of a safe tree, even with nonempty stop postconditions. -/
theorem mapLocks_of_safe (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    (hi : ∀ R, (sem R).Nonempty → f R = R) (hc : M.SafeD sem Q Sp D c p) :
    M.SafeD sem Q Sp D (mapLocks f c) p ∧ EquivS M sem Sp D c (mapLocks f c) p :=
  ⟨Proofs.safe_mapLocks hf hi hc, Proofs.equiv_mapLocks hi hf hc⟩

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  {s : Finset 𝔸} {r m : Fill 𝔸 S Fml H}

include hW hM hE hI hsem

/-- Substitute a marker and restore the annotations. The marker needs only a support. -/
theorem holed_map (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    (hi : ∀ R, (sem R).Nonempty → f R = R)
    (hr : Fill.Has M sem ty s r) (hm : Fill.Supports s m)
    (he : ∀ k γ, mapLocks f (m k γ) = r k γ)
    (h : Holed M sem ty Φ Q Sp D p) (hs : s ⊆ D) :
    M.SafeD sem Q Sp D (mapLocks f (Φ m)) p ∧ EquivS M sem Sp D (Φ r) (mapLocks f (Φ m)) p :=
  Proofs.holed_map hW hM hE hI hsem hf hi hr hm he h hs

variable [Nonempty Fml] {sm : Finset 𝔸}

/-- Two valid restorations of a common marker agree in every original closed test.
The marker may mention extra names and need not satisfy the hole contract. -/
theorem ctxEq_of_marker {r' : Fill 𝔸 S Fml H} {f' : Fml → Fml}
    (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    (hf' : ∀ (π : FinPerm 𝔸) R, f' (π • R) = π • f' R)
    (hi : ∀ R, (sem R).Nonempty → f R = R) (hi' : ∀ R, (sem R).Nonempty → f' R = R)
    (hr : Fill.Has M sem ty s r) (hr' : Fill.Has M sem ty s r') (hm : Fill.Supports sm m)
    (he : ∀ k γ, mapLocks f (m k γ) = r k γ) (he' : ∀ k γ, mapLocks f' (m k γ) = r' k γ) :
    Fill.CtxEq M sem ty s r r' :=
  Proofs.ctxEq_of_marker hW hM hE hI hsem hf hf' hi hi' hr hr' hm he he'

end

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The pinned inductive programs with holes cannot tell any two levels apart. -/
theorem ctxEq (n m : ℕ) :
    Fill.CtxEq (Std.model 𝔸).Mt (Std.thr 𝔸).sem (regTy (label 𝔸 n m) (pre 𝔸)) ∅
      (regFill (region 𝔸 n)) (regFill (region 𝔸 m)) :=
  Proofs.ctxEq 𝔸 n m

end SSA.ConcurrentCompleteness
