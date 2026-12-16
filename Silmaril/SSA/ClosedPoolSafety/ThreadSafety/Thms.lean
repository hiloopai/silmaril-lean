module

public import Silmaril.SSA.ClosedPoolSafety.ThreadSafety.Defs
import Silmaril.Proofs.SSA.ClosedPoolSafety.ThreadSafety.Embedding
import Silmaril.Proofs.SSA.ClosedPoolSafety.ThreadSafety.Names
import Silmaril.Proofs.SSA.ClosedPoolSafety.ThreadSafety.Lock

/-!
# Thread safety in Neel Krishnaswami's concurrent SSA

K3(f) for arbitrary base trees in total mode, and K3(h,i) before a
proof chooses the formulas. Forgetting on erased trees must account for
the support of the hidden formulas. See `bareLock_counterexample`.
-/

public section

universe u

namespace SSA.ClosedPoolSafety

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

/-- Local actions lift nonblocking on the owned part to compatible frames. -/
theorem mustNb_of_local {D : Finset 𝔸} {c : Tree S.R X} {h : W} (hL : Acts M.LocalAct c)
    (hf : ¬ M.Faults c h) (hb : ¬ M.Blocked c h) : mustNb M X D c h :=
  Proofs.mustNb_of_local hL hf hb

/-- K3(f) with persistent actions and nonblocking at every obstruction test. -/
theorem embed_total (hW : NomSepAlg.W1 𝔸 W)
    {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {h : W} {c : Tree S.R X}
    (hP : Acts M.PersAct c) (hs : M.Safe {emp} D c h Q) (hn : mustNb M X D c h) (hd : ¬ M.Diverges c h)
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeDTot True sem lvl (fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'})
      Sp D (Tree.thrF c) (h, τ) m O :=
  Proofs.embed_total hW hP hs hn hd τ Sp m O

/-- K3(f) for a total triple of local actions. The tokens and lockset are unchanged. -/
theorem triple_embed_total (hW : NomSepAlg.W1 𝔸 W)
    {P : Set W} {Q : Set (X × W)} {D : Finset 𝔸} {h : W} {c : Tree S.R X}
    (hL : Acts M.LocalAct c) (ht : M.TripleTotal c P Q) (hh : h ∈ P)
    (hc : Supports (↑D : Set 𝔸) c) (hq : Supports (↑D : Set 𝔸) Q)
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeTot True sem lvl (fun O' _ => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q})
      Sp D (Tree.thr c) (h, τ) m O :=
  Proofs.triple_embed_total hW hL ht hh hc hq τ Sp m O

/-- Knowing one name suffices even for the least relation. With none, even the greatest
relation fails. This works in every machine. -/
theorem bareLock_counterexample (M : Machine 𝔸 S W) (tot : Prop) (a : 𝔸) :
    Supports (∅ : Set 𝔸) (bareLock 𝔸 S) ∧
    M.SafeTot tot nameSem (fun _ => 0) (fun _ _ => Set.univ) (fun _ _ => ∅)
      {a} (bareLock 𝔸 S) emp ⊤ ∅ ∧
    ∀ Q Sp, ¬ M.SafeT tot nameSem (fun _ => 0) Q Sp ∅ (bareLock 𝔸 S) emp ⊤ ∅ :=
  Proofs.bareLock_counterexample M tot a

variable {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
  {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

/-- K3(g) changes both the fixed point and the mode flag. -/
theorem total_to_partial (hs : M.SafeTot True sem lvl Q Sp D c p m O) :
    M.SafeT False sem lvl Q Sp D c p m O :=
  Proofs.total_to_partial hs

variable (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ)

include hE hsem hlvl

/-- K3(h) for the greatest safety relation, including formula choice. -/
theorem partial_smul (π : FinPerm 𝔸)
    (hQ : ∀ O D₁ y, y ∈ Q O D₁ → π • y ∈ Q' O (D₁.map π.toEmbedding))
    (hSp : ∀ O D₁ y, y ∈ Sp O D₁ → π • y ∈ Sp' O (D₁.map π.toEmbedding))
    (hs : M.SafeT tot sem lvl Q Sp D c p m O) :
    M.SafeT tot sem lvl Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O :=
  Proofs.partial_smul hE hsem hlvl π hQ hSp hs

/-- K3(i) for the greatest relation when no formula needs a discarded name. -/
theorem partial_forget_names (hW : NomSepAlg.W1 𝔸 W)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {s : Finset 𝔸} (hf : ∀ φ : Fml, supp φ ∩ s ⊆ D)
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeT tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) (D ∪ s) c p m O) :
    M.SafeT tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  Proofs.partial_forget_names hE hsem hlvl hW hf hQ hS hc hp hs

/-- K3(h) for the least safety relation, including formula choice. -/
theorem total_smul (π : FinPerm 𝔸)
    (hQ : ∀ O D₁ y, y ∈ Q O D₁ → π • y ∈ Q' O (D₁.map π.toEmbedding))
    (hSp : ∀ O D₁ y, y ∈ Sp O D₁ → π • y ∈ Sp' O (D₁.map π.toEmbedding))
    (hs : M.SafeTot tot sem lvl Q Sp D c p m O) :
    M.SafeTot tot sem lvl Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O :=
  Proofs.total_smul hE hsem hlvl π hQ hSp hs

/-- K3(i) for the least relation when no formula needs a discarded name. -/
theorem total_forget_names (hW : NomSepAlg.W1 𝔸 W)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {s : Finset 𝔸} (hf : ∀ φ : Fml, supp φ ∩ s ⊆ D)
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeTot tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) (D ∪ s) c p m O) :
    M.SafeTot tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  Proofs.total_forget_names hE hsem hlvl hW hf hQ hS hc hp hs

/-- Names at both exits without a restriction on the formula type. -/
theorem partial_names (hW : NomSepAlg.W1 𝔸 W)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hp : supp p ⊆ D)
    (hs : M.SafeT tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) D c p m O) :
    M.SafeT tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  partial_forget_names hE hsem hlvl hW (s := ∅) (by simp) hQ hS hs.supports hp
    (by rwa [Finset.union_empty])

/-- Names at both exits without a restriction on the formula type. -/
theorem total_names (hW : NomSepAlg.W1 𝔸 W)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hp : supp p ⊆ D)
    (hs : M.SafeTot tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) D c p m O) :
    M.SafeTot tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  total_forget_names hE hsem hlvl hW (s := ∅) (by simp) hQ hS hs.supports hp
    (by rwa [Finset.union_empty])

end SSA.ClosedPoolSafety
