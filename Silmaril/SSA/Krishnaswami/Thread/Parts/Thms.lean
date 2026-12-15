module

public import Silmaril.SSA.Krishnaswami.Thread.Parts.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Parts

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Parts.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

section Forget

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X : Type u}

/-- A tree that is a node with its formulas forgotten is a node of the same kind. -/
theorem forget_eq_node {c : Tree (thrSigF 𝔸 Fml S).R X} {k : (thrSig 𝔸 S).Kind}
    {v' : (thrSig 𝔸 S).Arg k} {κ' : (thrSig 𝔸 S).Ret k → Tree (thrSig 𝔸 S).R X}
    (h : forget c = node (⟨k, v'⟩ : (thrSig 𝔸 S).Act) κ') :
    ∃ (v : (thrSigF 𝔸 Fml S).Arg k)
      (κ : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X),
      c = node (⟨k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧ thrSigF.forgetArg 𝔸 Fml S k v = v' ∧
        κ' = fun r => forget (κ r) :=
  proof_forget_eq_node h

end Forget

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

/-- Forgetting the formulas is equivariant. -/
theorem smul_forget (π : FinPerm 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) :
    π • (forget c : Tree (thrSig 𝔸 S).R X) = forget (π • c) :=
  proof_smul_forget π c

/-- A support of a tree supports it with its formulas forgotten. -/
theorem forget_supports {s : Set 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} (hs : Supports s c) :
    Supports s (forget c : Tree (thrSig 𝔸 S).R X) :=
  proof_forget_supports hs

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {Fml : Type u} [Nominal 𝔸 Fml] (sem : Fml → Set (Part 𝔸 W Fml))
  {X : Type u} [Nominal 𝔸 X]

variable {M sem}

section Basic

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeDF.mono {R R' : SafeRelD 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p, R Q Sp D c p → R' Q Sp D c p) (hF : M.SafeDF sem R Q Sp D c p) :
    M.SafeDF sem R' Q Sp D c p :=
  SafeDF.proof_mono hR hF

theorem SafeD.unfold (hs : M.SafeD sem Q Sp D c p) : M.SafeDF sem (M.SafeD sem) Q Sp D c p :=
  SafeD.proof_unfold hs

/-- A thread that is safe after one unfolding is safe. -/
theorem SafeD.fold (h : M.SafeDF sem (M.SafeD sem) Q Sp D c p) : M.SafeD sem Q Sp D c p :=
  ⟨fun Q Sp D c p => M.SafeDF sem (M.SafeD sem) Q Sp D c p, h,
    fun _ _ _ _ _ h => h.mono fun _ _ _ _ _ hs => hs.unfold⟩

theorem SafeD.supports (hs : M.SafeD sem Q Sp D c p) : Supports (↑D : Set 𝔸) c :=
  hs.unfold.sup

/-- A thread that knows more names is safe, for weaker postconditions. -/
theorem SafeD.weaken (hs : M.SafeD sem Q Sp D c p) (hD : D ⊆ D')
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) :
    M.SafeD sem Q' Sp' D' c p :=
  SafeD.proof_weaken hs hD hQ hSp

end Basic

/-! ## The split that is determined is one that the clauses of `Thread/Safe.lean` allow -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] in
/-- A support of an action supports its argument. -/
theorem supports_arg {S' : ActSig.{u}} [∀ k, Nominal 𝔸 (S'.Arg k)] {s : Set 𝔸} {k : S'.Kind}
    {v : S'.Arg k} (h : Supports s (⟨k, v⟩ : S'.Act)) : Supports s v :=
  proof_supports_arg h

/-- A tree that is safe with the split determined is safe with its formulas forgotten, outside the
total mode, at any level and with any lockset. -/
theorem SafeD.safeT {tot : Prop} (ht : ¬ tot) (lvl : Fml → ℕ)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hs : M.SafeD sem Q Sp D c p)
    (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeT tot sem lvl (fun _ D => Q D) (fun _ D => Sp D) D (Tree.forget c) p m O :=
  SafeD.proof_safeT ht lvl hs m O

end Machine

end SSA
