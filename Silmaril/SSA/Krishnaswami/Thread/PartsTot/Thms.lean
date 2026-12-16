module

public import Silmaril.SSA.Krishnaswami.Thread.PartsTot.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PartsTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PartsTot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) (tot : Prop) {Fml : Type u} [Nominal 𝔸 Fml] (sem : Fml → Set (Part 𝔸 W Fml))
  (lvl : Fml → ℕ) {X : Type u} [Nominal 𝔸 X]

variable {M tot sem lvl}

variable {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem SafeDTF.mono {R R' : SafeRelDT 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p m O, R Q Sp D c p m O → R' Q Sp D c p m O)
    (hF : M.SafeDTF tot sem lvl R Q Sp D c p m O) : M.SafeDTF tot sem lvl R' Q Sp D c p m O :=
  SafeDTF.proof_mono hR hF

/-- The clauses for `ret x`. -/
theorem safeDTF_ret {R : SafeRelDT 𝔸 S W Fml X} {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hm : (x, p) ∈ Q O D) : M.SafeDTF tot sem lvl R Q Sp D (Tree.ret x) p m O :=
  proof_safeDTF_ret hx hm

/-- The clauses for `⊥`, outside the total mode. -/
theorem safeDTF_bot {R : SafeRelDT 𝔸 S W Fml X} (ht : ¬ tot) :
    M.SafeDTF tot sem lvl R Q Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p m O :=
  proof_safeDTF_bot ht

/-! ## The stages, and the least relation -/

theorem safeDTO_iff {α : Ordinal.{u}} : M.SafeDTO tot sem lvl α Q Sp D c p m O ↔
    ∃ β, β < α ∧ M.SafeDTF tot sem lvl (M.SafeDTO tot sem lvl β) Q Sp D c p m O :=
  proof_safeDTO_iff

/-- A stage is in every later stage. -/
theorem SafeDTO.mono_rank {α α' : Ordinal.{u}} (h : α ≤ α')
    (hs : M.SafeDTO tot sem lvl α Q Sp D c p m O) : M.SafeDTO tot sem lvl α' Q Sp D c p m O :=
  SafeDTO.proof_mono_rank h hs

theorem SafeDTot.unfold (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) :
    M.SafeDTF tot sem lvl (M.SafeDTot tot sem lvl) Q Sp D c p m O := by
  obtain ⟨α, hα⟩ := hs
  obtain ⟨β, -, hF⟩ := safeDTO_iff.1 hα
  exact hF.mono fun _ _ _ _ _ _ _ h => ⟨β, h⟩

theorem SafeDTot.supports (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) :
    Supports (↑D : Set 𝔸) c :=
  hs.unfold.sup

/-- A thread that is safe after one unfolding is safe.  The stages of all the threads that the
unfolding names are below one stage, because the threads are the elements of a type. -/
theorem SafeDTot.fold (h : M.SafeDTF tot sem lvl (M.SafeDTot tot sem lvl) Q Sp D c p m O) :
    M.SafeDTot tot sem lvl Q Sp D c p m O :=
  SafeDTot.proof_fold h

/-- Induction on the least relation. -/
theorem SafeDTot.induction {P : SafeRelDT 𝔸 S W Fml X}
    (hP : ∀ Q Sp D c p m O, M.SafeDTF tot sem lvl
      (fun Q Sp D c p m O => M.SafeDTot tot sem lvl Q Sp D c p m O ∧ P Q Sp D c p m O)
      Q Sp D c p m O → P Q Sp D c p m O)
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) : P Q Sp D c p m O :=
  SafeDTot.proof_induction hP hs

/-- `ret x` is safe with a part of the postcondition. -/
theorem safeDTot_ret {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hm : (x, p) ∈ Q O D) : M.SafeDTot tot sem lvl Q Sp D (Tree.ret x) p m O :=
  SafeDTot.fold (safeDTF_ret hx hm)

end Machine

end SSA
