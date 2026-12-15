module

public import Silmaril.SSA.Krishnaswami.Thread.Safe.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Safe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Safe.lean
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

section Basic

variable {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml}
  {D D' : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem SafeTF.mono {R R' : SafeRel 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p m O, R Q Sp D c p m O → R' Q Sp D c p m O)
    (hF : M.SafeTF tot sem lvl R Q Sp D c p m O) : M.SafeTF tot sem lvl R' Q Sp D c p m O :=
  SafeTF.proof_mono hR hF

/-- One unfolding, for a thread that knows more names. -/
theorem SafeTF.monoD {R : SafeRel 𝔸 S W Fml X} (hQ : MonoD Q) (hSp : MonoD Sp)
    (hF : M.SafeTF tot sem lvl R Q Sp D c p m O) (hD : D ⊆ D') :
    M.SafeTF tot sem lvl
      (fun Q Sp D' c p m O => MonoD Q ∧ MonoD Sp ∧ ∃ D, D ⊆ D' ∧ R Q Sp D c p m O)
      Q Sp D' c p m O :=
  SafeTF.proof_monoD hQ hSp hF hD

/-- The clauses for `ret x`. -/
theorem safeTF_ret {R : SafeRel 𝔸 S W Fml X} {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X)) (hm : (x, p) ∈ Q O D) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.ret x) p m O :=
  proof_safeTF_ret hx hm

/-- The clauses for `⊥`, outside the total mode. -/
theorem safeTF_bot {R : SafeRel 𝔸 S W Fml X} (ht : ¬ tot) :
    M.SafeTF tot sem lvl R Q Sp D (⊥ : Tree (thrSig 𝔸 S).R X) p m O :=
  proof_safeTF_bot ht

/-! ## The greatest relation -/

theorem SafeT.unfold (hs : M.SafeT tot sem lvl Q Sp D c p m O) :
    M.SafeTF tot sem lvl (M.SafeT tot sem lvl) Q Sp D c p m O :=
  SafeT.proof_unfold hs

theorem SafeT.supports (hs : M.SafeT tot sem lvl Q Sp D c p m O) : Supports (↑D : Set 𝔸) c :=
  hs.unfold.sup

/-- A thread that is safe after one unfolding is safe. -/
theorem SafeT.fold (h : M.SafeTF tot sem lvl (M.SafeT tot sem lvl) Q Sp D c p m O) :
    M.SafeT tot sem lvl Q Sp D c p m O :=
  ⟨fun Q Sp D c p m O => M.SafeTF tot sem lvl (M.SafeT tot sem lvl) Q Sp D c p m O, h,
    fun _ _ _ _ _ _ _ h => h.mono fun _ _ _ _ _ _ _ hs => hs.unfold⟩

/-- `ret x` is safe with a part of the postcondition. -/
theorem safeT_ret {x : X} (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X))
    (hm : (x, p) ∈ Q O D) : M.SafeT tot sem lvl Q Sp D (Tree.ret x) p m O :=
  SafeT.fold (safeTF_ret hx hm)

/-- `⊥` is safe, outside the total mode. -/
theorem safeT_bot (ht : ¬ tot) (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D : Finset 𝔸)
    (p : Part 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeT tot sem lvl Q Sp D (⊥ : Tree (thrSig 𝔸 S).R X) p m O :=
  SafeT.fold (safeTF_bot ht)

/-- A thread that knows more names is safe. -/
theorem SafeT.mono (hQ : MonoD Q) (hSp : MonoD Sp) (hs : M.SafeT tot sem lvl Q Sp D c p m O)
    (hD : D ⊆ D') : M.SafeT tot sem lvl Q Sp D' c p m O :=
  SafeT.proof_mono hQ hSp hs hD

/-! ## The stages, and the least relation -/

theorem safeTO_iff {α : Ordinal.{u}} : M.SafeTO tot sem lvl α Q Sp D c p m O ↔
    ∃ β, β < α ∧ M.SafeTF tot sem lvl (M.SafeTO tot sem lvl β) Q Sp D c p m O :=
  proof_safeTO_iff

/-- A stage is in every later stage. -/
theorem SafeTO.mono_rank {α α' : Ordinal.{u}} (h : α ≤ α')
    (hs : M.SafeTO tot sem lvl α Q Sp D c p m O) : M.SafeTO tot sem lvl α' Q Sp D c p m O :=
  SafeTO.proof_mono_rank h hs

theorem SafeTO.supports {α : Ordinal.{u}} (hs : M.SafeTO tot sem lvl α Q Sp D c p m O) :
    Supports (↑D : Set 𝔸) c := by
  obtain ⟨β, -, hF⟩ := safeTO_iff.1 hs
  exact hF.sup

/-- A thread that knows more names is safe, at the same stage. -/
theorem SafeTO.mono {α : Ordinal.{u}} (hQ : MonoD Q) (hSp : MonoD Sp)
    (hs : M.SafeTO tot sem lvl α Q Sp D c p m O) (hD : D ⊆ D') :
    M.SafeTO tot sem lvl α Q Sp D' c p m O :=
  SafeTO.proof_mono hQ hSp hs hD

theorem SafeTot.unfold (hs : M.SafeTot tot sem lvl Q Sp D c p m O) :
    M.SafeTF tot sem lvl (M.SafeTot tot sem lvl) Q Sp D c p m O := by
  obtain ⟨α, hα⟩ := hs
  obtain ⟨β, -, hF⟩ := safeTO_iff.1 hα
  exact hF.mono fun _ _ _ _ _ _ _ h => ⟨β, h⟩

theorem SafeTot.supports (hs : M.SafeTot tot sem lvl Q Sp D c p m O) : Supports (↑D : Set 𝔸) c :=
  hs.unfold.sup

/-- A thread that is safe after one unfolding is safe.  The stages of all the threads that the
unfolding names are below one stage, because the threads are the elements of a type. -/
theorem SafeTot.fold (h : M.SafeTF tot sem lvl (M.SafeTot tot sem lvl) Q Sp D c p m O) :
    M.SafeTot tot sem lvl Q Sp D c p m O :=
  SafeTot.proof_fold h

/-- Induction on the least relation. -/
theorem SafeTot.induction {P : SafeRel 𝔸 S W Fml X}
    (hP : ∀ Q Sp D c p m O, M.SafeTF tot sem lvl
      (fun Q Sp D c p m O => M.SafeTot tot sem lvl Q Sp D c p m O ∧ P Q Sp D c p m O)
      Q Sp D c p m O → P Q Sp D c p m O)
    (hs : M.SafeTot tot sem lvl Q Sp D c p m O) : P Q Sp D c p m O :=
  SafeTot.proof_induction hP hs

/-- `ret x` is safe with a part of the postcondition. -/
theorem safeTot_ret {x : X} (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X))
    (hm : (x, p) ∈ Q O D) : M.SafeTot tot sem lvl Q Sp D (Tree.ret x) p m O :=
  SafeTot.fold (safeTF_ret hx hm)

/-- A thread that knows more names is safe. -/
theorem SafeTot.mono (hQ : MonoD Q) (hSp : MonoD Sp) (hs : M.SafeTot tot sem lvl Q Sp D c p m O)
    (hD : D ⊆ D') : M.SafeTot tot sem lvl Q Sp D' c p m O := by
  obtain ⟨α, hα⟩ := hs
  exact ⟨α, hα.mono hQ hSp hD⟩

/-- A thread that is safe with no infinite run is safe. -/
theorem SafeTot.safeT (hs : M.SafeTot tot sem lvl Q Sp D c p m O) :
    M.SafeT tot sem lvl Q Sp D c p m O :=
  ⟨M.SafeTot tot sem lvl, hs, fun _ _ _ _ _ _ _ h => h.unfold⟩

/-! ## Families -/

/-- The greatest relation is a family with one member. -/
theorem stages_safeT :
    M.Stages tot sem lvl (fun _ : PUnit.{1} => M.SafeT (X := X) tot sem lvl) (fun _ _ => True) where
  unfold _ _ _ _ _ _ _ _ h := ⟨PUnit.unit, trivial, h.unfold⟩
  mono _ _ _ _ _ _ _ _ _ hQ hSp h hD := h.mono hQ hSp hD

/-- The stages of the least relation are a family over the ordinals. -/
theorem stages_safeTO :
    M.Stages tot sem lvl (fun α : Ordinal.{u} => M.SafeTO (X := X) tot sem lvl α) (· < ·) where
  unfold _ _ _ _ _ _ _ _ h := safeTO_iff.1 h
  mono _ _ _ _ _ _ _ _ _ hQ hSp h hD := h.mono hQ hSp hD

end Basic

end Machine

end SSA
