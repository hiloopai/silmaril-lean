module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTot.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.SafeTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) (tot : Prop) {Fml : Type} [Nominal 𝔸 Fml]
  (semR : RSem 𝔸 Mem Fml) (lvl : Fml → ℕ) {X : Type} [Nominal 𝔸 X]

variable {MR tot semR lvl}

variable {Q : RPostQT 𝔸 Mem Fml X} {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem RSafeDTF.mono {R R' : RSafeRelT 𝔸 S Mem Fml X}
    (hR : ∀ Q Sp D V c p m O, R Q Sp D V c p m O → R' Q Sp D V c p m O)
    (hF : RSafeDTF MR tot semR lvl R Q Sp D V c p m O) :
    RSafeDTF MR tot semR lvl R' Q Sp D V c p m O :=
  RSafeDTF.proof_mono hR hF

/-- The clauses for `ret x`. -/
theorem rSafeDTF_ret {R : RSafeRelT 𝔸 S Mem Fml X} {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (x, V, p) ∈ Q O D) :
    RSafeDTF MR tot semR lvl R Q Sp D V (Tree.ret x) p m O :=
  proof_rSafeDTF_ret hx hV hm

/-! ## The stages, and the least relation -/

theorem rSafeDTO_iff {α : Ordinal.{0}} : RSafeDTO MR tot semR lvl α Q Sp D V c p m O ↔
    ∃ β, β < α ∧ RSafeDTF MR tot semR lvl (RSafeDTO MR tot semR lvl β) Q Sp D V c p m O :=
  proof_rSafeDTO_iff

/-- A stage is in every later stage. -/
theorem RSafeDTO.mono_rank {α α' : Ordinal.{0}} (h : α ≤ α')
    (hs : RSafeDTO MR tot semR lvl α Q Sp D V c p m O) :
    RSafeDTO MR tot semR lvl α' Q Sp D V c p m O :=
  RSafeDTO.proof_mono_rank h hs

theorem RSafeDTot.unfold (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) :
    RSafeDTF MR tot semR lvl (RSafeDTot MR tot semR lvl) Q Sp D V c p m O := by
  obtain ⟨α, hα⟩ := hs
  obtain ⟨β, -, hF⟩ := rSafeDTO_iff.1 hα
  exact hF.mono fun _ _ _ _ _ _ _ _ h => ⟨β, h⟩

theorem RSafeDTot.supports (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) :
    Supports (↑D : Set 𝔸) c :=
  hs.unfold.sup

/-- The names known have the names of the view. -/
theorem RSafeDTot.supp_view (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) :
    supp (𝔸 := 𝔸) V ⊆ D :=
  hs.unfold.view

/-- A thread that is RA-safe after one unfolding is RA-safe.  The stages of all the threads that
the unfolding names are below one stage, because the threads are the elements of a type. -/
theorem RSafeDTot.fold (h : RSafeDTF MR tot semR lvl (RSafeDTot MR tot semR lvl) Q Sp D V c p m O) :
    RSafeDTot MR tot semR lvl Q Sp D V c p m O :=
  RSafeDTot.proof_fold h

/-- Induction on the least relation. -/
theorem RSafeDTot.induction {P : RSafeRelT 𝔸 S Mem Fml X}
    (hP : ∀ Q Sp D V c p m O, RSafeDTF MR tot semR lvl
      (fun Q Sp D V c p m O => RSafeDTot MR tot semR lvl Q Sp D V c p m O ∧ P Q Sp D V c p m O)
      Q Sp D V c p m O → P Q Sp D V c p m O)
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) : P Q Sp D V c p m O :=
  RSafeDTot.proof_induction hP hs

/-- `ret x` is RA-safe exactly if the names known support it and have the names of the view, and
the result, the view and the part are in the postcondition. -/
theorem rSafeDTot_ret_iff {x : X} :
    RSafeDTot MR tot semR lvl Q Sp D V (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p m O ↔
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧ (x, V, p) ∈ Q O D :=
  ⟨fun hs => ⟨hs.supports, hs.supp_view, hs.unfold.ret x rfl⟩,
    fun h => RSafeDTot.fold (rSafeDTF_ret h.1 h.2.1 h.2.2)⟩

end RAV

end SSA
