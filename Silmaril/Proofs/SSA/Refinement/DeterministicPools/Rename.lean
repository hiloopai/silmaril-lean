module

public import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Output

/-!
# Replaying a move with a different set of known names

For **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§4.5(ii). The replay uses the released simulations for more and fewer
known names. Only the pool and observer have to agree up to renaming.
-/

public section

namespace SSA.Refinement.DeterministicPools.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

/-- The same data up to a permutation fixing the names of the start. -/
@[expose] def Renamed {A Y : Type u} [MulAction (FinPerm A) Y] (D : Finset A) (x y : Y) : Prop :=
  ∃ π : FinPerm A, (∀ a ∈ D, π a = a) ∧ π • x = y

namespace Renamed

variable {Y : Type u} [MulAction (FinPerm A) Y] {x y z : Y}

omit [DecidableEq A] [Infinite A] in
theorem refl (x : Y) : Renamed D x x := ⟨1, fun _ _ => rfl, one_smul _ _⟩

omit [DecidableEq A] [Infinite A] in
theorem symm (xy : Renamed D x y) : Renamed D y x := by
  obtain ⟨π, h, rfl⟩ := xy
  exact ⟨π⁻¹, fun a ha => FinPerm.inv_apply_of_fixes (h a ha), inv_smul_smul _ _⟩

omit [DecidableEq A] [Infinite A] in
theorem trans (xy : Renamed D x y) (yz : Renamed D y z) : Renamed D x z := by
  obtain ⟨π, h, rfl⟩ := xy
  obtain ⟨ρ, k, rfl⟩ := yz
  exact ⟨ρ * π, fun a ha => by rw [FinPerm.mul_apply, h a ha, k a ha], mul_smul ..⟩

include hW hE hsem in
theorem move {u v w : State S E} {m : Bool} (he : E.Named D)
    (sub : D ⊆ u.1) (known : Known E u.1 u.2.1 u.2.2) (rel : Renamed D u.2 v.2)
    (mv : (sys M sem E).move u m w) :
    ∃ m' w', (sys M sem E).move v m' w' ∧ (m = true → m' = true) ∧ Renamed D w.2 w'.2 := by
  obtain ⟨π, fix, eq⟩ := rel
  let v' := (u.1.map π.toEmbedding ∪ v.1, π • u.2.1, π • u.2.2)
  have more : MoreRel E D v.1 u v' := ⟨sub, known, π, fix, rfl⟩
  obtain ⟨_, w₁, mv₁, mark₁, _, _, ρ, fixed, end₁⟩ :=
    (more_sim hW hE hsem he _).move _ _ _ _ more mv
  obtain ⟨_, w₂, mv₂, mark₂, _, end₂⟩ :=
    fewer_sim.move v' v _ w₁ ⟨Finset.subset_union_right, eq.symm⟩ mv₁
  exact ⟨_, w₂, mv₂, fun h => mark₂ (mark₁ h), ρ, fixed, by rw [end₂, end₁]; rfl⟩

include hsem in
theorem fits {u v : Cfg A S W F X × E.Q} (he : E.Named D) (rel : Renamed D u v)
    (fit : Fits sem u.1 (E.part u.2)) : Fits sem v.1 (E.part v.2) := by
  obtain ⟨π, fix, rfl⟩ := rel
  obtain ⟨_, hf⟩ := fit
  change Fits sem (π • u.1) (E.part (π • u.2))
  rw [he.part π fix]
  exact ⟨_, hf.smul hsem π⟩

end Renamed

abbrev box (S : ActSig.{u}) (U : Tbl A W F) (t : A) (p : Part A W F) (o : Option F) (y : X × W) :=
  Cfg.oneRet (S := S) U t y.1 (y.2, p.2) o

theorem box_smul {U : Tbl A W F} {π : FinPerm A} (start : Start E D T t p o q)
    (fix : ∀ a ∈ D, π a = a) (tbl : π • U = U) (y : X × W) :
    π • box S U t p o y = box S U t p o (π • y) := by
  have part := congrArg Prod.snd (supports_iff_supp.mpr start.part π fix)
  have tok := supports_tokOne (Finset.mem_coe.mpr start.id)
    (fun Q hQ => supports_iff_supp.mpr (start.tok Q hQ)) π fix
  change (⟨π • U, π • FMap.empty, π • tokOne t o, π • FMap.single t (y.1, (y.2, p.2)),
    π • SepAlg.emp⟩ : Cfg A S W F X) = _
  rw [tbl, FMap.smul_empty, tok, FMap.smul_single, fix t start.id, NomSepAlg.smul_emp]
  change Cfg.oneRet U t (π • y.1) (π • y.2, (π • p).2) o = _
  rw [part]
  rfl

theorem Output.renamed {B G : Finset A} {U : Tbl A W F} {r : E.Q} {y z : X × W}
    (out : Output M b p.1 D U E r B G y) (start : Start E D T t p o q)
    {π : FinPerm A} (fix : ∀ a ∈ G, π a = a) (eq : π • y = z) :
    Renamed D (box S U t p o y, r) (box S U t p o z, r) := by
  have fixed := fun a ha => fix a (out.sub ha)
  exact ⟨π, fixed, Prod.ext ((box_smul start fixed (out.tbl π fix) y).trans (congrArg _ eq))
    (out.state π fix)⟩

theorem box_known {K : Finset A} {U : Tbl A W F} {r : E.Q} (start : Start E D T t p o q)
    (sub : D ⊆ K) (tbl : Supports (↑K : Set A) U) (state : Supports (↑K : Set A) r) (z : X × W) :
    Known E (K ∪ supp z) (box S U t p o z) r := by
  refine ⟨start.env.mono (sub.trans Finset.subset_union_left), ?_, state.mono Finset.subset_union_left⟩
  intro π fix
  have fixed := fun a (ha : a ∈ K) => fix a (Finset.mem_union_left _ ha)
  rw [box_smul start (fun a ha => fixed a (sub ha)) (tbl π fixed),
    supports_iff_supp.mpr (Finset.subset_union_right : supp z ⊆ K ∪ supp z) π fix]

end SSA.Refinement.DeterministicPools.Proofs
