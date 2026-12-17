module

import Silmaril.SSA.KrishnaswamiForwardGuard.Comparison.Thms

/-! Version and freshness clients for Neel Krishnaswami's SC forward
continuation theorem. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V77bedd6d.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc44d1a9d.SC.Pool (FwdMoveThrOk)
open _root_.SSA.V710257e1.SC.Pool (bdPerm)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml Y Z Zr : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

/-- Start with a base law from the preceding edition and use the
proved continuation case. The two base obligations have distinct types. -/
theorem withEarlierBase
    (base : SSA.Vc44d1a9d.SC.Pool.FwdMoveEnvOk M sem E fz own G Rs F τz d Jr)
    (rest : FwdMoveThrOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveOk M sem E fz own G Rs F τz d Jr := by
  have guarded := Comparison.restrictBase base
  fail_if_success have _ : SSA.Vc44d1a9d.SC.Pool.FwdMoveEnvOk M sem E fz own G Rs F τz d Jr := guarded
  exact Comparison.move_of_env_thr guarded rest

/-- A single involution replaces two names by distinct names outside
the reserved set, even when one input name is already reserved. -/
theorem twoFresh : ∃ π : FinPerm Nat,
    π 1 ∉ ({0, 1, 2} : Finset Nat) ∧ π 2 ∉ ({0, 1, 2} : Finset Nat) ∧
    π 1 ≠ π 2 ∧ π * π = 1 := by
  obtain ⟨L, cover, _, avoid, _, send, sq⟩ :=
    SSA.V4e6bef02.SC.Pool.exists_fresh_pairs ({1, 2} : Finset Nat) {0, 1}
  have fresh (a : Nat) (ha : a ∈ ({1, 2} : Finset Nat)) : bdPerm L a ∉ ({0, 1, 2} : Finset Nat) := by
    rw [← cover, List.mem_toFinset, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    rw [send b hb]
    intro h
    have hit := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) hb)
    exact Finset.disjoint_left.mp avoid hit (by simpa using h)
  exact ⟨bdPerm L, fresh 1 (by decide), fresh 2 (by decide),
    fun eq => (by decide : 1 ≠ (2 : Nat)) ((bdPerm L).toPerm.injective eq), sq⟩

end SSA.V77bedd6d.SC.Pool.Clients
