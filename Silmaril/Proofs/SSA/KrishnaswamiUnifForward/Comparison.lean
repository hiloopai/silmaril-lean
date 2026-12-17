module

public import Silmaril.SSA.KrishnaswamiUnifForward.Historical.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwdStart.Thms

/-! Independent Silmaril comparison of Neel Krishnaswami’s two entry obligations in
`lean/SSA/SC/Thread/PoolLazyFwd.lean` at 9a240ab8 and c314fd3e. His corrected
entry theorem is in `PoolLazyFwdStart.lean`. See NOTICES/KrishnaswamiSSA and
docs/ssa/ssa-v2/krishnaswami-unif-forward.md. -/

public section

universe u

namespace SSA.Vc314fd3e.SC.Pool.Comparison

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

-- Erasure only deletes names from the liberal state. Its previous supports still work.
private theorem eraseFree {D sn : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    (h : PreStart M sem E G Rs F D σ g o sn) :
    PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn := by
  obtain ⟨sub, perm, old, shown⟩ := h.seen
  obtain ⟨pool, prod, env, _, priv⟩ := LibSt.supports_iff.mp old
  have ho : Supports (↑sn : Set 𝔸) (LibSt.noFree o) :=
    LibSt.supports_iff.mpr ⟨pool, prod, env, Finset.empty_subset _, priv⟩
  have hx : Supports (↑D : Set 𝔸) (LzSt.start S Y g o sn) :=
    fun π fix => Sum.inl.inj (h.known.state π fix)
  obtain ⟨rest, product, _, wait, ids, list, seen, park⟩ := LzSt.supports_iff.mp hx
  have hz : Supports (↑D : Set 𝔸) (LzSt.start S Y g (LibSt.noFree o) sn) :=
    LzSt.supports_iff.mpr ⟨rest, product, ho.mono (Finset.coe_subset.mpr sub), wait, ids, list, seen, park⟩
  exact { h with
    known := ⟨h.known.env, h.known.pool, fun π fix => congrArg Sum.inl (hz π fix)⟩
    seen := ⟨sub, perm, ho, shown⟩
    conf := ⟨D, h.known.pool, Finset.disjoint_empty_right _⟩
    libConf := ⟨sn, pool, env, Finset.disjoint_empty_right _⟩
    tkFree := Finset.disjoint_empty_right _
    gFree := Finset.disjoint_empty_right _ }

/-- The corrected entry theorem also suffices for the original entry obligation. -/
theorem proof_originalStart (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (F : E.Q → Prop) (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) :
    SSA.V9a240ab8.SC.Pool.FwdStartOk M sem E own G Rs F τz d := by
  intro D σr σ g o sn pool tbl pre fit known
  have current := fwdStartOk E own G Rs F τz d D σr σ g o sn pool tbl (eraseFree pre)
    pre.known pre.libConf pre.tkFree pre.gFree fit known
  refine { current with
    phase := Or.inl ⟨g, sn, rfl, pre⟩
    heap := ?_ }
  -- On entry both antecedents reduce to joining the same displayed heap.
  intro h z join
  apply current.heap h z
  change Join h ((1 : FinPerm 𝔸) • g).1 z
  change Join h ((1 : FinPerm 𝔸) • g.1) z at join
  rw [one_smul] at join ⊢
  exact join

end

end SSA.Vc314fd3e.SC.Pool.Comparison
