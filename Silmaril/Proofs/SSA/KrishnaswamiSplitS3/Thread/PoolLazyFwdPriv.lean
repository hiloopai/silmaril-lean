module

public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdPriv.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

theorem FwdAtW.proof_lz_known {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    x.priv ⊆ l.1 ∧ x.pool.pool.dom ⊆ l.1 ∧ x.pool.lk.dom ⊆ l.1 := by
  have hK := hat.knownL
  rw [hat.st] at hK
  have hx : Supports (↑l.1 : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state
  obtain ⟨h1, -, -, -, h5, -⟩ := LzSt.supports_iff.1 hx
  have hc := Cfg.supports_iff.1 h1
  exact ⟨h5, FMap.dom_subset_of_supports hc.2.1,
    FMap.dom_subset_of_supports (Tbl.supports_iff.1 hc.1).1⟩

theorem FwdAtW.proof_priv_keys {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint (l.2.1.pool.dom ∪ l.2.1.out.dom ∪ l.2.1.lk.dom ∪ l.2.1.th.dom) x.priv := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, ho, hI⟩
  · have e : x.priv = ∅ := by rw [hx]; rfl
    rw [e]
    exact Finset.disjoint_empty_right _
  · have hlo : l.2.1.out = FMap.empty := by
      have hR := hat.round
      refine FMap.ext_val (funext fun a => ?_)
      rw [hR.out a, Cfg.smul_out, ho, FMap.smul_empty]
      rfl
    have h1 : Disjoint x.priv (l.2.1.lk.dom ∪ l.2.1.th.dom) := hI.privApart
    have h2 : Disjoint x.priv l.2.1.pool.dom := hI.privThr
    rw [hlo, FMap.dom_empty]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨h2.symm, Finset.disjoint_empty_left _⟩,
        (Finset.disjoint_union_right.1 h1).1.symm⟩, (Finset.disjoint_union_right.1 h1).2.symm⟩

end

end SSA.Vf590ad4c.SC.Pool
