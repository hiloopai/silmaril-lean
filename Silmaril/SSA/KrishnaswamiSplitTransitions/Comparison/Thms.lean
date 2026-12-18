module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Thms

/-! Silmaril’s comparison of Neel Krishnaswami’s S3 predicates at
`3d458426` and `f590ad4c`. See NOTICES/KrishnaswamiSSA. -/
public section
universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool
open _root_.SSA.SC.Pool (LibSt)
open Nom SepAlg
open _root_.SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

/-- A private thread table makes the predecessor’s stopped-copy condition vacuous. -/
theorem FwdAt.previous (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.V3d458426.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l :=
  { h.toFwdAtW with
    dirty := h.dirty
    dirtyTh := fun _ _ _ he hn => (hn (h.thPriv (FMap.mem_dom_of_eq_some he))).elim }

/-- At fixed states, distinct stand-ins and private thread keys are exactly the extra conditions. -/
theorem FwdAt.iff_previous :
    FwdAt M sem E own G Rs F τz d θ pre gh x r l ↔
    SSA.V3d458426.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ∧
      (pre.map Prod.fst).Nodup ∧ x.pool.th.dom ⊆ x.priv :=
  ⟨fun h => ⟨h.previous, h.preFst, h.thPriv⟩,
    fun ⟨h, hf, hp⟩ => ⟨{ h with preFst := hf, thPriv := hp }, h.dirty⟩⟩

/-- Keep the first mark, unmarked tail, endpoint and permutation witnesses. -/
theorem FwdMoveTo.previous {D : Finset 𝔸} {acc : Bool}
    (h : FwdMoveTo M sem E own G Rs F τz d θ D acc r l) :
    SSA.V3d458426.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ D acc r l := by
  obtain ⟨θ', pre', gh', x', s, l', hm, ht, ha, h'⟩ := h
  exact ⟨θ', pre', gh', x', s, l', hm, ht, ha, h'.previous⟩

end SSA.Vf590ad4c.SC.Pool
