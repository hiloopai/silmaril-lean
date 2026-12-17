module
import Silmaril.SSA.KrishnaswamiSplitS3.Thms

/-! Silmaril clients of Neel Krishnaswami’s f590ad4c S3 split. See NOTICES/KrishnaswamiSSA. -/
universe u
namespace SSA.Vf590ad4c.SC.Pool.Clients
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

theorem entryPrivate (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    {a : 𝔸} {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} (he : x.pool.th.val a = some (Q, e)) :
    a ∈ x.priv := h.thPriv (FMap.mem_dom_of_eq_some he)

/-- An own-table join outside the private names is impossible even before the flush. -/
theorem noForeignCopy (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (a : 𝔸) (hout : a ∉ x.priv) : x.pool.th.val a = none := by
  cases eq : x.pool.th.val a with
  | none => rfl
  | some e => exact (hout (h.thPriv (FMap.mem_dom_of_eq_some eq))).elim

/-- The same first move, mark, tail and final permutation witness the weak target. -/
theorem weakTarget {D : Finset 𝔸} {acc : Bool}
    (h : FwdMoveTo M sem E own G Rs F τz d θ D acc r l) :
    FwdMoveToW M sem E own G Rs F τz d θ D acc r l := by
  obtain ⟨θ', pre', gh', x', s, l', hm, ht, ha, h'⟩ := h
  exact ⟨θ', pre', gh', x', s, l', hm, ht, ha, h'.toFwdAtW⟩

/-- The reverse direction needs the general flush and forward hypotheses. -/
theorem moveIffWeak {D : Finset 𝔸} {acc : Bool}
    {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hFl : FwdFlushOk M sem E fz own G Rs F τz d Jr)
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc r l ↔
    FwdMoveToW M sem E own G Rs F τz d θ D acc r l :=
  ⟨weakTarget, fwdMoveTo_of_W hFl H⟩

end SSA.Vf590ad4c.SC.Pool.Clients
