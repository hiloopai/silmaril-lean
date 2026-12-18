module

public import Silmaril.SSA.StageAbsorption.Partition.Thms
public import Silmaril.SSA.StageLink.Apart.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Defs

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {o q : LibSt 𝔸 S W Fml Y E.Q} {D₀ D G K : Finset 𝔸} {p : Part 𝔸 W Fml}
  {t : 𝔸} {tk : Option Fml} {v ρ m : Cfg 𝔸 S W Fml Y}

namespace Proofs

variable {c : Tree (thrSigF 𝔸 Fml S).R Y} {π : FinPerm 𝔸}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

variable {Z : Type u} {σ : Cfg 𝔸 S W Fml Z} {r : Cfg 𝔸 S W Fml Y}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {g : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem round_ids {A : Env 𝔸 W Fml Y} {a : A.Q}
    (before : BRel sem A d (D, σ, (r, g, a)) (D₀, v, a)) :
    σ.pool.dom ∪ σ.out.dom ⊆ v.pool.dom := by
  obtain ⟨_, _, undo, read, join, _⟩ := before
  cases join with
  | mk sp _ _ _ _ =>
    rw [← undo.pool_dom, ← read.pool.dom_eq]
    exact sp.pool.dom_left

theorem apart
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d (D, σ, (r, g, o)) (D₀, v, o))
    (old : SSA.V6807f849.SC.Pool.LibJoinX M sem E G π (D₀, v, o) s m) :
    StageLink.Apart σ o := by
  have ids := round_ids before
  have mg := old.base.mg
  obtain ⟨_, fit⟩ := old.base.fitM
  have clear : Disjoint v.pool.dom o.pool.out.dom :=
    (fit.out.mono_left mg.pool.dom_left).mono_right mg.out.dom_right
  have priv : Disjoint v.pool.dom o.priv := old.privIds.symm.mono_left Finset.subset_union_left
  exact (Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨mg.pool.disjoint, clear⟩, priv⟩).mono_left ids

theorem regroup {U : Finset 𝔸}
    (h : LibJoinF M sem E G π (D₀, v, o) s m) (sp : Split v ρ (Cfg.one Tbl.nil t c p tk))
    (empty : ρ.out = FMap.empty) (read : BackLib id U ∅ D ρ o (E.part o.env) q)
    (ok : LibOk E G q) (bound : Supports (↑K : Set 𝔸) q)
    (fits : Fits sem (Cfg.one v.toTbl t c p tk) ((SSA.SC.Pool.Env.liberal M sem E F).part q))
    (past : D₀ ⊆ D) (sub : D₀ ⊆ K) :
    LibJoinF M sem E G π (K, Cfg.one v.toTbl t c p tk, q) s m := by
  let one := Cfg.one v.toTbl t c p tk
  obtain ⟨mg, mPool, mTok⟩ := merge sp empty h.base.base.mg read
  have priv : q.priv = o.priv := read.priv.trans (Finset.union_empty _)
  -- A support for the old merged *public* pool bounds the literal tree at t.
  -- The fresh stand-ins lie outside D, and old stand-ins avoid this support.
  obtain ⟨V, vd, vg, hv, -, -, dis⟩ := h.base.freeX
  have pub : Supports (↑V : Set 𝔸) one := (supports_split sp hv).2
  have clear : Disjoint V q.free :=
    (Finset.disjoint_union_right.mpr
      ⟨dis, Finset.sdiff_disjoint.symm.mono_left (vd.trans past)⟩).mono_right read.free.2.1
  obtain ⟨T, tp, te, tf⟩ := ok.conf
  obtain ⟨kp, -, ke, -⟩ := LibSt.supports_iff.mp bound
  let U' := V ∪ (K ∩ T)
  have pub' := pub.mono (Finset.coe_subset.mpr (show V ⊆ U' from Finset.subset_union_left))
  have subT : (↑(K ∩ T) : Set 𝔸) ⊆ ↑U' := Finset.coe_subset.mpr Finset.subset_union_right
  have pool' := (kp.inter tp).mono subT
  have env' := (ke.inter te).mono subT
  have free' : Disjoint U' q.free :=
    Finset.disjoint_union_left.mpr ⟨clear, tf.mono_left Finset.inter_subset_right⟩
  have ids : one.pool.dom ∪ one.out.dom ⊆ v.pool.dom ∪ v.out.dom :=
    Finset.union_subset_union sp.pool.dom_right sp.out.dom_right
  have privIds : Disjoint q.priv (one.pool.dom ∪ one.out.dom) :=
    priv.symm ▸ h.base.privIds.mono_right ids
  -- The token of a surviving child was never at t, nor the token of t
  -- at any surviving child. The previous liberal relation handles old IDs.
  have apart : Disjoint one.tok.dom (q.pool.pool.dom ∪ q.pool.out.dom) ∧
      Disjoint q.pool.tok.dom (one.pool.dom ∪ one.out.dom) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro a ha hi
      have clear := Finset.disjoint_left.mp h.tokApart.1 (sp.tok.dom_right ha)
      rw [read.out] at hi
      rcases Finset.mem_union.mp hi with run | out
      · rcases mPool.mem_dom.mp run with old | peer
        · exact clear (Finset.mem_union_left _ old)
        · exact FMap.not_mem_dom_iff.mpr (sp.tokR a (Finset.mem_union_left _ peer)) ha
      · exact clear (Finset.mem_union_right _ out)
    · apply Finset.disjoint_left.mpr
      intro a ha hi
      rcases mTok.mem_dom.mp ha with old | peer
      · exact Finset.disjoint_left.mp h.tokApart.2 old (ids hi)
      · exact FMap.not_mem_dom_iff.mpr (sp.tokL a hi) peer
  have env : s.2.2 = π • q.env := by rw [read.env]; exact h.base.base.env
  have fitM : Fits sem m (E.part q.env) := by rw [read.env]; exact h.base.base.fitM
  have old : Disjoint q.priv (one.lk.dom ∪ one.th.dom) := by rw [priv]; exact h.base.base.old.2
  refine
    { base := {
        base := {
          fixG := h.base.base.fixG
          mg := mg
          pool := h.base.base.pool
          env := env
          fitS := fits
          fitM := fitM
          libProd := ok.prod
          knownS := ⟨h.base.base.knownS.env.mono sub, pub.mono (Finset.coe_subset.mpr (vd.trans sub)), bound⟩
          knownT := h.base.base.knownT
          free := ⟨U', pub', pool', env', free'⟩
          old := ⟨ok.old.1, old⟩ }
        freeX := ⟨U', Finset.union_subset (vd.trans sub) Finset.inter_subset_left,
          vg.trans Finset.subset_union_left, pub', pool', env', free'⟩
        privIds := privIds }
      tokApart := apart
      loose := ?_ }
  intro w hw a P val no noEntry r hr
  change FitsAt sem m (E.part q.env) w at hw
  change a ∉ q.priv at no
  change SSA.SC.Pool.stripTok q.priv r = r
  rw [read.env] at hw
  rw [priv] at no ⊢
  exact h.loose w hw a P val no noEntry r hr

end Proofs
end SSA.Pool.StageAbsorption
