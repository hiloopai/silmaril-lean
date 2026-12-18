module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Local.Thms
import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundA.Thms

/-! The private run tokens are preserved through Neel Krishnaswami's actual lazy moves. -/

public section

universe u

namespace SSA.Pool.StageOccupied.Proofs

open Nom SepAlg
open SSA.Vf590ad4c.SC.Pool (FwdAtW FwdAt FwdMoveTo)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {B N : Finset 𝔸}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

variable {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {lab : MvLbl 𝔸 W Fml Z}

omit [Infinite 𝔸] in
private theorem swapped (h : Inside (E := E) x) (w u : 𝔸) : Inside (E := E) (x.bind w u) := by
  let π := FinPerm.swap w u
  change π • x.env.pool.pool = FMap.empty ∧ x.env.free.map π.toEmbedding = ∅ ∧
    x.pool.tok.dom.map π.toEmbedding ⊆ x.priv.map π.toEmbedding
  rw [h.1, FMap.smul_empty, h.2.1, Finset.map_empty]
  exact ⟨rfl, rfl, Finset.map_subset_map.mpr h.2.2⟩

private theorem bound (h : Inside (E := E) x) (bd : LzBd x lab y) : Inside (E := E) y := by
  induction bd with
  | one => exact swapped h _ _
  | more _ _ _ _ ih => exact swapped ih _ _

omit [Nominal 𝔸 Y] in
private theorem outward {ρ ρ' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {t : MvLbl 𝔸 W Fml Y}
    (step : BStep M sem ρ s B N t ρ') (made : t.made = ∅) : ρ'.tok.dom ⊆ ρ.tok.dom := by
  cases step with
  | base | ret | node => exact Finset.Subset.refl _
  | stop | stopRest => exact Finset.erase_subset _ _
  | fork => exact ((Finset.singleton_ne_empty _) made).elim

private theorem work {x y : LzSt 𝔸 S W Fml Y (SSA.SC.Pool.Env.liberal M sem E F).Q}
    (h : Inside (E := E) x) (noTok : ∀ a v p o, lab = .cont a v p o → o = none)
    (st : SSA.Ve2a996fe.SC.Pool.LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs x B N lab y) :
    Inside (E := E) y := by
  cases st with
  | out _ step made _ _ _ => exact ⟨h.1, h.2.1, (outward step made).trans h.2.2⟩
  | own _ step _ _ _ _ _ _ =>
    exact ⟨h.1, h.2.1, (SSA.Ve4af7af9.SC.Pool.Step.tok_dom step).trans (Finset.union_subset_union_left h.2.2)⟩
  | resume _ _ _ _ _ =>
    have none := noTok _ _ _ _ rfl
    cases none
    exact ⟨h.1, h.2.1, (Finset.erase_subset _ _).trans h.2.2⟩

private theorem bsIdle {o o' : LibSt 𝔸 S W Fml Y E.Q} {t : MvLbl 𝔸 W Fml Y}
    (no : NoNode E) (idle : o.pool.pool = FMap.empty)
    (act : (SSA.SC.Pool.Env.liberal M sem E F).move o B N t acc o') :
    o'.pool.pool = FMap.empty ∧ o'.free = o.free ∧ t.made = ∅ := by
  rcases act with ⟨old, _⟩|⟨side, fr, _⟩
  · exact (noOld idle old).elim
  obtain ⟨_, _, _, _, _⟩ := o
  obtain ⟨_, _, _, _, _⟩ := o'
  cases side with
  | take => exact ⟨idle, fr, rfl⟩
  | env step _ _ _ =>
    refine ⟨idle, fr, ?_⟩
    cases t with
    | quiet | cont => rfl
    | node lab => exact (no _ _ _ _ _ _ step).elim

private theorem rest {x y : LzSt 𝔸 S W Fml Y (SSA.SC.Pool.Env.liberal M sem E F).Q}
    (no : NoNode E) (h : Inside (E := E) x)
    (noTok : ∀ a v p o, lab = .cont a v p o → o = none)
    (obs : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      (fun q => F q.env)).move x B N lab acc y) : Inside (E := E) y ∧ lab.made = ∅ := by
  rcases obs.1 with ⟨st, _, _⟩|⟨pub, _⟩|⟨t, rel, side, pool, _, priv, _⟩
  · exact ⟨work h noTok st, st.made_eq⟩
  · cases pub <;> exact ⟨⟨h.1, h.2.1, h.2.2⟩, rfl⟩
  · have tokens : y.pool.tok.dom ⊆ y.priv := by rw [pool, priv]; exact h.2.2
    obtain ⟨_, _, _, _, _, _, _, _⟩ := x
    obtain ⟨_, _, _, _, _, _, _, _⟩ := y
    cases side with
    | env act _ _ _ =>
      obtain ⟨idle, fr, made⟩ := bsIdle no h.1 act
      exact ⟨⟨idle, fr.trans h.2.1, tokens⟩, rel.made_noRes.trans made⟩
    | take act _ _ _ _ =>
      obtain ⟨idle, fr, _⟩ := bsIdle no h.1 act
      exact ⟨⟨idle, fr.trans h.2.1, tokens⟩, rel.made_noRes⟩

theorem carry (no : NoNode E) {u v : (Env.lazyOf M sem E G Rs F).Q}
    (start : Inner (M := M) (sem := sem) (G := G) (Rs := Rs) (F := F) u)
    (noTok : ∀ a y p o, lab = .cont a y p o → o = none)
    (edge : (Env.lazyOf M sem E G Rs F).move u B N lab acc v) :
    Inner (M := M) (sem := sem) (G := G) (Rs := Rs) (F := F) v ∧ lab.made = ∅ := by
  cases u <;> cases v
  · exact rest no start noTok edge
  · obtain ⟨mid, bd, act, _⟩ := edge
    exact rest no (bound start bd) noTok act
  · obtain ⟨rfl, _, _, rfl, _⟩ := edge
    exact ⟨start, rfl⟩
  · exact edge.elim

end SSA.Pool.StageOccupied.Proofs
