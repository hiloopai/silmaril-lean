module

public import Silmaril.SSA.Refinement.UniformSwap.RankBound.Defs

/-!
# Reading the ordinal comparison at the terms of the premise

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}
variable {M : LTyR T.parts Γ m} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')} {h : CTm T Γ ξ m' (.lab m)}

namespace Proofs

theorem den_projected {γ : I.env Γ} {τ : I.lab m → I.lab m'} (map : ∀ x, h.den γ x = Tree.ret (τ x))
    (x : I.lab m) :
    (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ x =
      Tree.bind (t.den γ x) (Tree.rmap τ) := by
  rw [CTm.den_ssubst_lab]
  congr 1
  funext z
  cases z with
  | inl y => rfl
  | inr a =>
    change (h.ssubst (.snd .stoup)).den γ a = _
    rw [CTm.den_ssubst_lab, map, Tree.ret_bind]
    rfl

theorem noRankDrop_iff (pure : h.Pure) :
    NoRankDrop M (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') ↔
      ¬ BodyGap M t t' h := by
  constructor
  · rintro order ⟨γ, obs, τ, map, D, x, p, env, ⟨⟨O, mem⟩, part⟩, E, act, V, i, o, q, start, fit, gap⟩
    have cmp := order γ x (p, obs.set O) mem D env E V i o q start
    rw [den_projected map, CTm.den_ssubst_lab, map, Tree.ret_bind] at cmp
    obtain ⟨a, b, large, lt⟩ := Sys.MarkRank.gap_iff_rank.mp gap
    exact lt.not_ge (cmp fit a b large)
  · intro no γ x p mem D env E act V i o q start fit a b large
    by_contra fail
    have gap := Sys.MarkRank.gap_iff_rank.mpr ⟨a, b, large, lt_of_not_ge fail⟩
    obtain ⟨τ, map, _⟩ := pure.exists_map γ
    rw [den_projected map, CTm.den_ssubst_lab, map, Tree.ret_bind] at gap
    rw [den_projected map] at fit
    obtain ⟨O, ho⟩ := p.2.exists_set
    have entry : (x, p.1) ∈ postD M γ p.2 := ⟨O, by rw [ho]; exact mem⟩
    exact no ⟨γ, p.2, τ, map, D, x, p.1, env, ⟨entry, start.part⟩, E, act, V, i, o, q, start, fit, gap⟩

end Proofs

end SSA.Designated.Ref.UniformSwap
