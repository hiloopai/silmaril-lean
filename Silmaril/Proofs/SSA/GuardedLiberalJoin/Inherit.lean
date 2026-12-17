module

public import Silmaril.SSA.GuardedLiberalJoin.Defs
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Carry
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Orphans
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Guard

/-! Transfer the constructed move to the renamed target and rebuild the relation.
Independent Silmaril extension of Neel Krishnaswami's ssa-v2, refinement §4.15.
See NOTICES/KrishnaswamiSSA and tests/ssa/guarded-liberal-join/README.md. -/

public section

universe u

namespace SSA.GuardedLiberalJoin.Proofs

open Pool Nom SepAlg
open V6807f849.SC.Pool
open SC.Pool (stripTok LibSt)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

section

variable {E : Pool.Env 𝔸 W Fml X} {acc : Bool}

private theorem beside_after {ρ ρ' : Cfg 𝔸 S W Fml X} {Y Y' : Part 𝔸 W Fml}
    {B N : Finset 𝔸} {q q' : E.Q} {l : MvLbl 𝔸 W Fml X}
    (bs : BsEnv sem E (ρ, Y, q) B N l acc (ρ', Y', q')) :
    BigJoin (ρ'.part (E.part q')) ρ'.slots Y' ∧ ρ'.toTbl = ρ.toTbl ∧ slotIds ρ' ⊆ slotIds ρ := by
  cases bs with
  | env _ _ _ post => exact ⟨post, rfl, subset_rfl⟩
  | take _ ho hr hj post => exact ⟨post, rfl, move_ids (.cont ho hr hj : Move sem _ _ _ _ _)⟩

end

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {G : Finset 𝔸} {π : FinPerm 𝔸} {v v' : Source S E} {u : Target S E} {m : Cfg 𝔸 S W Fml X}
  {acc : Bool}
variable {good : Fml → Prop}

theorem inherited_move (F : E.Q → Prop) (h : Inherited sem E v acc v') :
    (sys M sem (SC.Pool.Env.liberal M sem E F)).move v acc v' := by
  cases h with
  | mk fit bs mv post fresh => exact .mk fit (.inr bs) mv post fresh

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem outer_after {ρ ρ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (mv : Move sem ρ g l ρ' g') :
    ρ'.pool.dom ∪ ρ'.out.dom ⊆ ρ.pool.dom ∪ ρ.out.dom ∧
      ρ'.lk.dom ∪ ρ'.th.dom ⊆ ρ.lk.dom ∪ ρ.th.dom ∪ l.made := by
  cases mv with
  | quiet => exact ⟨subset_rfl, Finset.subset_union_left⟩
  | cont => exact ⟨Finset.union_subset_union subset_rfl (Finset.erase_subset _ _), Finset.subset_union_left⟩
  | node act _ =>
    refine ⟨subset_rfl, ?_⟩
    cases act with
    | gone => exact Finset.subset_union_left
    | node _ a | fork _ _ a _ | stop _ _ _ _ _ a => exact TAct.dom_sub a

theorem inherited
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G good π v u m)
    (safe : ∀ Q, good Q → ReflectsEmpty sem v.2.2.priv Q)
    (empty : ∀ a Q, a ∉ v.2.2.priv → RunningEmpty sem v.2.1.toTbl a Q → good Q)
    (hs : Inherited sem E v acc v') :
    ∃ π' u' m', (sys M sem E).move u acc u' ∧ Guarded M sem E G good π' v' u' m' := by
  have j := h.rel.base
  have known := j.knownS.move (inherited_move (fun _ => False) hs)
  obtain ⟨U, um, uq⟩ := u
  have e : um = π • m := j.pool
  have eq : uq = π • v.2.2.env := j.env
  subst um uq
  cases hs with
  | @mk D ρ ρ' o o' B N l z fit per mv post fresh =>
    obtain ⟨bs, free, priv⟩ := per
    obtain ⟨s, sD, Gs, sρ, so, sq, sf⟩ := h.rel.freeX
    have split := LibMg.spl j.mg j.old
    have ko := SC.Pool.LibSt.supports_iff.mp j.knownS.state
    have BD : Disjoint B D := fresh.mono_right Finset.subset_union_left
    have GD : G ⊆ D := Gs.trans sD
    have mD := split.supports j.knownS.pool ko.1
    obtain ⟨w, hw⟩ := j.fitM
    have wD := Cfg.supports_prod mD (supports_iff_supp.mpr (hN.supp_part GD ko.2.2.1)) hw.prod
    have made := (BD.mono_left (BsEnv.fresh hN bs)).mono_right
      (Finset.union_subset ko.2.2.2.2 (part_tok_dom wD))
    change Move sem ρ (stripTok o.priv o.prod) l ρ' (stripTok o'.priv o'.prod) at mv
    change Fits sem ρ' (stripTok o'.priv o'.prod) at post
    obtain ⟨m', lab, perm, act, fm, mix⟩ := carry bs (priv ▸ mv) (priv ▸ post)
      (LibMg.mgRel j.mg) split h.apart j.libProd hw j.old.2 made
      (fun _ Q hp hor => safe Q (h.orphan hw.prod hp hor))
    have w1 : w.1 = z.1 := LibJoin.whole j hw.prod fit.prod
    have full : (sys M sem E).move (D, m, o.env) acc (D ∪ N ∪ supp w.1, m', o'.env) :=
      .mk hw perm act fm (by rw [w1]; exact fresh)
    obtain ⟨π', u', fix, transfer, pool, env⟩ :=
      transfer_move (U := U) hsem hN GD mD ko.2.2.1 j.fixG full
    obtain ⟨prod, tbl, small⟩ := beside_after bs
    obtain ⟨outerIds, outerTbl⟩ := outer_after mv
    have sp := Cfg.supports_prod so (supports_iff_supp.mpr (hN.supp_part Gs sq)) j.libProd
    have sb : Supports (↑s : Set 𝔸) (o.pool, o.prod, o.env) :=
      fun τ ft => Prod.ext (so τ ft) (Prod.ext (sp τ ft) (sq τ ft))
    obtain ⟨sb', sl⟩ := BsEnv.made hN Gs sb bs
    have sup : s ∪ B ∪ l.given = s ∪ B :=
      Finset.union_eq_left.mpr ((mv.given_subset sρ).trans Finset.subset_union_left)
    rw [sup] at sb' sl
    have sρ' := mv.supports (sρ.mono (Finset.coe_subset.mpr Finset.subset_union_left))
      (MvLbl.supports_iff.mp sl)
    have so' : Supports (↑(s ∪ B) : Set 𝔸) o'.pool := fun τ ft => congrArg Prod.fst (sb' τ ft)
    have sq' : Supports (↑(s ∪ B) : Set 𝔸) o'.env := fun τ ft => congrArg (fun x => x.2.2) (sb' τ ft)
    have sf' : Disjoint (s ∪ B) o'.free := by
      rw [free, Finset.disjoint_union_left]
      exact ⟨sf, BD.mono_right ko.2.2.2.1⟩
    have rel : LibJoinX M sem E G π' (D ∪ N ∪ supp z.1, ρ', o') u' m' := by
      refine ⟨⟨fix, MgRel.libMg (priv.symm ▸ mix), pool, env, post, fm, prod, known,
        j.knownT.move transfer, ⟨_, sρ', so', sq', sf'⟩, ?_, ?_⟩,
        ⟨s ∪ B, ?_, Gs.trans Finset.subset_union_left, sρ', so', sq', sf'⟩, ?_⟩
      · change o'.pool.toTbl.lk.dom ∪ o'.pool.toTbl.th.dom ⊆ o'.priv
        rw [tbl, priv]
        exact j.old.1
      · change Disjoint o'.priv (ρ'.lk.dom ∪ ρ'.th.dom)
        rw [priv]
        exact (Finset.disjoint_union_right.mpr
          ⟨j.old.2, (made.mono_right Finset.subset_union_left).symm⟩).mono_right outerTbl
      · exact (Finset.union_subset_union sD (BsEnv.known hN bs)).trans Finset.subset_union_left
      · exact priv.symm ▸ h.rel.privIds.mono_right outerIds
    refine ⟨π', u', m', transfer, rel, h.apart.mono (move_ids mv) small, ?_⟩
    intro w' a Q hw' hp ho
    obtain ⟨z', fit'⟩ := post
    have r := public_run rel.base hw' fit'.prod hp
    have ha : a ∉ o.priv := priv ▸ hp
    rcases orphan_move mv fit fit'.prod ⟨ho.1, r.symm.trans ho.2⟩ with old | del
    · exact h.orphan hw.prod ha ⟨old.1, (public_run j hw.prod fit.prod ha).trans old.2⟩
    · exact empty a Q ha del

end SSA.GuardedLiberalJoin.Proofs
