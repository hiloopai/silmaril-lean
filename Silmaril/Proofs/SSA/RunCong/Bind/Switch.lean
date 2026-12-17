module

public import Silmaril.Proofs.SSA.RunCong.Bind.Sync

/-!
# Switching at the principal's return

Independent proof of **Neel Krishnaswami**'s *ssa-v2* §4.15 sketch.
Keep the actual reading under the source continuation. Put that same
continuation into the target pool before invoking replacement.
-/

public section

namespace SSA.RunCong.Bind.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} {d d' : Z → Tree (thrSigF A F S).R Y}
  {u u' : State S E} {v v' : Shadow S E Z}
variable [MulAction (FinPerm A) E.Q] {Mid : Finset A → Set (Z × Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {t : A} {D : Finset A} {gone : Prop}
  {w w' : State S E}

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

/-- The validity of the resumed reading rules out every subsequent switch. -/
private theorem no_switch (s : SwV M sem E d d' Mid Sp t D True u w) : False := by
  obtain ⟨_, pair, _, _, hit⟩ := s
  exact pair.absent trivial (FMap.mem_dom_of_eq_some hit)

include hW hM hE hI hsem in
theorem switch
    (hle : ∀ K z p, D ⊆ K → Supports (↑K : Set A) (Tree.ret z : Tree (thrSigF A F S).R Z) →
      (z, p) ∈ Mid K → LeR M sem Sp K (d z) (d' z) p)
    (s : SwV M sem E d d' Mid Sp t D False u w) :
    PoolLeR M sem E u.1 u.2.1 w.2.1 u.2.2 := by
  obtain ⟨⟨K, σ₁, σ₂, g, q⟩, pair, z, p, hit⟩ := s
  obtain ⟨ρ, hp, hj⟩ := pair.left
  cases hj with
  | @mk _ _ σ _ _ _ _ sp side fit _ ids =>
    obtain rfl := pair.names
    obtain ⟨ρ', hp', hj'⟩ := pair.right
    cases hj' with
    | @mk _ _ τ _ _ _ _ sp' side' fit' sub _ =>
      have ht := sub pair.id
      -- Both transitions of the reading keep K, even when the target knows less.
      obtain ⟨whole, hf⟩ := fit
      obtain ⟨g', ret, go, rel, join⟩ :=
        rsplit_ret (M := M) hp sp side ids hf (pair.known.supp_whole hf) ht hit
      have returned := pair.valid.tr (resume_tr (.inl ret))
      have mid : (z, p) ∈ Mid K := (returned.here.2.out t z p (by simp [Cfg.putOut])).2
      have hz := hle K z p pair.sub (pair.valid.here.1.sup t _ p hit) mid
      have resumed := returned.tr (resume_tr (.inl go))
      -- The target with the source continuation is sound by backward transport.
      obtain ⟨c, found, cont⟩ := hp'.thr hit
      obtain rfl : c = d' z := cont.trans (Tree.ret_bind _ _)
      have target := sp'.pool.left found
      let τ₂ := τ.setThr t (d z) p
      have here : τ₂.pool.val t = some (d z, p) := FMap.val_insert_self _ _ _
      have back : τ₂.setThr t (d' z) p = τ := by
        unfold τ₂
        rw [Cfg.setThr_setThr, Cfg.setThr_self target]
      have tok : StopOk sem Sp (τ₂.tok.val t) := pair.token (FMap.mem_dom_of_eq_some target)
      obtain ⟨_, _, _, fits⟩ := replace_start target fit'
      have fit₂ := (fits (d z)).2
      have known := (pair.known'.mono sub).setThr target hz.valid.sup
      have sound' : Sound M sem E (K, τ₂.setThr t (d' z) p, q) := by
        rw [back]
        exact pair.target.mono sub
      have sound := hz.shows.sound_back hW hM hE hI hsem subset_rfl hz.valid here known fit₂ tok sound'
      have replace := hz.poolLeR hW hM hE hI hsem subset_rfl here known sound sound' tok
      rw [back] at replace
      -- Move t across the split on the target side too. Its token is common.
      have shifted := sp'.setThr_left (sp'.pool.right_none found)
        (sp'.tokR t (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some found))) (d z) p
      have j : JRel sem E (K, τ₂, q) (K, ρ'.setThr t (d z) p, (σ₂, g, q)) :=
        .mk shifted side' fit₂ subset_rfl ids
      cases join with
      | mk split newSide newFit newSub newIds =>
        have same : (ρ'.setThr t (d z) p).tok.val t = σ₁.tok.val t := by
          change ρ'.tok.val t = _
          rw [hp'.tok]
        have other := j.shift (c := d z) (p := p) (FMap.val_insert_self _ _ _)
          (same.symm ▸ newSide) subset_rfl ht
        have drop : (ρ'.setThr t (d z) p).dropThr t = ρ'.dropThr t := by
          simp [Cfg.setThr, Cfg.dropThr, fmap_erase_insert_self]
        rw [same, drop] at other
        have after : Paired M sem E d d' Mid Sp t D True (K, σ, q) (K, τ₂, q)
            (K, (σ₁.dropThr t).dropTok t, ((σ₂.setThr t (d z) p).putTok t (σ₁.tok.val t), g', q)) :=
          ⟨⟨_, rel, .mk split newSide newFit newSub newIds⟩,
           ⟨_, (hp'.dropThr t).dropTok t, other⟩, rfl, pair.sub, resumed, pair.source, sound,
           pair.known, known, ht, fun _ => tok, fun _ => by simp [Cfg.dropThr, Cfg.dropTok]⟩
        exact (of_switch hW hM hE hsem (fun _ _ h => (no_switch h).elim) after).trans replace

end SSA.RunCong.Bind.Proofs
