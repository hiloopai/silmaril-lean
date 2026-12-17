module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Project
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Marks

/-!
# Read the target register at its first feedback

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs
open UniformSwap.Proofs

private abbrev strip (u : State S (cache M sem E J c τ)) : GState S E A' :=
  (u.1, u.2.1, u.2.2.2)

-- Keep the register until the first handoff. Afterwards the validity
-- of this particular cache run rules out a second result.
private abbrev plain (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (J : Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) : Sys (State S (cache M sem E J c τ)) where
  bot u := u.2.1.AtBot
  step := (sys M sem (cache M sem E J c τ)).step
  move u b v := (sys M sem (E.loop M sem c' fun _ => False)).move (strip u) b (strip v)

omit [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
private theorem plain_sim :
    Sys.Sim (plain M sem E J c τ c') (sys M sem (E.loop M sem c' fun _ => False))
      (fun u v => v = strip u) where
  bot := by rintro _ _ rfl h; exact h
  step := by
    rintro _ _ w rfl h
    cases h with
    | mk fit step disj => exact ⟨_, EStep.mk fit step disj, rfl⟩
  move := by rintro _ _ b w rfl h; exact ⟨b, _, h, id, rfl⟩

omit [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
private theorem cache_agree :
    Sys.AgreeM (sys M sem (cache M sem E J c τ)) (plain M sem E J c τ c')
      (fun u i v => Take E (GoesD16 (Allowed J u.2.2.1 τ) c τ)
        (AtEnd fun _ => False) (strip u) i (strip v)) where
  bot _ h := h
  step _ _ h := h
  move u i v h := by
    let K := Allowed J u.2.2.1 τ
    have mv : (sys M sem (E.loopCD16 M sem K c τ fun _ => False)).move (strip u) i (strip v) := by
      cases h with
      | mk fit m move fit' disj => exact EMove.mk fit m.1 move fit' disj
    exact (guess_agree (M := M) (sem := sem) (E := E)
      (Rs := GoesD16 K c τ) (d := Tree.go c') (fun _ _ _ h => h)
      (fun _ => False) (AtEnd fun _ => False)).move _ _ _ mv

variable (H : RunSquare M sem J J' sd c c' τ)
  (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

include H hB in
/-- Krishnaswami's target handoff, with the guess justified by the
names at the handoff instead of those fixed for the entire batch. -/
theorem target_progress (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ)
    (yes : Infs M sem (cache M sem E J c τ) D
      (Cfg.one σ.toTbl t (Tree.bind (Tree.rounds c m a) (Tree.rmap τ)) p (σ.tok.val t))
      (D, (σ.sansD16 t, g₁, q), false)) : Advances H E t D_R σ q := by
  let test := cache M sem E J c τ
  have le := LeRet.rounds_unif_runs H.toUnifHypR H.round m hB.base hB.supL hB.memL
  rw [show τ a = b from hB.eq] at le
  have st : Start test D σ.toTbl t p (σ.tok.val t) (D, (σ.sansD16 t, g₁, q), false) :=
    Known.start ⟨named_cache H hB, hB.sup_one le.valid.sup,
      fun π hπ => Prod.ext (reg_sup (Finset.Subset.refl D) π hπ) (Prod.ext (hB.sup_state side π hπ) rfl)⟩
  have fit := split_fitsD16 hB.thr hB.fits side (Tree.bind (Tree.rounds c m a) (Tree.rmap τ))
  have got := le.shows.infs test D _ _ _ _ (Finset.Subset.refl D) st (stopOk_empty _) fit yes
  have rounds := H.toUnifHypR.valid_rounds' m hB.base hB.supL hB.memL
  rw [show τ a = b from hB.eq] at rounds
  have allValid := rounds.valid H.hW (Finset.Subset.refl D) st (stopOk_empty _)
    (split_fitsD16 hB.thr hB.fits side _)
  rcases (cache_agree (c' := c')).inf_both got with same | ⟨w, bit, z, left, pre, mv, tk, tail⟩
  · have ok := plain_sim.inf rfl same
    exact .inl ((resume_merge H.hW H.hM).inf (hB.brelR side m) (goal_inf (.inl ok)))
  obtain ⟨_, path, rfl⟩ := plain_sim.reach rfl left
  have flag : w.2.2.2.2 = true := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := tk
    exact h.resolve_right id
  obtain ⟨s₁, s₂, s₃, r₁, mark, after, bridge⟩ := read_mark H hB side path flag
  have all := (r₁.trans (Sys.Reach.move mark)).trans after
  obtain ⟨V, ρ, reg, peer, fl⟩ := w
  obtain ⟨U, ξ, reg', y⟩ := z
  obtain ⟨D', σ', q'⟩ := s₃
  dsimp only [strip, Prod.fst, Prod.snd] at tk
  obtain ⟨i, b', r, u, g, out, ⟨x, eq, hx, rfl⟩, _, _, _, prod, vu, endpt⟩ := tk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj endpt
  have kept := allValid.reach pre
  obtain ⟨rfl, hb⟩ := kept.here.2.out i _ _ out
  have kn := Known.reach H.hW pre (st.known rounds.sup)
  have sub : reg ⊆ V := reg_sub fun π hp => congrArg Prod.fst (kn.state π hp)
  obtain ⟨_, sb, sr⟩ := Cfg.supports_out kn.pool out
  have suppB : supp b' ⊆ V := supp_subset fun π hp => Sum.inr.inj ((supports_iff_supp.mpr sb) π hp)
  have suppX : supp x ⊆ V := hx.2.trans
    (Finset.union_subset (Finset.union_subset sub (eq.symm ▸ suppB)) sr)
  have no : ρ.pool.val i = none := by
    obtain ⟨_, fit⟩ := kept.sound.here.1
    exact FMap.not_mem_dom_iff.mp fun h => Finset.disjoint_left.mp fit.out h (FMap.mem_dom_of_eq_some out)
  have only : ∀ j ∈ ρ.out.dom, j = i := by
    intro j hj
    obtain ⟨⟨v, r⟩, h⟩ := FMap.mem_dom_iff.mp hj
    exact (kept.here.2.out j v r h).1
  obtain ⟨thr, rfl, br⟩ := BRel.take (D₂ := U) (D_L := U) bridge out no only prod
  have good := hB.sound.reach all
  obtain ⟨_, _, _, rest⟩ := replace_start thr good.here.1
  have next := br (rest (Tree.dagger c x)).2 vu (Finset.Subset.refl _)
  have bd : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id i D' U σ' _ x b' r :=
    ⟨(BRel.subD16 bridge).trans vu, (hB.base.trans (reach_names pre)).trans vu, thr,
      Known.reach H.hW all hB.known, good, eq, ⟨hx.1, sr.trans vu⟩, H.hJ' V U vu hb,
      supports_ret_selfD16 (supports_iff_supp.mpr (suppX.trans vu)),
      supports_ret_selfD16 (supports_iff_supp.mpr (suppB.trans vu))⟩
  have never := (kept.tr (.inr ⟨bit, mv⟩)).noOut
    ⟨vu (reach_names pre st.id), no, FMap.val_erase_self _ _⟩
  rcases (cache_agree (c' := c')).inf_both tail with survive | ⟨v, _, _, _, r, _, tk, _⟩
  · have ok := plain_sim.inf rfl survive
    exact .inr ⟨s₁, s₂, _, U, x, b', r, r₁, mark, after, bd,
      (resume_merge H.hW H.hM).inf next (goal_inf (.inl ok))⟩
  · obtain ⟨s, _, _, _, _, out, _⟩ := tk
    exact (Option.some_ne_none _ (out.symm.trans (never _ r s))).elim

end Proofs
end SSA.Pool.UniformSwap.Contact
