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

-- Enlarge the allowed guesses to the whole reservation *after*
-- using the square on the named, history-restricted observer.
private noncomputable abbrev current (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (J : Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Sys (GState S E A') :=
  { sys M sem (E.loopCD16 M sem J c τ fun _ => False) with
    move := fun u b v => (sys M sem (E.loopCD16 M sem (Allowed J u.1 τ) c τ fun _ => False)).move u b v }

private theorem forget_register (hw : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem (cache M sem E J c τ)) (current M sem E J c τ)
      (fun u v => Known (cache M sem E J c τ) u.1 u.2.1 u.2.2 ∧ v = (u.1, u.2.1, u.2.2.2)) where
  bot := by rintro u _ ⟨_, rfl⟩ h; exact h
  step := by
    rintro u _ w ⟨known, rfl⟩ h
    have next := Known.reach hw (Sys.Reach.step h) known
    cases h with
    | mk fit step disj => exact ⟨_, EStep.mk fit step disj, next, rfl⟩
  move := by
    rintro u _ b w ⟨known, rfl⟩ h
    have next := Known.reach hw (Sys.Reach.move h) known
    have sub := reg_sub (V := u.2.2.1) fun π hp => congrArg Prod.fst (known.state π hp)
    cases h with
    | @mk D σ σ' q q' B N l z fit m mv fit' disj =>
      refine ⟨b, _, ?_, id, next, rfl⟩
      refine EMove.mk (q := q.2) (q' := q'.2) fit ⟨?_, m.1.2⟩ mv fit' disj
      refine guess_map m.1.1 (show LRel Eq l l by cases l <;> constructor; rfl) ?_
      rintro s (y | x) _ _ _ _ _ rfl hu
      · exact hu
      · obtain ⟨a, e, mem, t⟩ := hu
        exact ⟨a, e, allowed_mono sub mem, t⟩

omit [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
private theorem current_agree :
    Sys.AgreeM (current M sem E J c τ) (sys M sem (E.loop M sem c' fun _ => False))
      (fun u i v => Take E (GoesD16 (Allowed J u.1 τ) c τ) (AtEnd fun _ => False) u i v) where
  bot _ h := h
  step _ _ h := h
  move u i v h := (guess_agree (M := M) (sem := sem) (E := E)
    (Rs := GoesD16 (Allowed J u.1 τ) c τ) (d := Tree.go c') (fun _ _ _ h => h)
    (fun _ => False) (AtEnd fun _ => False)).move u i v h

omit [MulAction (FinPerm 𝔸) E.Q] in
private theorem current_gone (t : 𝔸) :
    Sys.Sim (current M sem E J c τ) (sys M sem (E.loop M sem c' fun _ => False))
      (fun u v => v = u ∧ KeptRev M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.1.2.1) := by
  have sim (D : Finset 𝔸) := guess_sim_goneD16 (M := M) (sem := sem) (E := E)
    (Rs := GoesD16 (Allowed J D τ) c τ) (d := Tree.go c') (fun _ _ _ h => h)
    (fun _ => False) (AtEnd fun _ => False) t
  exact ⟨fun u v w r h => (sim u.1).step u v w r h,
    fun u v b w r h => (sim u.1).move u v b w r h, fun u v r h => (sim u.1).bot u v r h⟩

variable (H : Square M sem J J' sd c c' τ)
  (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

include H hB in
/-- Krishnaswami's target handoff, with the guess justified by the
names at the handoff instead of those fixed for the entire batch. -/
theorem target_progress (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ)
    (yes : Infs M sem (cache M sem E J c τ) D
      (Cfg.one σ.toTbl t (Tree.bind (Tree.rounds c m a) (Tree.rmap τ)) p (σ.tok.val t))
      (D, (σ.sansD16 t, g₁, q), false)) : Progress H E t D_R σ q := by
  let test := cache M sem E J c τ
  have le := LeRev.rounds_unif H.toUnifHypRev H.round m hB.base hB.supL hB.memL
  rw [show τ a = b from hB.eq] at le
  have st : Start test D σ.toTbl t p (σ.tok.val t) (D, (σ.sansD16 t, g₁, q), false) :=
    Known.start ⟨named_cache H hB, hB.sup_one le.safe.supports,
      fun π hπ => Prod.ext (reg_sup (Finset.Subset.refl D) π hπ) (Prod.ext (hB.sup_state side π hπ) rfl)⟩
  have fit := split_fitsD16 hB.thr hB.good.fits side (Tree.bind (Tree.rounds c m a) (Tree.rmap τ))
  have got := le.shows.infs test D _ _ _ _ (Finset.Subset.refl D) st (stopOk_empty _) fit yes
  have inf := (forget_register H.hW).inf ⟨st.known le.safe'.supports, rfl⟩ got
  rcases (current_agree (c' := c')).inf inf with same | ⟨w, bit, z, pre, mv, tk, tail⟩
  · exact .inl ((resume_merge H.hW H.hM).inf (hB.brelR side m) (goal_inf (.inl same)))
  have flag : w.2.2.2 = true := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := tk
    exact h.resolve_right id
  obtain ⟨s₁, s₂, s₃, path, mark, after, bridge⟩ := marked_reach H hB side pre flag
  have all := (path.trans (Sys.Reach.move mark)).trans after
  obtain ⟨V, ρ, peer, fl⟩ := w
  obtain ⟨U, ξ, y⟩ := z
  obtain ⟨D', σ', q'⟩ := s₃
  obtain ⟨i, b', r, u, g, out, ⟨x, eq, hx, rfl⟩, _, _, _, prod, vu, endpt⟩ := tk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj endpt
  have rounds := safeD_roundsRev H.hcs' H.hc' m hB.base hB.supR hB.memR
  have kept := KeptRev.reach (E := E.loop M sem c' fun _ => False) (sumPost_mono H.hJ') pre
    (kept_oneD16 (split_fitsD16 hB.thr hB.good.fits side _) rounds)
  obtain ⟨rfl, hb⟩ := kept.out i _ _ out
  have kn := Known.reach H.hW pre (roundKnown H hB H.hcs' (fun _ _ _ h => h) side rounds.supports)
  obtain ⟨_, sb, sr⟩ := Cfg.supports_out kn.pool out
  have suppB : supp b' ⊆ V := supp_subset fun π hp => Sum.inr.inj ((supports_iff_supp.mpr sb) π hp)
  have suppX : supp x ⊆ V := hx.2.trans
    (Finset.union_subset (Finset.union_subset (Finset.Subset.refl V) (eq.symm ▸ suppB)) sr)
  have no : ρ.pool.val i = none := by
    obtain ⟨_, fit⟩ := kept.good.fits
    exact FMap.not_mem_dom_iff.mp fun h => Finset.disjoint_left.mp fit.out h (FMap.mem_dom_of_eq_some out)
  have only : ∀ j ∈ ρ.out.dom, j = i := by
    intro j hj
    obtain ⟨⟨v, r⟩, h⟩ := FMap.mem_dom_iff.mp hj
    exact (kept.out j v r h).1
  obtain ⟨thr, rfl, br⟩ := BRel.take (D₂ := U) (D_L := U) bridge out no only prod
  have good := GoodRev.reach all hB.good
  obtain ⟨_, _, _, rest⟩ := replace_start thr good.fits
  have next := br (rest (Tree.dagger c x)).2 vu (Finset.Subset.refl _)
  have bd : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id i D' U σ' _ x b' r :=
    ⟨(BRel.subD16 bridge).trans vu, (hB.base.trans (reach_names pre)).trans vu, thr,
      Known.reach H.hW all hB.known, good, eq, ⟨hx.1, sr.trans vu⟩, H.hJ' V U vu hb,
      supports_ret_selfD16 (supports_iff_supp.mpr (suppX.trans vu)),
      supports_ret_selfD16 (supports_iff_supp.mpr (suppB.trans vu))⟩
  have endk := KeptRev.sys_move (E := E.loopCD16 M sem (Allowed J V τ) c τ fun _ => False)
    (sumPost_mono H.hJ') (u := (V, ρ, peer, fl)) kept mv
  have empty : ∀ j, (ρ.out.erase i).val j = none := by
    intro j
    by_cases h : j = i
    · subst j
      exact FMap.val_erase_self _ _
    rw [FMap.val_erase_of_ne _ h]
    exact FMap.not_mem_dom_iff.mp fun e => h (only j e)
  have ok := (current_gone (c' := c') i).inf ⟨rfl, endk.gone no empty⟩ tail
  exact .inr ⟨s₁, s₂, _, U, x, b', r, path, mark, after, bd,
    (resume_merge H.hW H.hM).inf next (goal_inf (.inl ok))⟩

end Proofs
end SSA.Pool.UniformSwap.Contact
