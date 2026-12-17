module

public import Silmaril.SSA.RunCong.Iter.Defs

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15 row 2,
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. See `NOTICES/KrishnaswamiSSA`.
Silmaril, 2026-12-17. Strengthen the cutoff lemmas in SC
`PoolLoopCong` and `PoolLeRLoop` to every sufficiently large budget.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

namespace Iter.Proofs

variable {E : Env 𝔸 W Fml Y} {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
  {a : A} {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q} {σ' : Cfg 𝔸 S W Fml Y}
  (d : A → Tree (thrSigF 𝔸 Fml S).R Y)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- One common shadow, leaving any prescribed spare budget at the end. -/
private theorem spare
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (D', σ', q')) :
    ∃ (n : ℕ) (σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A)), PRel (Bnd (Tree.dagger c)) InlRel σ₀ σ' ∧
      ∀ k m, n + k ≤ m → ∃ τ',
        (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c d m a) p o, q) (D', τ', q') ∧
        PRel (CutGE c d k) InlRel σ₀ τ' := by
  obtain ⟨n, σ₀, h, hn⟩ := cut_reach_spare (c := c) d hr (Cfg.one T t (Tree.ret (Sum.inr a)) p o)
    (prel_singleD16 _ _ _ _ (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger c))).symm)
  exact ⟨n, σ₀, h, fun k m hm => hn k _ (prel_singleD16 _ _ _ _
    ⟨m, hm, (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.cutOff c d m))).symm⟩)⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem reach_large
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (D', σ', q')) :
    ∃ n, ∀ m, n ≤ m → ∃ τ',
      (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c d m a) p o, q) (D', τ', q') ∧
      (σ'.pool.dom = ∅ → τ' = σ') := by
  obtain ⟨n, _, h, hn⟩ := spare d hr
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨τ', hr', h'⟩ := hn 0 m hm
  exact ⟨τ', hr', PRel.eq_of_empty h h'⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- For joint deadlock, reserve enough rounds to expose the head of
every live thread, including children. -/
theorem stuck_large (hs : StuckAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    ∃ n, ∀ m, n ≤ m → StuckAt M sem E D (Cfg.one T t (Tree.cutOff c d m a) p o) q q' := by
  obtain ⟨D', σ', hr, hne, hdead⟩ := hs
  obtain ⟨n, σ₀, h, hn⟩ := spare d hr
  have heads : ∀ s, ∃ k : ℕ, ∀ w x r, σ₀.pool.val s = some (w, r) → σ'.pool.val s = some (x, r) →
      ∀ m, k ≤ m → Head (fun _ _ => True) Eq (Tree.bind w (Sum.elim Tree.ret (Tree.cutOff c d m))) x := by
    intro s
    cases he : σ₀.pool.val s with
    | none => exact ⟨0, fun _ _ _ e => by cases e⟩
    | some wr =>
      obtain ⟨w, r⟩ := wr
      obtain ⟨x, hx, hw⟩ := h.thr he
      have hex : x = Tree.bind w (Sum.elim Tree.ret (Tree.dagger c)) := hw
      have hbot : Tree.bind w (Sum.elim Tree.ret (Tree.dagger c)) ≠ ⊥ :=
        fun e => hdead.1 ⟨s, r, (hex.trans e) ▸ hx⟩
      obtain ⟨k, v, hb, hv, heq, hcut⟩ := Tree.dagger_norm w hbot
      refine ⟨k, fun w' x' r' e hx' m hm => ?_⟩
      cases e
      obtain rfl : x' = x := (Prod.mk.inj (Option.some.inj (hx'.symm.trans hx))).1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [hcut, hex, ← heq]
      exact head_elim_same hb hv _ _
  choose k hk using heads
  refine ⟨n + σ₀.pool.dom.sup k, fun m hm => ?_⟩
  obtain ⟨τ', hr', h'⟩ := hn _ m hm
  refine ⟨D', τ', hr', ?_, dead_rel (h.same_before h') ?_ hdead⟩
  · rw [h'.pool.dom_eq, ← h.pool.dom_eq]
    exact hne
  · intro s y x r hy hx
    obtain ⟨w, hw, j, hj, rfl⟩ := h'.thr' hy
    exact hk s w x r hw hx j ((Finset.le_sup (f := k) (FMap.mem_dom_of_eq_some hw)).trans hj)

end Iter.Proofs

end SSA.Pool
