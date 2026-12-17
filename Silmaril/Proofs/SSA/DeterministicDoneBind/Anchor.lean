module

public import Silmaril.SSA.DeterministicDoneBind.Prefix.Thms
public import Silmaril.SSA.DeterministicDoneBind.Defs

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p r : Part A W F} {c : Tree (thrSigF A F S).R Y} {z : Y}

theorem shows_end {σ τ : Cfg A S W F Y}
    (sh : ShLeB387 M sem E G (D, σ, q) (K, τ, q))
    (he : ∃ σ' q', Ends M sem E D σ q σ' q') : ∃ τ' q', Ends M sem E K τ q τ' q' := by
  obtain ⟨σ', q', empty, L, run⟩ := he
  obtain ⟨⟨L', τ', v'⟩, run', ⟨π, _, done⟩, -⟩ :=
    sh.fin (fun x => x.1.pool.dom = ∅) false
      ⟨fun _ _ h => Or.inl h, fun e => nomatch e⟩ ⟨(L, σ', q'), run, empty, fun e => nomatch e⟩
  change (π • τ').pool.dom = ∅ at done
  exact ⟨τ', v', by simpa only [Cfg.smul_pool, FMap.smul_dom, Finset.map_eq_empty] using done,
    L', run'⟩

theorem shows_return (h : DetThruDone M sem D c p) (sub : D ⊆ G) (hk : Start E G T t p o q)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t c p o) q σ q') :
    ShowsReturn M sem E G q T t o c p := by
  obtain ⟨a, b⟩ := h E G q t T o sub hk hf
  obtain ⟨K, z, r, hs⟩ := a he
  exact ⟨K, z, r, hs, b K z r hs,
    (h E.noMv G q t T o sub hk.noMv hf).2 K z r (change_observer hs rfl)⟩

theorem prescribed (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (known : Known E G (Cfg.one T t c p o) q)
    (h : ShowsReturn M sem E G q T t o c p)
    (hs : (sys M sem E).SReach (G, Cfg.one T t c p o, q) (K, Cfg.oneRet T t z r o, q)) :
    ShLeB387 M sem E G (G, Cfg.one T t c p o, q) (K, Cfg.oneRet T t z r o, q) := by
  obtain ⟨L, x, s, hr, sh, frozen⟩ := h
  have hs' : (sys M sem E.noMv).SReach (G, Cfg.one T t c p o, q) (K, Cfg.oneRet T t z r o, q) :=
    change_observer hs rfl
  obtain ⟨w, hw, ⟨π, hπ, eq⟩, -⟩ := frozen.fin (fun y => y = (Cfg.oneRet T t z r o, q)) false
    ⟨fun _ _ eq => Or.inl (by rw [(Prod.mk.inj eq).1]; exact FMap.dom_empty), fun e => nomatch e⟩
    ⟨_, hs'.reach, rfl, fun e => nomatch e⟩
  have hv := noMv_sreach hw
  rcases hv.cases_head with eqw | ⟨_, step, _⟩
  · subst w
    have ex : π • (Cfg.oneRet T t x s o : Cfg A S W F Y) = Cfg.oneRet T t z r o := (Prod.mk.inj eq).1
    have eq' : π • q = q := (Prod.mk.inj eq).2
    have hK := Known.reach hW hr.reach known
    have h' := ShLeB387.rename hW hE hsem known.env hK (reach_names hr.reach) hπ K
    exact sh.trans (by rw [ex, eq'] at h'; exact h'.fewer Finset.subset_union_right)
  · exact (not_step_oneRet step).elim

theorem of_shows_return (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Supports (↑D : Set A) c)
    (h : ∀ (E : Env A W F Y) [MulAction (FinPerm A) E.Q] (G : Finset A) (q : E.Q) t T o,
      D ⊆ G → Start E G T t p o q → Fits sem (Cfg.one T t c p o) (E.part q) →
      (∃ σ q', Ends M sem E G (Cfg.one T t c p o) q σ q') → ShowsReturn M sem E G q T t o c p) :
    DetThruDone M sem D c p := by
  intro E _ G q t T o sub st fit
  have mk := h E G q t T o sub st fit
  constructor
  · intro he
    obtain ⟨K, z, r, hs, -⟩ := mk he
    exact ⟨K, z, r, hs⟩
  · intro K z r hs
    exact prescribed hW hE hsem (st.known (hc.mono (Finset.coe_subset.mpr sub)))
      (mk ⟨_, _, FMap.dom_empty, K, hs.reach⟩) hs

end SSA.Pool.DoneBind.Proofs
