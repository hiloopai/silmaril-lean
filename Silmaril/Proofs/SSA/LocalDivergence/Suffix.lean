module

public import Silmaril.SSA.LocalDivergence.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Frame

/-! Erasing and restoring a fixed environment after its last move. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}


variable {E : Env A W F X} {q q' : E.Q}

theorem edge (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ (E.part q)) (hσ : Supports (↑D : Set A) σ)
    (hg : supp (E.part q) ⊆ D) {K : Finset A} :
    (sys M sem E).step (D, σ, q) (K, σ', q') ↔ q' = q ∧
      (autonomous M sem).step (D, σ) (K, σ') := by
  constructor
  · rintro ⟨hf, ht, hd⟩
    refine ⟨rfl, _, _, _, _, hg, ⟨_, hf⟩, ht,
      Disjoint.mono_right Finset.subset_union_left hd, ?_⟩
    exact Finset.union_eq_left.mpr
      ((supports_whole hσ hg hf.prod).1.trans Finset.subset_union_left)
  rintro ⟨rfl, f, a, C, L, hg₁, hf₁, ht, hd, hh⟩
  obtain ⟨L', ht', heq⟩ := step hw hl ⟨hf₁, hs.safe⟩ hσ hg₁ hg hs.fits ht hd
  obtain ⟨w, hf⟩ := hs.fits
  have hsmall := (supports_whole hσ hg hf.prod).1
  have hK : K = D ∪ L' ∪ supp w.1 := by
    rw [Finset.union_eq_left.mpr (hsmall.trans Finset.subset_union_left), heq]
    exact hh
  rw [hK]
  exact .mk hf ht' (by rwa [Finset.union_eq_left.mpr hsmall])

private theorem grows (hw : NomSepAlg.W1 A W) (hσ : Supports (↑D : Set A) σ)
    {K : Finset A} (h : (autonomous M sem).step (D, σ) (K, σ')) :
    D ⊆ K ∧ Supports (↑K : Set A) σ' := by
  obtain ⟨g, t, B, N, _, _, hs, _, eq⟩ := h
  change K = D ∪ N at eq
  rw [eq]
  exact ⟨Finset.subset_union_left, hs.supports hw hσ⟩

theorem suffix (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ (E.part q)) (hσ : Supports (↑D : Set A) σ)
    (hg : supp (E.part q) ⊆ D) :
    (sys M sem E).Div (D, σ, q) ↔ (autonomous M sem).Div (D, σ) := by
  let ok (K : Finset A) (v : Cfg A S W F X) :=
    Good M sem K v (E.part q) ∧ Supports (↑K : Set A) v ∧ supp (E.part q) ⊆ K
  have init : ok D σ := ⟨hs, hσ, hg⟩
  have next {K L u v} (ho : ok K u)
      (ht : (sys M sem E).step (K, u, q) (L, v, q))
      (ha : (autonomous M sem).step (K, u) (L, v)) : ok L v := by
    obtain ⟨hle, hv⟩ := grows hw ho.2.1 ha
    exact ⟨EStep.good ht ho.1, hv, ho.2.2.trans hle⟩
  constructor
  · intro hd
    refine ⟨fun a => ok a.1 a.2 ∧ (sys M sem E).Div (a.1, a.2, q), ⟨init, hd⟩, ?_⟩
    rintro ⟨K, u⟩ ⟨ho, hv⟩
    rcases hv.unfold with hb | ⟨⟨L, v, r⟩, ht, hd⟩
    · exact .inl hb
    obtain ⟨eq, ha⟩ := (edge hw hl ho.1 ho.2.1 ho.2.2).mp ht
    subst r
    exact .inr ⟨_, ha, next ho ht ha, hd⟩
  intro hd
  refine ⟨fun a => a.2.2 = q ∧ ok a.1 a.2.1 ∧ (autonomous M sem).Div (a.1, a.2.1),
    ⟨rfl, init, hd⟩, ?_⟩
  rintro ⟨K, u, r⟩ ⟨eq, ho, hv⟩
  change r = q at eq
  subst r
  rcases hv.unfold with hb | ⟨⟨L, v⟩, ha, hd⟩
  · exact .inl hb
  have ht := (edge hw hl ho.1 ho.2.1 ho.2.2).mpr ⟨rfl, ha⟩
  exact .inr ⟨_, ht, rfl, next ho ht ha, hd⟩

theorem divAt [MulAction (FinPerm A) E.Q] (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ (E.part q)) (hk : Known E D σ q) :
    DivAt M sem E D σ q q' ↔ ∃ K u, (sys M sem E).Reach (D, σ, q) (K, u, q') ∧
      (autonomous M sem).Div (K, u) := by
  have last {K u} (hr : (sys M sem E).Reach (D, σ, q) (K, u, q')) :=
    let h := Known.reach hw hr hk
    suffix hw hl (Good.reach hr hs) h.pool (h.env.supp_part subset_rfl h.state)
  exact ⟨fun ⟨K, u, hr, hd⟩ => ⟨K, u, hr, (last hr).mp hd⟩,
    fun ⟨K, u, hr, hd⟩ => ⟨K, u, hr, (last hr).mpr hd⟩⟩

end SSA.LocalDivergence.Proofs
