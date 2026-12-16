module

public import Silmaril.SSA.ConcurrentCompleteness.Holed.Defs
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Map
import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/-! Changes to unsatisfiable allocation annotations are invisible in safe pools.
Use Krishnaswami's same-head simulation, preserving each move and its mark. -/

public section

namespace SSA.ConcurrentCompleteness.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 Fml X : Type u} {S : ActSig.{u}}

private def Related (f : Fml → Fml) (c d : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  d = mapLocks f c ∨ c = mapLocks f d

variable {f : Fml → Fml} {c d : Tree (thrSigF 𝔸 Fml S).R X}

private theorem related_bot (hr : Related f c d) (hc : c = ⊥) : d = ⊥ := by
  rcases hr with rfl | rfl
  · rw [hc, map_bot]
  · exact Tree.mapSig_eq_bot_iff.mp hc

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {W : Type u} [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  (hi : ∀ R, (sem R).Nonempty → f R = R)

include hi

private theorem forward_head (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p) (hc : c ≠ ⊥) :
    Head (Related f) Eq c (mapLocks f c) := by
  rcases Tree.cases c with h | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact (hc h).elim
  · rw [map_ret]
    exact .ret rfl
  · rw [safe_node_map hi hs]
    exact .node (fun _ => Or.inl rfl)

private theorem both_heads {σ τ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    (hr : PRel (Related f) Eq σ τ) (hs : Good M sem D σ g) (ht : Good M sem D τ g)
    {t : 𝔸} (hc : σ.pool.val t = some (c, p)) (hd : τ.pool.val t = some (d, p))
    (hn : c ≠ ⊥) : Head (Related f) Eq c d := by
  obtain ⟨d', hd', h⟩ := hr.thr hc
  have : d' = d := congrArg Prod.fst (Option.some.inj (hd'.symm.trans hd))
  subst d'
  rcases h with rfl | rfl
  · exact forward_head hi (hs.safe _ _ _ hc) hn
  · have hn' : d ≠ ⊥ := fun h => hn (related_bot (Or.inl rfl) h)
    have hv := (forward_head hi (ht.safe _ _ _ hd) hn').flip
    generalize mapLocks f d = e at hv ⊢
    cases hv with
    | ret h => exact .ret h.symm
    | node h => exact .node (fun b => (h b).symm)

private theorem related_poolLe (E : Pool.Env 𝔸 W Fml X) {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hr : PRel (Related f) Eq σ τ) (hs : Good M sem D σ (E.part q))
    (ht : Good M sem D τ (E.part q)) : PoolLe M sem E D σ τ q := by
  let R := fun (_ : ℕ) (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) =>
    v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PRel (Related f) Eq u.2.1 v.2.1 ∧
      Good M sem u.1 u.2.1 (E.part u.2.2) ∧ Good M sem v.1 v.2.1 (E.part v.2.2)
  refine PoolLe.of_isim (R := R) (n := 0) ?_ (fun _ _ _ h => ⟨h.2.1, h.2.2.1.eq_of_dom_empty⟩)
    ⟨rfl, rfl, hr, hs, ht⟩
  constructor
  · rintro _ ⟨D, σ, q⟩ ⟨D', τ, q'⟩ u' ⟨rfl, rfl, h, hσ, hτ⟩ hu
    cases hu with
    | mk hz hst hd =>
      obtain ⟨τ', hv, h'⟩ := hst.rel h (fun _ _ _ hc he hn => both_heads hi h hσ hτ hc he hn)
      have h₁ := EStep.mk hz hst hd
      have h₂ := EStep.mk (h.fitsAt hz) hv hd
      exact Or.inl ⟨0, _, _, h₂, .refl, rfl, rfl, h', h₁.good hσ, h₂.good hτ⟩
  · rintro _ ⟨D, σ, q⟩ ⟨D', τ, q'⟩ b u' ⟨rfl, rfl, h, hσ, hτ⟩ hu
    cases hu with
    | mk hz hm he hfit hd =>
      obtain ⟨l', τ', hv, h', hl⟩ := he.rel h
      have el : ∀ {l l' : MvLbl 𝔸 W Fml X}, LRel Eq l l' → l' = l := by
        intro _ _ hr
        cases hr <;> simp_all only
      rw [el hl] at hv
      have h₁ := EMove.mk (mv := fun q B N l q' => E.move q B N l b q') hz hm he hfit hd
      have h₂ := EMove.mk (mv := fun q B N l q' => E.move q B N l b q')
        (h.fitsAt hz) hm hv (h'.fits_iff.mpr hfit) hd
      exact ⟨0, b, _, h₂, id, rfl, rfl, h', h₁.good hσ, h₂.good hτ⟩
  · rintro _ u v ⟨_, _, h, _⟩ ⟨t, p, hb⟩
    obtain ⟨d, ht, hd⟩ := h.thr hb
    exact ⟨v, .refl, t, p, related_bot hd rfl ▸ ht⟩

private theorem related_le (hr : Related f c d)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (ht : M.SafeD sem (fun _ => Set.univ) Sp D d p) : LeS M sem Sp D c d p := by
  refine ⟨hs, ht, showsLeS_iff.mpr ?_⟩
  intro E _ G q t T o hD _ ho hF
  have h := prel_one_of T t hr p o
  exact related_poolLe hi E h (good_one_of_safeD hs hD ho hF)
    (good_one_of_safeD ht hD ho (h.fits_iff.mpr hF))

theorem equiv_mapLocks (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hc : M.SafeD sem Q Sp D c p) :
    EquivS M sem Sp D c (mapLocks f c) p := by
  have hs := hc.conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial) fun _ => Set.Subset.rfl
  have ht := safe_mapLocks hf hi hs
  exact ⟨related_le hi (Or.inl rfl) hs ht, related_le hi (Or.inr rfl) ht hs⟩

end SSA.ConcurrentCompleteness.Proofs
