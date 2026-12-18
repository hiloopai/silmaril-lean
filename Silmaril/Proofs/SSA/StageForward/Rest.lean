module

public import Silmaril.SSA.StageForward.Defs
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms

/-! Rest occupancy and the original principal.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {t : 𝔸}
  {E : Env 𝔸 W Fml Y}

variable {Z : Type u} [Nominal 𝔸 Z] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {r r' : Real S E Z}

variable {u : Full S E}

namespace Proofs

-- Until the first collection the rest has no threads; thereafter the
-- principal no longer belongs to the round, even as a pending result.
omit [Nominal 𝔸 Y] in
theorem occupied (hr : (sys M sem (E.resume M sem d fun _ => False)).Reach r r')
    (reserved : t ∈ r.1) (idle : r.2.2.1.pool = FMap.empty)
    (valid : Valid M sem (E.resume M sem d fun _ => False) Q (fun _ => ∅) t r) :
    r'.2.2.1.pool ≠ FMap.empty → Gone t r' := by
  have inv : t ∈ r'.1 ∧ (r'.2.2.1.pool = FMap.empty ∨ Gone t r') := by
    induction hr with
    | refl => exact ⟨reserved, .inl idle⟩
    | @tail u v path tr ih =>
      rcases ih with ⟨ht, emp | gone⟩
      · rcases tr with hs | ⟨_, hm⟩
        · cases hs
          exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ht), .inl emp⟩
        · cases hm with
          | @mk D σ σ' x x' B N l z fit act mv _ _ =>
            have tid : t ∈ D ∪ N ∪ supp z.1 :=
              Finset.mem_union_left _ (Finset.mem_union_left _ ht)
            refine ⟨tid, ?_⟩
            rcases act with ⟨thread, _⟩ | ⟨_, _, env⟩
            · cases thread with
              | thr _ hs =>
                cases hs with
                | @mk ρ _ _ _ _ s _ _ _ hstep _ =>
                  change ρ.pool = FMap.empty at emp
                  have no : ρ.pool.val s = none := by rw [emp]; rfl
                  have absent {e} (he : ρ.pool.val s = some e) : False := by rw [no] at he; cases he
                  cases hstep <;> exact (absent (by assumption)).elim
              | @resume _ _ _ _ s z' g tk _ _ _ =>
                obtain ⟨ho, _, _, eq⟩ := mv.cont_inv
                have id := ((valid.reach path).here.2.out s _ _ ho).1
                subst s
                refine .inr ⟨tid, ?_, ?_⟩
                · change σ'.pool.val t = none
                  rw [mv.pool_eq]
                  exact FMap.val_eq_none (Finset.disjoint_right.mp fit.out (FMap.mem_dom_iff.mpr ⟨_, ho⟩))
                · change σ'.out.val t = none
                  rw [eq]
                  exact FMap.val_erase_self _ _
            · cases env <;> exact .inl emp
      · have g := gone.reach (Relation.ReflTransGen.single tr)
        exact ⟨g.1, .inr g⟩
  exact inv.2.resolve_left

-- Only the principal may leave an original result. When active it
-- cannot be in the merged outbox, hence neither in the rest outbox.
omit [Nominal 𝔸 Z] in
private theorem rest_out (br : BRel sem E d r u)
    (hv : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t u) (ht : t ∈ u.2.1.pool.dom) :
    r.2.2.1.out = FMap.empty := by
  obtain ⟨_, _, _, _, hj, _⟩ := br
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨K, τ, ρ, g, q'⟩ := r
  cases hj with
  | mk split _ _ _ _ =>
    apply FMap.ext_val
    funext i
    change ρ.out.val i = none
    cases he : ρ.out.val i with
    | none => rfl
    | some e =>
      obtain ⟨x, p⟩ := e
      have h := split.out.right he
      have id := (hv.here.2.out _ _ _ h).1
      subst i
      obtain ⟨_, hf⟩ := hv.here.1.fits
      exact (Finset.disjoint_left.mp hf.out ht (FMap.mem_dom_iff.mpr ⟨_, h⟩)).elim

-- On a marked suffix merge the resumed run. If the merged principal
-- has already left, this endpoint itself witnesses the F0 alternative.
omit [Nominal 𝔸 Z] in
theorem live_rest {u₀ : Full S E} (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ a, M.PersAct a)
    (br : BRel sem E d r u₀)
    (hv : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t u₀)
    (live : ∀ u, (sys M sem E).Reach u₀ u → (sys M sem E).Inf u → t ∈ u.2.1.pool.dom)
    (hr : (sys M sem (E.resume M sem d fun _ => False)).Reach r r')
    (hi : (sys M sem (E.resume M sem d fun _ => False)).Inf r') :
    r'.2.2.1.out = FMap.empty ∧ (Gone t r' → r'.2.2.1.pool ≠ FMap.empty) := by
  obtain ⟨v, path, dst⟩ := (resume_merge hw hp).reach br (reach_resume_iff.mp hr)
  have tail := (resume_merge hw hp).inf dst (Sys3.inf_apart_false_iff.mp (inf_resume_iff.mp hi))
  have ht := live v path tail
  refine ⟨rest_out dst (hv.reach path) ht, fun gone idle => ?_⟩
  rcases dst.pool_cases ht with left | right
  · rcases Finset.mem_union.mp left with h | h
    · obtain ⟨_, v⟩ := FMap.mem_dom_iff.mp h
      rw [gone.2.1] at v
      cases v
    · obtain ⟨_, v⟩ := FMap.mem_dom_iff.mp h
      rw [gone.2.2] at v
      cases v
  · rw [idle] at right
    exact Finset.notMem_empty t right

end Proofs

end SSA.Pool.StageForward
