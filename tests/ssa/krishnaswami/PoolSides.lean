module

import Silmaril.SSA.KrishnaswamiPoolSides.Thms
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/-!
Applications of Neel Krishnaswami's (F⁺) and (T0), *ssa-v2* at efc4d371.
These clients are separate from the author's declarations.
-/

namespace SSA.PoolSidesClient

open Nom SepAlg Pool SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A wildcard heap value and names inside the postcondition add no token key. -/
theorem wildcard_handle (l a : 𝔸) (Q : Std.Body 𝔸) (n : ℕ)
    {p : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)}
    (hp : p ∈ (Std.Body.star (.ptAny l) (.hdl a Q n)).sem) : tk p = {a} := by
  obtain ⟨_, _, ⟨v, rfl⟩, hh, hj⟩ := hp
  rw [tk_join hj, Std.Body.mem_sem_hdl.1 hh, SC.Std.tk_statePart, tk_hdl, Finset.empty_union]

/-- A replacement satisfying the same free-lock invariant preserves exclusion of any key set. -/
theorem replacement {T : Tbl 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} {ℓ : 𝔸} {φ : Std.Fml 𝔸}
    {p r : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} {N : Finset 𝔸}
    (good : T.Good (Designated.SC.Std.thr 𝔸).sem) (e : T.lk.val ℓ = some (φ, .free p))
    (hr : r ∈ φ.sem) (hp : Disjoint (tk p) N) : Disjoint (tk r) N := by
  rw [SC.Std.tokSame 𝔸 φ r p hr (good.free ℓ φ p e)]
  exact hp

variable {S : ActSig} {X : Type} [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S (Heap 𝔸)} {E : Pool.Env 𝔸 (Heap 𝔸) (Std.Fml 𝔸) X}
  [MulAction (FinPerm 𝔸) E.Q]

/-- Begin tracking at any reachable cut. A returning main must be outside the selected side.
An empty result postcondition allows the main on either side. -/
theorem valid_suffix
    {Post : Finset 𝔸 → Set (X × Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸))}
    {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸))}
    {c : Tree (thrSigF 𝔸 (Std.Fml 𝔸) S).R X} {p : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)}
    {D D₁ A : Finset 𝔸} {T : Tbl 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} {t : 𝔸} {o : Option (Std.Fml 𝔸)}
    {q : E.Q} {s s' : Finset 𝔸 × Cfg 𝔸 S (Heap 𝔸) (Std.Fml 𝔸) X × E.Q}
    (hv : ValidRuns M (Designated.SC.Std.thr 𝔸).sem Post Sp D c p) (hD : D ⊆ D₁)
    (st : Start E D₁ T t p o q) (ho : StopOk (Designated.SC.Std.thr 𝔸).sem Sp o)
    (fit : Fits (Designated.SC.Std.thr 𝔸).sem (Cfg.one T t c p o) (E.part q))
    (cut : (sys M (Designated.SC.Std.thr 𝔸).sem E).Reach (D₁, Cfg.one T t c p o, q) s)
    (hA : A ⊆ s.1) (hmain : t ∉ A ∨ ∀ D', Post D' = ∅)
    (hr : (sys M (Designated.SC.Std.thr 𝔸).sem E).Reach s s') :
    ∃ A' NA NB, A ⊆ A' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧ Sides E s.1 A' NA NB s' := by
  have known := Known.reach Heap.w1 cut (st.known (hv.sup.mono (Finset.coe_subset.2 hD)))
  have valid := (hv.valid Heap.w1 hD st ho fit).reach cut
  obtain ⟨A', NA, NB, ha, _, _, fresh, sides⟩ :=
    (Sides.init known hA).reach (SC.Std.tokNamed 𝔸) Heap.w1 hr (by
      rintro ⟨D', σ', q'⟩ hreach i x r e
      have v := valid.reach hreach
      rcases hmain with outside | empty
      · rw [v.ret_id e]
        exact ⟨reach_names cut st.id, outside⟩
      · obtain ⟨z, hz⟩ := v.here.1.fits
        have hx := (v.ret_out hz e).2
        rw [empty] at hx
        exact hx.elim)
  exact ⟨A', NA, NB, ha, fresh, sides⟩

end SSA.PoolSidesClient
