module

public import Silmaril.SSA.RunCong.Frame.Defs

/-!
Transport all five observations through Neel Krishnaswami's frame simulations.
This adapts his arguments in `SC/Thread/PoolFrameRun.lean` and
`PoolLeRFrame.lean` to the invariant `FrSound`.
-/

public section
namespace SSA.RunCong.Frame.Proofs
open Nom Pool SepAlg
open scoped ProdAlg

universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X} {t : A} {f : Part A W F}

private theorem observer {u v} (h : Rel M sem E t f u v) : v.2.2.1 = u.2.2 := by
  cases h <;> rfl

private theorem live {u v} (h : Rel M sem E t f u v) : u.2.1.pool.dom = v.2.1.pool.dom := by
  cases h with
  | thr ht _ _ _ => exact Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)
  | out _ _ _ => rfl
  | done => rfl

/-- Once the pool is empty, its full configuration is determined by the
one beside the framed observer, even if the final name sets differ. -/
private theorem final_eq {u u' D D' σ q} (h : Rel M sem E t f u (D, σ, q))
    (h' : Rel M sem E t f u' (D', σ, q)) (empty : σ.pool.dom = ∅) : u.2 = u'.2 := by
  cases h with
  | thr ht _ _ _ => exact absurd (FMap.mem_dom_of_eq_some ht) (by rw [empty]; simp)
  | out hx hf _ =>
    cases h' with
    | thr ht _ _ _ => exact absurd (FMap.mem_dom_of_eq_some ht) (by rw [empty]; simp)
    | out hy hg _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hy))
      obtain rfl := join_func hf hg
      rfl
  | done => cases h'; rfl

theorem transport {D σ σ' τ τ' q z}
    (left : Rel M sem E t f (D, σ, q) (D, τ, z))
    (right : Rel M sem E t f (D, σ', q) (D, τ', z))
    (order : PoolLeR M sem (E.framed sem t f) D τ τ' z) :
    PoolLeR M sem E D σ σ' q := by
  have down : Sys.Sim (sys M sem E) (sys M sem (E.framed sem t f)) (Rel M sem E t f) :=
    frame_sim_of frInv_sound
  have up : Sys.Sim (sys M sem (E.framed sem t f)) (sys M sem E) (fun v u => Rel M sem E t f u v) :=
    unframe_sim_of frInv_sound
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro σf qf ⟨empty, D₁, hr⟩
    obtain ⟨⟨D₂, τf, zf⟩, r₂, a⟩ := down.reach left hr
    have e : τf.pool.dom = ∅ := (live a).symm.trans empty
    obtain ⟨D₃, r₃⟩ := (order.le.ends τf zf ⟨e, D₂, r₂⟩).2
    obtain ⟨⟨D₄, σ₄, q₄⟩, r₄, b⟩ := up.reach right r₃
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (final_eq a b e)
    exact ⟨empty, D₄, r₄⟩
  · rintro qf ⟨D₁, σ₁, hr⟩
    obtain ⟨⟨D₂, τ₂, zf⟩, r₂, a⟩ := down.reach left hr
    obtain ⟨D₃, τ₃, r₃⟩ := order.le.covers zf ⟨D₂, τ₂, r₂⟩
    obtain ⟨⟨D₄, σ₄, q₄⟩, r₄, b⟩ := up.reach right r₃
    have same : qf = q₄ := (observer a).symm.trans (observer b)
    exact same ▸ ⟨D₄, σ₄, r₄⟩
  · rintro qf ⟨D₁, σ₁, hr, hd⟩
    obtain ⟨⟨D₂, τ₂, zf⟩, r₂, a⟩ := down.reach left hr
    obtain ⟨D₃, τ₃, r₃, d₃⟩ := order.le.divAt zf ⟨D₂, τ₂, r₂, down.div a hd⟩
    obtain ⟨⟨D₄, σ₄, q₄⟩, r₄, b⟩ := up.reach right r₃
    have same : qf = q₄ := (observer a).symm.trans (observer b)
    exact same ▸ ⟨D₄, σ₄, r₄, up.div b d₃⟩
  · exact fun hi => up.inf right (order.le.infs (down.inf left hi))
  · rintro qf ⟨D₁, σ₁, hr, notEmpty, hd⟩
    obtain ⟨⟨D₂, τ₂, zf⟩, r₂, a⟩ := down.reach left hr
    -- Deadlock travels against the simulation used to reach the state.
    have ne : τ₂.pool.dom ≠ ∅ := fun e => notEmpty ((live a).trans e)
    obtain ⟨D₃, τ₃, r₃, n₃, d₃⟩ := order.stuck zf ⟨D₂, τ₂, r₂, ne, up.dead a hd⟩
    obtain ⟨⟨D₄, σ₄, q₄⟩, r₄, b⟩ := up.reach right r₃
    have same : qf = q₄ := (observer a).symm.trans (observer b)
    exact same ▸ ⟨D₄, σ₄, r₄, fun e => n₃ ((live b).symm.trans e), down.dead b d₃⟩

end SSA.RunCong.Frame.Proofs
