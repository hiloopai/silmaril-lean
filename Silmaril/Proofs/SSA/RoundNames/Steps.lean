module

public import Silmaril.SSA.RoundNames.Flow.Defs

public section
namespace SSA.Pool.RoundNames.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- Expose any safe step, including fork, as a table exchange and a step
of the table-free side. The label points from the viewpoint of that side. -/
theorem expose_step (hw : NomSepAlg.W1 𝔸 W) {D B N : Finset 𝔸} {g t}
    {σ τ : Cfg 𝔸 S W Fml X} (known : Supports (↑D : Set 𝔸) σ)
    (safe : ¬ LFault M sem D σ) (fresh : Disjoint B D) (h : Step M sem σ g t B N τ) :
    ∃ l, BStep M sem (own σ) t B N l (own τ) ∧ Exchange sem σ.toTbl l τ.toTbl := by
  cases h with
  | @base k v κ p e z _ b w' h' atT _ prod act sub =>
    have nf := not_thrFault_step (fun hf => safe ⟨_, _, _, atT, hf⟩)
    have av : supp v ⊆ D := supports_iff_supp.mp
      (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := .inl k) (Cfg.supports_thr known atT).2.1)
    have sub' : supp (𝔸 := 𝔸) b ∪ supp h' ⊆ supp z.1 ∪ supp (b, w') := by
      rw [supp_prod, hw _ _ _ sub]
      exact (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left).trans
        Finset.subset_union_right
    exact ⟨.quiet, .base atT nf prod.1 act sub (fresh.mono_right av) sub', .quiet⟩
  | fork atT prec pc sep ids outs act _ _ =>
    exact ⟨_, .fork atT prec pc sep ids outs act, .node act⟩
  | stop atT tok th ok =>
    exact ⟨_, .stop atT tok ok, .node (.stop _ _ _ th ok (join_emp _))⟩
  | stopRest atT tok ok th sep => exact ⟨_, .stopRest atT tok ok sep, .gone th⟩
  | ret atT => exact ⟨_, .ret atT, .quiet⟩
  | join atT act => exact ⟨_, .node atT .join act, .node act⟩
  | detach atT act => exact ⟨_, .node atT .detach act, .node act⟩
  | newlock atT act => exact ⟨_, .node atT .newlock act, .node act⟩
  | acquire atT act => exact ⟨_, .node atT .acquire act, .node act⟩
  | release atT act => exact ⟨_, .node atT .release act, .node act⟩
  | destroy atT act => exact ⟨_, .node atT .destroy act, .node act⟩

/-- A move of the outside changes no thread-side support. A continuation
takes the result and token out of this side; both were already supported. -/
theorem own_move {d : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {l g g'}
    (bound : Supports (↑d : Set 𝔸) (own σ)) (h : Move sem σ g l τ g') :
    Supports (↑d : Set 𝔸) (own τ) := by
  cases h with
  | quiet _ => exact bound
  | node _ _ => exact bound
  | cont atT _ _ =>
    have key := (Cfg.supports_out bound atT).1
    exact Cfg.supports_dropTok (Cfg.supports_dropOut bound key) key

end SSA.Pool.RoundNames.Proofs
