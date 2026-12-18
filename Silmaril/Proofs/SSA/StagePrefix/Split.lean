module

public import Silmaril.SSA.StagePrefix.Gate.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Defs

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {R : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

namespace Proofs

open SSA.Vf590ad4c.SC.Pool (FwdAtW)
open scoped Pointwise

variable {X : Type u} [Nominal 𝔸 X] {τ : X → A} {own : W → Finset 𝔸}
  {d : Y ⊕ X → Tree (thrSigF 𝔸 Fml S).R Y}
  {θ θ' : FinPerm 𝔸} {bs bs' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
  {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
variable {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (goOn M sem E F d).Q}
  {l s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.lazyOf M sem E G R F).Q}

private theorem key
    (at₀ : FwdAtW M sem E own G R F (Sum.map id τ) d θ bs gh x r l) (t : 𝔸) :
    θ t ∈ l.2.1.out.dom ↔ t ∈ r.2.1.out.dom := by
  simp only [FMap.mem_dom_iff, at₀.round.out, Cfg.smul_out, FMap.smul_val_apply]
  cases r.2.1.out.val t <;> simp

/-- The name agreement in the split simulation covers every pending result,
even if other names are renamed between the endpoints. -/
theorem key_survives
    (src : FwdAtW M sem E own G R F (Sum.map id τ) d θ bs gh x r l)
    (dst : FwdAtW M sem E own G R F (Sum.map id τ) d θ' bs' gh' x' r' l')
    (agree : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {t : 𝔸} (ht : t ∈ r.2.1.out.dom) :
    θ t ∈ l'.2.1.out.dom ↔ t ∈ r'.2.1.out.dom := by
  obtain ⟨k, sub, pool, _, known⟩ := src.names
  have h := Cfg.ids_subset pool (Finset.mem_union_right _ ht)
  rw [← agree t (sub h) (known t h)]
  exact key dst t

/-- The endpoints lose a feedback key on one side exactly when they do
on the other. No injectivity or equivariance of the reading map is needed. -/
theorem feedback_survives
    (src : FwdAtW M sem E own G R F (Sum.map id τ) d θ bs gh x r l)
    (dst : FwdAtW M sem E own G R F (Sum.map id τ) d θ' bs' gh' x' r' l')
    (agree : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) :
    KeepsFeedback r.2.1 r'.2.1 ↔ KeepsFeedback l.2.1 l'.2.1 := by
  constructor
  · intro keep t a p hv
    let i := θ⁻¹ t
    have eq : θ i = t := FinPerm.apply_inv_self θ t
    have hi := (key src i).mp (eq ▸ FMap.mem_dom_iff.mpr ⟨_, hv⟩)
    obtain ⟨⟨v, q⟩, hq⟩ := FMap.mem_dom_iff.mp hi
    rw [← eq, src.round.out, Cfg.smul_out, FMap.smul_val_of_some θ hq] at hv
    cases v with
    | inl y => cases hv
    | inr b =>
      rw [← eq]
      exact (key_survives src dst agree hi).mpr (keep i b q hq)
  · intro keep i a p hv
    have hi := FMap.mem_dom_iff.mpr ⟨_, hv⟩
    apply (key_survives src dst agree hi).mp
    apply keep (θ i) (τ (θ • a)) (θ • p)
    rw [src.round.out, Cfg.smul_out, FMap.smul_val_of_some θ hv]
    rfl

/-- Lift the exact response of the split simulation to a gate with no
exception. The real move has already passed the same gate. -/
theorem gate_response {b acc : Bool}
    (src : FwdAtW M sem E own G R F (Sum.map id τ) d θ bs gh x r l)
    (dst : FwdAtW M sem E own G R F (Sum.map id τ) d θ' bs' gh' x' r' l')
    (agree : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a)
    (real : (sys M sem ((goOn M sem E F d).gate (fun _ => False))).move
      (flagged r b) acc (flagged r' (b || acc)))
    (first : (sys M sem (Env.lazyOf M sem E G R F)).move l acc s)
    (tail : Relation.ReflTransGen (fun u v => (sys M sem (Env.lazyOf M sem E G R F)).move u false v) s l') :
    let H := (Env.lazyOf M sem E G R F).gate (fun _ => False)
    (sys M sem H).move (flagged l b) acc (flagged s (b || acc)) ∧
      Relation.ReflTransGen (fun u v => (sys M sem H).move u false v)
        (flagged s (b || acc)) (flagged l' (b || acc)) := by
  apply gate_block first tail
  rcases (gate_move_iff.mp real).2 with hb | bad | keep
  · exact .inl hb
  · exact bad.elim
  · exact .inr ((feedback_survives src dst agree).mp keep)

end Proofs

end SSA.Pool.StagePrefix
