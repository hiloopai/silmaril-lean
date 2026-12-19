module

public import Silmaril.SSA.HandlerChains.Defs
public import Silmaril.SSA.TypedCompleteness.Existing.Thms

/-! # Typing reconstruction for acquisitions without private names

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains.Proofs
open Ref SSA.Std SepAlg Nom
open Silmaril.SSA.AssertionCompleteness (realize)
open TypedCompleteness.Existing (existing)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {l : sig.LTy} {A B : sig.Ty} {S : Specs (model N)}
local notation "I" => model N

/-- A compatible offered part really can be acquired in *every* frame.
The offer carries no private names, so the machine step binds none. -/
theorem acquire {r : RTm I (A :: Γ) l .reg} {U : Assn I (A :: Γ)} (u : NoPrivate U)
    {γ : (model N).env Γ} {x : (model N).ty A} {h w z : Heap N} (a : h ∈ U.sat (γ, x))
    (j : Join w h z) : (model N).M.Step ((RTm.inhale A U r).den γ) w ∅ (r.den (γ, x)) z := by
  have hs := Finset.sdiff_eq_empty_iff_subset.mpr (u γ x h a)
  let act : (model N).sig.Act := ⟨.inr (.inhale A), U.fam γ⟩
  refine ⟨act, fun x => r.den (γ, x), inhaleSet (U.fam γ) w, x, ?_, rfl, ?_, Finset.empty_subset _,
    ⟨_, (RTm.inhale A U r).supports_den γ, disjoint_bot_left⟩, disjoint_bot_left, rfl⟩
  · rw [RTm.den, Tree.node_eq_bind]; rfl
  · refine ⟨x, h, z, a, j, ?_, ?_⟩
    · erw [hs]; exact disjoint_bot_left
    · erw [hs]

theorem inhale {U : Assn I (A :: Γ)} {r : RTm I (A :: Γ) l .reg}
    (u : NoPrivate U) (hr : Complete S r) : Complete S (.inhale A U r) := by
  intro L P h
  have ok : TypReg L.wk r (U.star P.wk) := by
    rintro ⟨γ, x⟩ z ⟨a, b, ha, hb, j⟩ g w k
    obtain ⟨v, hv, jv⟩ := join_assoc j k
    have step := acquire u (r := r) ha (join_comm jv)
    obtain ⟨safe, ex⟩ := h γ b hb g v hv
    rw [LTyR.post_wk]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, f, e, κ, path, h₁, h₂⟩
      exact safe ⟨c, f, e, κ, .step step path, h₁, h₂⟩
    · intro X y w' run
      exact ex X y w' (by simpa only [Finset.empty_union] using Machine.Exits.step step run)
  exact (Der.inhale (hr _ _ ok)).subEffectReg (Fx.le_none _)

theorem complete {r : RTm I Γ l .reg} (h : Sender N r) : Complete (specs N) r := by
  induction h with
  | real u => exact fun _ _ t => ((TypedCompleteness.Existing.typing_iff u).mp t).forgetReg
  | inhale u _ ih => exact inhale u ih

theorem anchors {bs : List sig.Ty} {p q : Chain N Γ l A bs} (s : Supported p q) :
    Anchors (specs N) p q := by
  induction bs generalizing A with
  | nil => trivial
  | cons _ _ ih => exact ⟨s.1.imp complete complete, ih s.2⟩

end SSA.HandlerChains.Proofs
