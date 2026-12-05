module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Prefix.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic

/-! # Proofs: a prefixed one-request block runs as one exchange -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice choiceModel mrun pending)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- Drop the newest slot of an environment. -/
def popEnv {m : Nat} {β : BoundCtx (Ty α) m} {A : Ty α} (ρ : BoundEnv (CVal α Φ) (β.snoc A)) :
    BoundEnv (CVal α Φ) β :=
  fun i => ρ i.succ

open Classical in
/-- **The shape `let₁ (op f x) k`** at any depth runs as one exchange. -/
theorem exchange_shape (hvis : ∀ f : Φ, ¬ IsPure pe f) {m : Nat} {β : BoundCtx (Ty α) m} {T : Ty α} {f : Φ}
    {x : LTm m} {k : LTm (m + 1)} (d : LDer β (.let₁ (.op f x) k) T) (hx : opFree x = true)
    (hk : opFree k = true) (dflt : BoundEnv (CVal α Φ) β → CVal α Φ T) :
    ∃ (req : BoundEnv (CVal α Φ) β → CCall α Φ) (K : BoundEnv (CVal α Φ) β → CEvent α Φ → CVal α Φ T),
      ∀ ch ρ, mrun (choiceModel pe ch) d ρ = oneExchange req K ρ := by
  cases d with
  | let₁ da db =>
    cases da with
    | op dx =>
      have hX := fun ρ : BoundEnv (CVal α Φ) β => mrun_opFree dx hx ρ
      have hK := fun (ρ : BoundEnv (CVal α Φ) β) (y : CVal α Φ (instrTrg (τ := Ty α) f)) =>
        mrun_opFree db hk (ρ.snoc y)
      choose X hX using hX
      choose Kf hKf using hK
      refine ⟨fun ρ => ⟨f, X ρ⟩, fun ρ e => if h : e.generator = f then Kf ρ (h ▸ e.reply) else dflt ρ,
        fun ch ρ => ?_⟩
      have h₁ := hX ρ (choiceModel pe ch)
      simp only [mrun] at h₁
      simp only [mrun, LetCase.LocallyNameless.Derivation.denote, oneExchange]
      rw [h₁, pure_bind, eval_visible hvis]
      refine bind_congr fun y => ?_
      have h₂ := hKf ρ y (choiceModel pe ch)
      simp only [mrun] at h₂
      rw [h₂]
      simp

/-- **A prefixed one-request block runs as one exchange**, at any depth. -/
theorem prefix_exchange (hvis : ∀ f : Φ, ¬ IsPure pe f) {labels exits' : Nat} :
    ∀ {m : Nat} {β : BoundCtx (Ty α) m} {T : Ty α} (b : Flat Φ (labels + exits') m)
      (d : LDer β (flatL (blocks := labels) (exits := exits') b) T),
      prefixOneRequest b = true → (dflt : BoundEnv (CVal α Φ) β → CVal α Φ T) →
      ∃ (req : BoundEnv (CVal α Φ) β → CCall α Φ) (K : BoundEnv (CVal α Φ) β → CEvent α Φ → CVal α Φ T),
        ∀ ch ρ, mrun (choiceModel pe ch) d ρ = oneExchange req K ρ
  | _, _, _, .let₁ a k, d, hb, dflt => by
    simp only [prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true] at hb
    rcases hb with hb | ⟨ha, hk⟩
    · cases a with
      | op f x =>
        simp only [oneRequestBlock, Bool.and_eq_true] at hb
        exact exchange_shape hvis d hb.1 (opFree_flatL k hb.2) dflt
      | _ => simp [oneRequestBlock] at hb
    · cases d with
      | let₁ da db =>
        obtain ⟨req, K, hrun⟩ := prefix_exchange hvis k db hk (fun ρ => dflt (popEnv ρ))
        have hA := fun ρ : BoundEnv (CVal α Φ) _ => mrun_opFree da ha ρ
        choose V hV using hA
        refine ⟨fun ρ => req (ρ.snoc (V ρ)), fun ρ e => K (ρ.snoc (V ρ)) e, fun ch ρ => ?_⟩
        have h₁ := hV ρ (choiceModel pe ch)
        simp only [mrun] at h₁
        have h₂ := hrun ch (ρ.snoc (V ρ))
        simp only [mrun] at h₂
        simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
        rw [h₁, pure_bind]
        exact h₂
  | _, _, _, .let₂ a k, d, hb, dflt => by
    simp only [prefixOneRequest, Bool.and_eq_true] at hb
    cases d with
    | let₂ da db =>
      obtain ⟨req, K, hrun⟩ := prefix_exchange hvis k db hb.2 (fun ρ => dflt (popEnv (popEnv ρ)))
      have hA := fun ρ : BoundEnv (CVal α Φ) _ => mrun_opFree da hb.1 ρ
      choose V hV using hA
      refine ⟨fun ρ => req ((ρ.snoc (V ρ : CVal α Φ _ × CVal α Φ _).1).snoc (V ρ : CVal α Φ _ × CVal α Φ _).2),
        fun ρ e => K ((ρ.snoc (V ρ : CVal α Φ _ × CVal α Φ _).1).snoc (V ρ : CVal α Φ _ × CVal α Φ _).2) e,
        fun ch ρ => ?_⟩
      have h₁ := hV ρ (choiceModel pe ch)
      simp only [mrun] at h₁
      have h₂ := hrun ch ((ρ.snoc (V ρ : CVal α Φ _ × CVal α Φ _).1).snoc (V ρ : CVal α Φ _ × CVal α Φ _).2)
      simp only [mrun] at h₂
      simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
      rw [h₁, pure_bind]
      exact h₂
  | _, _, _, .br _ _, _, hb, _ => by simp [prefixOneRequest] at hb
  | _, _, _, .case _ _ _, _, hb, _ => by simp [prefixOneRequest] at hb

variable {blocks exits : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- **A prefixed one-request block satisfies the per-block witness.** -/
theorem Witness.block_phaseOneStep_prefix (hvis : ∀ f : Φ, ¬ IsPure pe f) {g : FiniteCFG Φ blocks exits 0}
    (w : Witness g BoundCtx.nil R D) (j : Fin blocks) (h : prefixOneRequest (g.block j) = true) :
    PhaseOneStep pe (w.block j).letD := by
  obtain ⟨req, K, hrun⟩ := prefix_exchange hvis (g.block j) (w.block j).letD h fun ρ =>
    .inr (packV j.val (Positional.Iter.ofFn_at R j rfl) (ρ 0))
  exact ⟨fun x => req (env₀.snoc x), fun x e => K (env₀.snoc x) e, fun ch x => hrun ch _⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
