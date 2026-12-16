module

public import Silmaril.SSA.BaseRuleRepair.Variant.Thms
public import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-!
# Checking the variant rule on the standard heap

Corollaries for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.6 and 4.11.
See `NOTICES/KrishnaswamiSSA`. The region axiom table must be empty,
as in `Std.specs`. The primitive contracts may vary.
-/

public section

namespace SSA.BaseRuleRepair.Standard

open Nom Ref SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (model 𝔸)}
  {Γ : Ctx sig} {l k j j' : sig.LTy}
  {L : LTyR (model 𝔸) Γ l} {K : LTyR (model 𝔸) Γ k} {J' : LTyR (model 𝔸) Γ j'}
  {s : RTm (model 𝔸) Γ l (.lab k)} {t : RTm (model 𝔸) Γ (.prod k j) (.lab j)}
  {t' : RTm (model 𝔸) Γ (.prod k j') (.lab j')} {h : RTm (model 𝔸) Γ j' (.lab j)}
  (empty : ∀ {Δ a} X (x y : RTm (model 𝔸) Δ a .reg) P, ¬ Sg.ax X x y P)

include empty

/-- Recover both partial typings with effects erased on the stoup and the exits. -/
theorem endpoints {u : RTm (model 𝔸) Γ l (.lab k)}
    (e : Der Sg (HeapTypicality.effects 𝔸) (.eqLab L s u K)) :
    Der Sg (HeapTypicality.effects 𝔸) (.lab .part (L.set .none) s (K.set .none)) ∧
    Der Sg (HeapTypicality.effects 𝔸) (.lab .part (L.set .none) u (K.set .none)) := by
  obtain ⟨hs, hu⟩ := BasePreservation.Endpoints.label empty e
  simpa only [LTyR.set_set] using And.intro (erase hs) (erase hu)

/-- Given a decreasing first body, the other loop data and the contracted square,
the simulation equation is derivable exactly when its right side is partially typable.
The square supplies its own two typings. No substituted unfolding is assumed. -/
theorem variant_iff {O : sig.Ty} {N : LTyR (model 𝔸) (O :: Γ) j}
    (ρ : (model 𝔸).ty O → (model 𝔸).ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (wf : WellFounded ρ)
    (smaller : Der Sg (HeapTypicality.effects 𝔸)
      (.lab .part ((K.wk.prod (N.lower ρ hρ)).set .none) t.wk (N.set .none)))
    (hs : Der Sg (HeapTypicality.effects 𝔸) (.lab .part (L.set .none) s (K.set .none)))
    (ht' : Der Sg (HeapTypicality.effects 𝔸) (.lab .part ((K.prod J').set .none) t' (J'.set .none)))
    (hh : Der Sg (HeapTypicality.effects 𝔸) (.lab .part (J'.set .none) h (N.ex.set .none)))
    (square : Der Sg (HeapTypicality.effects 𝔸) (.eqLab (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') N.ex)) :
    Der Sg (HeapTypicality.effects 𝔸) (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) ↔
    Der Sg (HeapTypicality.effects 𝔸) (.lab .part (L.set .none) (h.ssubst (.fix s t')) (N.ex.set .none)) := by
  obtain ⟨hx, hz⟩ := endpoints empty square
  exact ⟨fun e => (endpoints empty e).2, fun hu => variant_ungraded ρ hρ wf smaller hs ht' hh hx hz hu square⟩

end SSA.BaseRuleRepair.Standard
