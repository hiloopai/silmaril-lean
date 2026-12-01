module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeClosure.Runs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Defs

/-! # Requests with replies of any finite shape

A reply of any type is inspected through its outer shapes (`Shape`): a sum
chooses a branch, a product combines, unit has one shape, empty has none,
and an atom is one slot. `s.open Δ t` substitutes the shape's value, built
from fresh atom slots, for the reply slot of `t`; so a program that inspects
the reply at any depth, and also uses or rebuilds the whole reply, becomes
at each shape a program over atom slots.

- `mrun_rename`: renaming reads the environment through the index map, in
  any instruction model.
- `mrun_open_pull`: in an admissible choice model, running a shape's opening
  runs the body at the environment read back through the shape, extended by
  the shape's value.
- `shape_cancel`: two requests with the same pending head and equal runs give
  equal runs of the openings of their continuations, at every environment
  of every shape: the request is cancelled at the reply that is the shape's
  value there.
- `shape_iff`: completeness for two programs `r ← g(a); t` and
  `r ← g'(a'); u` whose openings at every reply shape are in the fragment.
  The heads are aligned by their pending request; each shape is compared by
  `ClosureProofs.main` at the shape's context; the continuations are
  reassembled by shape extensionality (`shape_ext_at`). With no reply shape,
  the continuations collapse and the request stays.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReplyProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open MixedProofs (cpullEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false


/-- **Completeness for shape requests.** Two programs that each send one
effectful request and continue over the whole reply, whose continuations at
every reply shape are in the fragment, are validly equal only if natively
equal. The continuations may inspect the reply at any depth, key tests and
argue later requests with its atoms, and also use or rebuild the whole
reply. -/
theorem shape_iff (hps : PureSum (α := α) (Φ := Φ) pe) {d : Nat} {Δ : BoundCtx (Ty α) d}
    {C : Ty α} (g g' : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    (a' : Symbol Δ (instrSrc (τ := Ty α) g')) {t u : Tm Empty Φ (d + 1)}
    (dt : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) t C)
    (du : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g')) u C)
    (hg : ¬ IsPure pe g) (hg' : ¬ IsPure pe g')
    (ht : ∀ s : Shape (instrTrg (τ := Ty α) g), Frag pe (s.extend Δ).2 (s.open Δ t))
    (hu : ∀ s : Shape (instrTrg (τ := Ty α) g'), Frag pe (s.extend Δ).2 (s.open Δ u)) :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op g a.term) t) (.let₁ (.op g' a'.term) u) C ↔
      ValidAt pe (.let₁ (.op (f := g) a.derivation) dt) (.let₁ (.op (f := g') a'.derivation) du) := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  have runs : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Δ,
      mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) dt) ρ =
        mrun (choiceModel pe ch) (.let₁ (.op (f := g') a'.derivation) du) ρ :=
    fun ch htot ρ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ
  rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Δ with ⟨ρ, sep⟩ | hdead
  · have run := runs _ (ClosureProofs.left_total hps) ρ
    rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg'] at run
    obtain ⟨hgg, hx⟩ := ClosureProofs.heads run
    subst hgg
    have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
    subst ha
    refine Refinement.let₁ (Refinement.refl
      (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ Δ _ _).toHasType) ?_
    refine MixedProofs.shape_ext_at _ dt.toHasType du.toHasType (fun s => ?_)
    have tt := s.open_typed dt.toHasType
    have tu := s.open_typed du.toHasType
    let dot : Derivation Φ Γ₀ _ _ C := Classical.choice (Derivation.ofHasType tt)
    let dou : Derivation Φ Γ₀ _ _ C := Classical.choice (Derivation.ofHasType tu)
    obtain ⟨T, F, ET, oT, rT⟩ := FragProofs.compile (ht s) tt
    obtain ⟨U, G, EU, oU, rU⟩ := FragProofs.compile (hu s) tu
    have core := ClosureProofs.main hps _ _ ClosureProofs.PCtx.root T F U G rfl rfl trivial trivial
      oT oU rT rU (fun ch htot ρ' sep' _ =>
        (ReplyQueryProofs.choiceRuns_of_abortEquiv (T.derivation F) dot (.equiv ET.symm) ch htot ρ'
          sep').trans ((shape_cancel htot hg a dt du s dot dou ρ' sep'
            (runs ch htot (cpullEnv (s.weaken Δ) ρ'))).trans
          (ReplyQueryProofs.choiceRuns_of_abortEquiv dou (U.derivation G) (.equiv EU) ch htot ρ'
            sep')))
    have N : AbortEquiv pe Γ₀ _ _ _ C := .equiv ET
    have N' : AbortEquiv pe Γ₀ _ _ _ C := .equiv EU.symm
    exact N.trans (core.trans N')
  · exact DeadReplyProofs.dead_collapse hdead (.let₁ (.op (f := g) a.derivation) dt)
      (.let₁ (.op (f := g') a'.derivation) du)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReplyProofs
