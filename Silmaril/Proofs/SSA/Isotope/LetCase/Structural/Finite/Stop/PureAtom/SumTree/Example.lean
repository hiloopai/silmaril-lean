module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree

/-! # Proofs for two nested lookups with the same operator -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)
open AdaptiveAlias.Example

theorem find_pure : IsPure (false : Bool) FindOp.find := rfl

theorem pureSum : PureSum (α := Unit) (Φ := FindOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem inner_new : (⟨FindOp.find, .var 0 () rfl⟩ : Query FindOp innerCtx) ∉
    (TreePath.root.left FindOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) find_trg).keys := by
  intro h
  simp only [TreePath.keys, List.map_nil, List.nil_append, List.mem_singleton] at h
  have terms := congrArg (fun q : Query FindOp innerCtx => (q.arg.term : Tm Empty FindOp 2)) h
  exact absurd (Tm.bv.inj terms) (by decide)

theorem keysOK : tree.KeysOK false .root :=
  ⟨find_pure, by simp [TreePath.keys], ⟨find_pure, inner_new, trivial, trivial⟩, trivial⟩

theorem fillOK (j : Fin 3) (hj : (innerCtx.snoc (.base ())).get j = .base ()) :
    tree.FillOK false .root (sendAt j hj) :=
  ⟨⟨⟨fun i => i.elim0, ⟨(fun h => by cases h), trivial⟩⟩, ⟨fun i => i.elim0, trivial⟩⟩,
    ⟨fun i => i.elim0, trivial⟩⟩

/-- `find(input 0) = inl (input 5)`, `find(input 5) = inl (input 6)`. -/
noncomputable def ch : Choice Unit FindOp :=
  pinChoice (pinChoice leftChoice FindOp.find (Code.input 5) (Sum.inl (Code.input 6 : Code FindOp)))
    FindOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code FindOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit FindOp (.base ()) := (Code.input 5 : Code FindOp)
abbrev six : CVal Unit FindOp (.base ()) := (Code.input 6 : Code FindOp)

noncomputable def env : BoundEnv (CVal Unit FindOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit FindOp (.base ()))

theorem outer_run : (choiceModel false ch).eval FindOp.find
    ((Free.ofSymbol (Φ := FindOp) (pe := false) (.var 0 () rfl : Symbol oneAtom (.base ()))).eval env) =
      pure (cast (congrArg (CVal Unit FindOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum find_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem inner_run : (choiceModel false ch).eval FindOp.find
    ((Free.ofSymbol (Φ := FindOp) (pe := false) (.var 0 () rfl : Symbol innerCtx (.base ()))).eval
      (env.snoc five)) =
      pure (cast (congrArg (CVal Unit FindOp) find_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum find_pure id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_inj {x y : CVal Unit FindOp (instrSrc (τ := Ty Unit) FindOp.send)}
    (h : pending (α := Unit) FindOp.send x = pending FindOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := FindOp.send) (x := x) (r := .error ⟨FindOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem send_run {n : Nat} {Δ : BoundCtx (Ty Unit) n}
    (σ : BoundEnv (CVal Unit FindOp) Δ) (j : Fin n) (hj : Δ.get j = .base ()) :
    mrun (choiceModel false ch) (sendDerivation j hj) σ =
      pending (α := Unit) FindOp.send (cast (congrArg (CVal Unit FindOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval FindOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful (fun h => by cases h) _

/-- Both lookups find atoms: the run reaches `leaf₁` at `a = input 5`,
`b = input 6`. -/
private theorem tree_run (j : Fin 3) (hj : (innerCtx.snoc (.base ())).get j = .base ()) :
    mrun (choiceModel false ch) (tree.derivation (sendAt j hj)) env =
      mrun (choiceModel false ch) (sendDerivation j hj) ((env.snoc five).snoc six) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ env outer_run).trans
    (SumPayloadProofs.mrun_query_inl find_trg _ _ _ (env.snoc five) inner_run)

/-- Sending the inner payload is separated from sending the outer payload:
the payload-keyed inner lookup answers differently. -/
theorem inner_ne_outer : ¬ ValidAt false (tree.derivation (sendAt 0 rfl)) (tree.derivation (sendAt 1 rfl)) := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have codes := pending_inj ((send_run _ 0 rfl).symm.trans
    ((tree_run 0 rfl).symm.trans (run.trans ((tree_run 1 rfl).trans (send_run _ 1 rfl)))))
  cases codes

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example.ExampleProofs
