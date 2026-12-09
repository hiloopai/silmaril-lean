module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.StructuralFragment.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.Thms
import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Model.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment

open Silmaril Silmaril.Isotope Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Paper.WithAdministrativeReturns Paper.WithAdministrativeReturns.StructuralFragment
open Acyclic (Code contextMap contextMap_isIso)
open Acyclic.Native (Endpoint trace_region_coherent)
open LetCase.Structural.Finite (Signature Types StructuralContext)
open LetCase.Structural.Reply (run traceArrow traceArrow_eq_iff_run)
open LetSeq.StraightLine.Structural.Categorical (traceJ traceTypes traceInstructions)
open LetIter.Semantics.Categorical (InstructionModel typingCoherent_ofType)
open Semantics.Categorical
open Semantics.Categorical.SingletonDispatcher (labelInject_payload)
open CategoryTheory
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ] {X A : Types} {p q : Packed Φ X A}

set_option backward.isDefEq.respectTransparency false in
theorem valid_of_arrow (h : p.arrow = q.arrow) : p.endpoint.Valid q.endpoint := by
  have e := (Paper.Extension.Singleton.ofRegion_eq_iff (Step false) p.typed q.typed).mp h
  intro V C vcat ccat cart sym prem symPrem sumV sumC distV distC iter elgot J freyd central
    M instr regionCoherent _ shared
  exact Eqv.sound false J M shared e p.typed.hasType q.typed.hasType

theorem arrow_eq_iff_compiled (input : StructuralContext (.snoc .nil X)) (p q : Packed Φ X A)
    (reflect : p.endpoint.Valid q.endpoint → p.arrow = q.arrow) :
    p.arrow = q.arrow ↔ p.CompiledEq q :=
  let law := p.endpoint.valid_iff_compiled input q.endpoint
  ⟨fun h => law.mp (valid_of_arrow h), fun h => reflect (law.mpr h)⟩

set_option backward.isDefEq.respectTransparency false in
theorem run_of_valid_at_code (valid : p.endpoint.Valid q.endpoint)
    (c d : Code Φ (.snoc .nil X) A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    ∀ ρ, run c.toLetCase.2 ρ = run d.toLetCase.2 ρ := by
  classical
  let := traceInstructions (α := Empty) (Φ := Φ)
  let := trace_region_coherent (Φ := Φ)
  let J := traceJ (α := Empty) (Φ := Φ)
  let M := traceTypes Empty
  have eq := valid J M
    (typingCoherent_ofType (ν := Empty) (fun _ : Empty => Nat) LetSeq.StraightLine.Structural.model)
    (fun _ _ => ⟨rfl, rfl⟩)
  rw [p.endpoint.denote_code J M c hc, q.endpoint.denote_code J M d hd] at eq
  have out := congrArg (fun f => f ≫ J.map (singletonLabelPayload M A)) eq
  simp only [Category.assoc, ← J.map_comp, labelInject_payload, J.map_id, Category.comp_id] at out
  have := contextMap_isIso M (.snoc .nil X)
  have same := (cancel_epi (J.map (contextMap M (.snoc .nil X)))).mp out
  apply (traceArrow_eq_iff_run c.toLetCase.2 d.toLetCase.2).mp
  unfold traceArrow LetIter.Semantics.Categorical.denoteOfType
  rwa [Acyclic.Native.denote_caseIter, Acyclic.Native.denote_caseIter]

theorem reflect_normalized (np : Normalization p) (nq : Normalization q)
    (c d : Code Φ (.snoc .nil X) A) (hc : c.toSSA 0 = np.emitted.region)
    (hd : d.toSSA 0 = nq.emitted.region)
    (recover : (∀ ρ, run c.toLetCase.2 ρ = run d.toLetCase.2 ρ) →
      np.emitted.arrow = nq.emitted.arrow)
    (valid : p.endpoint.Valid q.endpoint) : p.arrow = q.arrow := by
  have pp := (Paper.Extension.Singleton.ofRegion_eq_iff (Step false) p.typed np.emitted.typed).2 np.replay
  have qq := (Paper.Extension.Singleton.ofRegion_eq_iff (Step false) q.typed nq.emitted.typed).2 nq.replay
  have emitted : np.emitted.endpoint.Valid nq.emitted.endpoint := by
    intro V C vcat ccat cart sym prem symPrem sumV sumC distV distC iter elgot J freyd central
      M instr regionCoherent coherent shared
    exact (valid_of_arrow pp J M coherent shared).symm.trans
      ((valid J M coherent shared).trans (valid_of_arrow qq J M coherent shared))
  exact pp.trans ((recover (run_of_valid_at_code emitted c d hc hd)).trans qq.symm)

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment
