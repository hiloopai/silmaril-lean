module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances

/-! # Open equivalence from finitely many closed instances

The one-request converses (#7926, #7939, #7950) are stated for closed
programs. Graphs with captured variables (RTL initial registers) need an
*open* equivalence. If every capture has an enumeration type, open
equivalence reduces exactly to its closed instances.

- `abortEquiv_of_instances`: for an enumeration type `A`, if every closed
  value `v : A` gives `AbortEquiv β (t[v]) (u[v])`, then
  `AbortEquiv (β.snoc A) t u`. It is derived from the LetIter laws alone:
  - unit: `unitEta` and `letBeta`;
  - empty: `emptyInitial`, with the pure `abort x`;
  - sum: `caseEta`, `bindLetCase`, `letBeta` and induction;
  - weakening uses pure substitution (`AbortEquiv.bsubst`).
- `abortEquiv_of_valuations`: the same for a whole context of enumeration
  types, from all closed valuations (`valSubst`).
- `Witness.regionValidity_of_valuations`: two typed flat graphs with
  enumeration-typed captures have repaired-valid `.cfg` regions if, for
  every closed valuation of the captures, the instantiated compiled
  programs are `AbortEquiv`.

**Remaining gap.** The closed instance
`bsubst (valSubst β ρ) (graphTm g R)` is a closed LetIter term, but it is
not stated here to be the compiled graph of a closed flat graph. So the
closed one-request converse is not yet applied to it. That needs one of:
- commuting capture substitution with `graphTm`, `flatTm` and the
  dispatch;
- or a run lemma for substituted LetCase loop bodies, with the per-block
  witness taken at every environment.

On the RTL side, valuations correspond to initial register stores through
`run_tree`'s `inputs` hypothesis. Non-enumeration captures are not
covered: their values need not be denoted by closed terms.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType AbortEquiv)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- **One enumeration variable**: open equivalence from closed instances. -/
theorem abortEquiv_of_instances {A : Ty α} (hA : IsEnum A) {n : Nat} {β : BoundCtx (Ty α) n} {T : Ty α}
    {t u : ITm Empty Φ (n + 1)}
    (ht : HasType Φ (Ctx.nil : Ctx Empty (Ty α)) (β.snoc A) t T)
    (hu : HasType Φ (Ctx.nil : Ctx Empty (Ty α)) (β.snoc A) u T)
    (h : ∀ v : CVal α Φ A, AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β
      (ITm.instantiate t (Morphism.CaseIter.embed (valTm A v)))
      (ITm.instantiate u (Morphism.CaseIter.embed (valTm A v))) T) :
    AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) (β.snoc A) t u T :=
  Instances.abortEquiv_of_instances hA ht hu h

/-- **An enumeration context**: open equivalence from all closed valuations. -/
theorem abortEquiv_of_valuations {n : Nat} (β : BoundCtx (Ty α) n) (hβ : ∀ i, IsEnum (β.get i)) {T : Ty α}
    {t u : ITm Empty Φ n}
    (ht : HasType Φ (Ctx.nil : Ctx Empty (Ty α)) β t T) (hu : HasType Φ (Ctx.nil : Ctx Empty (Ty α)) β u T)
    (h : ∀ ρ : (i : Fin n) → CVal α Φ (β.get i), AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (ITm.bsubst (valSubst β ρ) t) (ITm.bsubst (valSubst β ρ) u) T) :
    AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β t u T :=
  Instances.abortEquiv_of_valuations β hβ ht hu h

variable {blocks blocks' exits c : Nat} {g : FiniteCFG Φ blocks exits c}
  {g' : FiniteCFG Φ blocks' exits c} {β : BoundCtx (Ty α) c}
  {R : Fin blocks → Ty α} {R' : Fin blocks' → Ty α} {D : Fin exits → Ty α}

/-- **Open graphs with enumeration captures**: native region validity from
all closed valuations of the captures. -/
theorem Witness.regionValidity_of_valuations (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i))
    (h : ∀ ρ : (i : Fin c) → CVal α Φ (β.get i), AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (ITm.bsubst (valSubst β ρ) (graphTm g R)) (ITm.bsubst (valSubst β ρ) (graphTm g' R'))
      (packedExitType (List.ofFn D))) :
    RepairedRegionValidity pe hg hg' :=
  (w.regionValidity_iff_iterAbortEquiv pe w' hg hg').mpr
    (Instances.abortEquiv_of_valuations β hβ w.graphD.toHasType w'.graphD.toHasType h)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
