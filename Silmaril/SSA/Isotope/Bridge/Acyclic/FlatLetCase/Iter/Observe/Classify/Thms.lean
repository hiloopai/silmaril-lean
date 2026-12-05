module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify

/-! # The finite silent-orbit classifier

The input is a closed flat graph whose silent rows are in forwarding form
(`SilentFwd`): `unit` rows whose block is a single jump with an
operation-free payload.

**Classification** (a finite functional graph). Each silent row forwards to
at most one silent row (`fwdNext`).
- `iterNext_forever'`: if `n` forwards from `s` still reach a silent row,
  then every number of forwards does. The `n + 1` rows visited repeat among
  `n` rows, so the forwarding is periodic.
- So a silent row either *terminates*, reaching a visible row or an ordered
  exit within `n` forwards, or *diverges* (`diverges`).

**Diverging rows.**
- `diverges_next'`: they are closed under forwarding.
- `diverges_closed'`: they form a closed silent component.
- `classify_equiv'`: #8146 collapses them all to one canonical spin.
  `FiniteCFG.collapseSelf` keeps every row index; its typing witness is
  `Witness.collapseSelf`.
- `collapse_of_noTarget'`: only jumps into the component change. Code with
  no such target, including every visible block that does not jump into
  it, is unchanged. Visible operands, payloads and ordered exits are kept.

**Terminating rows.**
- `terminating_noSelf'`: a terminating row never jumps to itself. This is
  the side condition of #8140's `inlineRowAll_equiv'`, which inlines it at
  every incoming jump and leaves it dead.
- Inlining a whole terminating set needs each step's side condition
  (`NoSelfAlong`, decidable). In this slice that is checked on the example.

Every equivalence is a LetIter `Equiv` derivation, with no observation
premise. Extracting the forwarding interface automatically from arbitrary
source syntax is not part of this slice: certificates come from #8152's
normalization or are written directly.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)

section Solver

variable {Φ : Type} {n exits : Nat} (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool)

/-- **Finite functional graphs**: forwarding `n` times means forwarding forever. -/
theorem iterNext_forever' (s : Fin n) (h : (iterNext g silent s n).isSome) (m : Nat) :
    (iterNext g silent s m).isSome :=
  iterNext_forever g silent s h m

theorem fwdNext_silent' {s t : Fin n} (h : fwdNext g silent s = some t) :
    silent s = true ∧ silent t = true :=
  fwdNext_silent g silent h

theorem iterNext_add' (s : Fin n) (a b : Nat) :
    iterNext g silent s (a + b) = (iterNext g silent s a).bind fun x => iterNext g silent x b :=
  iterNext_add g silent s a b

theorem diverges_silent' {s : Fin n} (h : diverges g silent s = true) : silent s = true :=
  diverges_silent g silent h

theorem diverges_next' {s t : Fin n} (h : diverges g silent s = true) (hst : fwdNext g silent s = some t) :
    diverges g silent t = true :=
  diverges_next g silent h hst

/-- The collapse redirects exactly the jumps into `C`. -/
theorem collapse_of_noTarget' (inC : Fin n → Bool) (spin : Fin n) {m : Nat} (f : Flat Φ (n + exits) m)
    (h : ∀ t ∈ targets f, inC t = false) : f.collapse inC id spin = f :=
  collapse_of_noTarget inC spin f h

end Solver

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {g : FiniteCFG Φ n exits 0}
  {R : Fin n → Ty α} {D : Fin exits → Ty α} {silent : Fin n → Bool}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem diverges_closed' (hF : SilentFwd g R silent) : ClosedSilent g (diverges g silent) :=
  diverges_closed hF

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem terminating_noSelf' (hF : SilentFwd g R silent) {s : Fin n} (hs : silent s = true)
    (hd : diverges g silent s = false) : s ∉ targets (g.block s) :=
  terminating_noSelf hF hs hd

/-- **Collapse a closed silent component in place.** -/
theorem collapseSelf_equiv' (w : Witness g BoundCtx.nil R D) {inC : Fin n → Bool} {spin : Fin n}
    (hC : ClosedSilent g inC) (hs : inC spin = true) (hspin : R spin = .unit) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.collapseSelf inC spin) R) (packedExitType (List.ofFn D)) :=
  collapseSelf_equiv w hC hs hspin

/-- **The classifier's collapse of all diverging silent rows.** -/
theorem classify_equiv' (w : Witness g BoundCtx.nil R D) (hF : SilentFwd g R silent) {spin : Fin n}
    (hs : diverges g silent spin = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.collapseSelf (diverges g silent) spin) R) (packedExitType (List.ofFn D)) :=
  classify_equiv w hF hs

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
