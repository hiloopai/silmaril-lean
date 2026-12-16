module

public import Silmaril.SSA.BasePreservation.Generation.Defs
import Silmaril.Proofs.SSA.BasePreservation.Generation.Last

/-!
# Base S2 and S7 · Explicit name generation

New results for Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-inhale-new.md`.
-/

public section

namespace SSA.BasePreservation.Generation

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l k : sig.LTy}
variable {μ : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε δ : Fx}
  {r t : RTm (model N) Γ l .reg}

/-! ## Change location inhales to explicit name generation -/

/-- Head rule with **no** restrictions on the derivation. Use the equation in either direction. -/
theorem head {r : RTm (model N) (Addr :: Γ) l .reg}
    (d : Proven (.reg μ L (.inhale Addr .emp r) P ε)) :
    Proven (.reg μ L (.new r) P ε) ∧ Proven (.eqReg L (.inhale Addr .emp r) (.new r) P) :=
  Proofs.head d

/-- Perform the same edits under any value substitution. -/
theorem Generate.substitute (c : Generate r t) (σ : Subst Γ Δ) : Generate (r.subst σ) (t.subst σ) :=
  Proofs.generate_subst c σ

/-- A regular proof stays regular at exactly the same grade.
The equation has no replacement steps. -/
theorem Generate.regular (c : Generate r t)
    (d : On (specs N) (HeapTypicality.effects N) Regular (.reg μ L r P ε)) :
    On (specs N) (HeapTypicality.effects N) Regular (.reg μ L t P ε) ∧
      On (specs N) (HeapTypicality.effects N) NoReplace (.eqReg L r t P) :=
  Proofs.regular c d

/-- Allow both effect transfers and arbitrary replacements in the input proof. -/
theorem Generate.convert (g : Generate r t)
    (d : On (specs N) (HeapTypicality.effects N) NoInv (.reg μ L r P ε)) :
    Proven (.reg μ L t P ε) ∧ On (specs N) (HeapTypicality.effects N) NoReplace (.eqReg L r t P) :=
  Proofs.convert g d

/-- The changed term has a substitution-stable certificate if it is heap code.
The total typing of the old spelling can have any effect. -/
theorem Generate.producer {Q : Assn (model N) (A :: Addr :: Γ)} {c b : RTm (model N) Γ (.arr A) .reg}
    (g : Generate c b) (hb : HeapCode b)
    (d : On (specs N) (HeapTypicality.effects N) NoInv (.reg .tot (.arr A (freshExit Q) .one) c P ε)) :
    Producer Q b P :=
  Proofs.producer g hb d

/-! ## Recover the old equation via the changed producer -/

section
variable (s : Site N) {b : RTm (model N) s.Γ (.arr s.A) .reg}

/-- An original equation admitting arbitrary weakening and substitution, also as a premise. -/
theorem tracked (g : Generate s.c b) (hb : Producer s.Q b s.P)
    (hl : On (specs N) (HeapTypicality.effects N) NoInv s.left) (hr : Live.Tracked s.right) :
    Live.Tracked s.equation :=
  Proofs.tracked s g hb hl hr

/-- A single target typing of the new producer suffices.
The right endpoint proof may use every inference. -/
theorem substitute (σ : Subst s.Γ Δ) (g : Generate s.c b)
    (hl : On (specs N) (HeapTypicality.effects N) NoInv s.left)
    (hr : Proven (subst (heapSubst N) s.right σ))
    (hb : Proven (({s with c := b} : Site N).target σ ε)) (hn : ε.nb) :
    Proven (subst (heapSubst N) s.equation σ) :=
  Proofs.substitute s σ g hl hr hb hn

/-- Use any producer equation. The separate caller interface and
all other proofs can include active invariance. -/
theorem interface {X : Assn (model N) (s.A :: s.Γ)}
    (he : Proven (.eqReg (.arr s.A X .one) s.c b s.P)) (hx : (freshExit s.Q).Entails X)
    (hk : Proven (.lab .part s.L (.lam s.r) (.arr s.A (X.star s.F.wk) δ)))
    (hr : Proven s.right) (hb : Proven (.reg .tot (.arr s.A (freshExit s.Q) .one) b s.P ε)) (hn : ε.nb) :
    Proven s.equation :=
  Proofs.interface s he hx hk hr hb hn

end

/-- Only a live site lacking this way of changing the producer could obstruct S2. -/
theorem obstruction (o : Obstruction N) {b : RTm (model N) o.site.Γ (.arr o.site.A) .reg}
    (g : Generate o.site.c b) (hl : On (specs N) (HeapTypicality.effects N) NoInv o.site.left) :
    ¬ Producer o.site.Q b o.site.P :=
  Proofs.obstruction o g hl

/-! ## Applications in the caller context -/

section
open Parameters
variable {p : Code N Γ} (a : Call p Δ) {v : RTm (model N) Γ (.arr p.A) .reg} {d e : Fx}

/-- Eliminate parameterized replacement by changing the producer in the actual caller. -/
theorem call (g : Generate p.c v) (h : Producer p.Q v p.P)
    (hl : On (specs N) (HeapTypicality.effects N) NoInv (a.site d e).left)
    (hr : Proven (a.site d e).right) : Proven (a.site d e).equation :=
  Proofs.call a g h hl hr

/-- Given the producer equation, only the caller’s label contract and
the statement typing are needed. No rule restriction on either proof. -/
theorem call_interface (h : Producer p.Q v p.P)
    (he : Live.Tracked (.eqReg (.arr p.A (freshExit p.Q) .one) p.c v p.P))
    (hk : Proven (.lab .part a.L (.lam a.r)
      (.arr p.A (((freshExit p.Q).substS a.args.lift).star a.F.wk) δ)))
    (hr : Proven (a.site d e).right) : Proven (a.site d e).equation :=
  Proofs.call_interface a h he hk hr

/-- Construct both endpoints from the partial typing of the continuation body,
including the necessary reindexings under exhale, generation and inhale. -/
theorem call_body (h : Producer p.Q v p.P)
    (he : Live.Tracked (.eqReg (.arr p.A (freshExit p.Q) .one) p.c v p.P))
    (hk : Live.Tracked (.reg .part a.L.wk a.r (((freshExit p.Q).substS a.args.lift).star a.F.wk) δ)) :
    Proven (a.site d e).equation :=
  Proofs.call_body a h he hk

end

/-! ## When can the last rule itself survive? -/

/-- The syntax of the two compared terms determines the input and output
assertions of every possible final replacement inference. -/
theorem necessary (s : Site N) (h : Step (specs N) (HeapTypicality.effects N) Proven .replace s.equation) :
    ∃ ε : Fx, ε.nb ∧ Proven (.reg .tot (.arr s.A (freshExit s.Q) .one) s.c s.P ε) :=
  Proofs.necessary s h

/-- Exact test with both caller typings at hand. -/
theorem last_iff (s : Site N) (hl : Proven s.left) (hr : Proven s.right) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace s.equation ↔
      ∃ ε : Fx, ε.nb ∧ Proven (.reg .tot (.arr s.A (freshExit s.Q) .one) s.c s.P ε) :=
  Proofs.last_iff s hl hr

/-- The stronger exit is necessary and sufficient for the last inference,
once ordinary substitution of the endpoints is available. -/
theorem last_subst_iff (s : Site N) (σ : Subst s.Γ Δ)
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace (subst (heapSubst N) s.equation σ) ↔
      ∃ ε : Fx, ε.nb ∧ Proven (s.target σ ε) :=
  Proofs.last_subst_iff s σ hl hr

namespace Test

/-- The changed producer can return a live name. -/
theorem certificate : Producer (returnedName N []) (.new (temporary N [])) .emp :=
  Proofs.certificate

/-- The reverse of the unrestricted head typing rule fails even in partial mode. -/
theorem reverse :
    let σ := Subst.ofRen (Ren.wk (Γ := []) (A := Addr))
    let X := LTyR.arr Addr (freshExit ((returnedName N []).substS σ.lift.lift)) Fx.one
    let u := (temporary N []).ren (Ren.wk (A := Addr)).lift
    (∃ ε : Fx, ε.nb ∧ Proven (.reg .tot X (.new u) .emp ε)) ∧
      ∀ m ε, ¬ Proven (.reg m X (.inhale Addr .emp u) .emp ε) :=
  Proofs.reverse

/-- The continuation can mention arbitrary caller parameters. -/
theorem ghost_call (a : Parameters.Call (Test.code N) Δ) {d e δ : Fx}
    (hk : Live.Tracked (.reg .part a.L.wk a.r
      (((freshExit (returnedName N [])).substS a.args.lift).star a.F.wk) δ)) :
    Proven (a.site d e).equation :=
  Proofs.ghost_call a hk

/-- The concrete two-thread caller has a base derivation at the original spelling. -/
theorem parallel :
    Proven ((Test.call N).site .none .none).equation :=
  Proofs.parallel

/-- Every one-address caller of this code fails the last-inference test. -/
theorem no_last (a : Parameters.Call (Test.code N) [Addr]) {d e : Fx} :
    ¬ Step (specs N) (HeapTypicality.effects N) Proven .replace (a.site d e).equation :=
  Proofs.no_last a

end Test
end SSA.BasePreservation.Generation
