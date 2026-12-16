module

public import Silmaril.SSA.BlockSyntax.CSL.Thms
import Silmaril.SSA.BlockSyntax.Checks
import Silmaril.SSA.BlockSyntax.HoareChecks

/-! # Checked clients for scheduled programs and open assertions -/

namespace Silmaril.SSA.BlockSyntax

open _root_.SSA SSA.Nom SSA.Ref
open scoped ProdAlg
open TypedHoare.Concurrent (logic refined entry exit)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (T : ThrModel I) (A : S.Ty) (P Q F : CAssn T [A])

example : (csl%{} : CAssn T [A]) = Assn.emp := rfl
example : csl%{P} = P := rfl
example : csl%{P, Q, F} = (P.star Q).star F := rfl
example : csl%{P, csl%{Q, F}} = P.star (Q.star F) := rfl

-- An open thread has the worker handle before it joins.
example (hw : NomSepAlg.W1 𝔸 W) (Q : FmlIn T [.base T.tid, A])
    (F : CAssn T [.base T.tid, A]) :
    csl_open_partial% using (Concurrent.backend T) {
      ^wait(%worker : .base T.tid, %saved : A) : A =>
        requires (fun t => csl%{handle (.var t) Q, F})(%worker);
        () = Concurrent.join(%worker);
        yield %saved;
        ensures (fun v => csl_return%[Fx.one] { returns .var v; owns Q.assn, F })(%saved)
    } :=
  Concurrent.join_yield hw .z (.s .z) Q F Fx.one

-- The empty resource owns no obligation token. The root requires one.
example : entry (csl%{} : CAssn T [A]) = ∅ := Concurrent.entry_emp T [A]

example (H : Assn I [A]) (γ : I.env [A]) (w : W) :
    (γ, w) ∈ entry csl%{obsA T [A] ⊤ ∅, liftA T H} ↔ w ∈ H.sat γ := by
  rw [Concurrent.entry_lift]
  rfl

-- Condition the post on the actual immutable input and keep arbitrary resources.
example [Nonempty T.Fml] (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W) :
    ssa_partial%[logic (refined T)] using (Concurrent.backend T) {
      ^entry(%x : A) : A =>
        requires (entry P)();
        yield %x;
        ensures (fun y : Var [A] A => exit (csl_return%[Fx.one] { returns .var y; owns P }))(%x)
    } :=
  TypedHoare.Concurrent.of_valid _ he hw (Concurrent.yield_valid .z P Fx.one).forget le_rfl

open Silmaril.Logic.Hoare.Typed

-- Select the registered logic by the concrete model, without fixing it globally.
private noncomputable abbrev frontend := refined (Std.thr ℕ)

example : ssa_total%[logicFor frontend.program (TypedHoare.Concurrent.model frontend)] {
    requires entry (Cell.before ℕ); Cell.program ℕ; ensures exit (Cell.after ℕ)
  } := Cell.total ℕ

example : entry (Cell.before ℕ) ≤
    wp (logic (refined (Std.thr ℕ))) (Cell.program ℕ) (exit (Cell.after ℕ)) :=
  total_iff_le_wp.mp (Cell.total ℕ)

example : (Cell.before ℕ).Entails (TypedHoare.Open.wp (Cell.program ℕ) (Cell.after ℕ)) :=
  TypedHoare.Open.total_iff.mp (Cell.open_valid ℕ)

-- Same representation of names in the standard model, distinct object types.
#guard_msgs (drop info) in
#check_failure ssa%[Concurrent.backend (Std.thr ℕ)] {
  ^entry(%lock : .base .lck) : .unit =>
    () = Concurrent.join(%lock);
    finish Concurrent.done()
}

#guard_msgs (drop info) in
#check_failure csl%{True}

#guard_msgs (drop info) in
#check_failure csl%{P, (F.wk : CAssn T [A, A])}

end Silmaril.SSA.BlockSyntax
