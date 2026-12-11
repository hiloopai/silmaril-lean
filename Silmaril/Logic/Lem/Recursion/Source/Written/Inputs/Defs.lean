module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Read
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms

/-! # Written recursion at the primitive inputs of one checked extension -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs
open Core Elaboration Development Reconstruction.Expression
open Curried (Dispatch Parameters Parts Rule)
open Lem.Standard.Denotation.Whole (Meaning)
variable {w v : World} {s : Scope} {b : Binding} {ps : List String} {a : Ty ps.length}

/-- The embedding of the old symbols is just as important as the
fresh scheme. Frame equality alone does not identify that embedding. -/
def Added (w : World) (v : Elaboration.Frame) (f : Hom w.frag v.frag) (k : Elaboration.Key) : Prop :=
  w.lookup k = none ∧ (v.bodyAt k).isSome ∧ ∃ sc, (v.lookup k).map Sigma.fst = some sc ∧
    HEq f (Hom.left : Hom w.frag (w.frag.sum (Elaboration.single sc)))

/-- Preserve the behavior of a lexical cons when the checker could
certify its implementation. The laws for data and lists are separate. -/
def Constructors (w : World) (M : Interpretation w.frag) : Prop :=
  ∀ c : Spine.Ordered.Scoped w.frame, @Spine.Ordered.Constructor _ M.types c.sym M.terms

/-- The table is read from the installed symbol at every type
assignment. Any independently realized profile for these rows works. -/
def RealizedRows (v : Elaboration.Frame) (s : Scope) (b : Binding) (pre : List String)
    (d : Dispatch w ps a) (M : Interpretation w.frag) (N : Interpretation v.frag) : Prop :=
  letI := M.types
  ∃ (c : v.frag.Const ⟨ps.length, a⟩) (T : Model (Spine.decl a)),
    v.lookup (s.key (Source.name b)) = some ⟨_, c⟩ ∧
    (∀ δ, HEq (N.terms _ c δ) (T _ .fresh δ)) ∧
    (M.terms.reduct w.data = Data.model → M.terms.reduct w.lists = Lists.model → Constructors w M →
      ∀ (q : Parameters (ps := ps) b pre a) (r : Parts s d), d.Equations M.terms T ∧
        ∀ m, (∀ δ, Realizes M.terms δ r.code r.ok (m δ)) → r.Equation q M.terms m T)

/-- A simultaneous or ranked primitive retains its certified least
solution. At a curried rule quantify over all recoveries, including
the one that authorized the exact operand trees in RowAligned. -/
def meaning (t : Surface.Target) : Meaning (Curried.all t) :=
  fun {w v} {e} {s src pub} x N =>
    ((Written.Aligned t x ∨ Curried.RankedBody.Aligned t x) ∧
      N = runtime v ∧ N.reduct e.hom = runtime w) ∨
    (Curried.RowAligned t x ∧ ∀ {ts b pre ps a} {d : Dispatch w ps a} {T},
      src.val = .value (.recursive ts [b]) → Rule w s b pub v.frame pre d T →
      RealizedRows v.frame s b pre d (N.reduct e.hom) N)

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs
