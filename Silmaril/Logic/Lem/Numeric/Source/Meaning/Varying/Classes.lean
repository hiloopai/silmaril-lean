module

public import Silmaril.Logic.Lem.Numeric.Class.Whole.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Equations
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Classes

/-! # Length-qualified families in varying lexical and target models -/

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Source (Signature Locals ctx)
open Source.Meaning.Varying (Incoming atModel Reads payloads)
open Core (TypeModel TyEnv)
open Elaboration (World Namespace)
variable {s : Signature} {w : World} {notes : List Note} {ns : Namespace} {ds : List (Need s)}
  {ν : Assignment s.params.sizes.length} {T : TypeModel} (hd : w.types = Vector.types T)
  (ok : Satisfies s.scheme.ranges ν) {ls : Locals s} {a k : s.params.Ty} {e : Surface.ExprNode}
  {t : Expr w.frag s.scheme.ranges (ctx ls) a}

/-- Each head retains its installed symbol, evaluated sizes, and
arguments indexed by the required class and width. -/
theorem reads_varying (h : Source.LowersIn (resolution w notes ns ds) ls e t k) :
    Reads (w := w.frame) hd ns ok (fun _ => True)
      (fun M => Form.value (ns := ns) (notes := notes) (ds := ds) (ok := ok) (atModel (w := w.frame) hd M))
      ls e t :=
  Proofs.reads_varying hd ok h

variable {scope : Elaboration.Scope} {x : String} {rhs : Surface.Expr} (b : Body w notes scope x rhs)
    {raw : Surface.ExprNode} (outer : Source.Whole.Outer raw rhs.val)

include outer in
/-- Use `Source.Whole.Outer.binding` to read the original operand.
The model varies after the reader has chosen all its trees. -/
theorem source_varying :
    ∃ (a : Class.Whole.Inside scope b.sig raw rhs.val)
      (ys : Source.Whole.Trees w.frame scope.visible raw (Class.Whole.family w notes b.inhabited a)),
      ∀ M : Incoming w.frame, (∀ ν ok, payloads w.frame M ν ok b.checked.term) →
        Class.Whole.value hd a ys M = b.sig.lower.scheme.denote (atModel (w := w.frame) hd M) b.term :=
  Proofs.source_varying hd b outer

open Source.Meaning.Varying (equation compiled_iff data pull)
open Silmaril.Inst (Institution Comorphism)
universe u z
variable {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B}
    {v : Elaboration.Frame} {G : Core.Fragment}

/-- Equations for the actual export at the canonical key. The
original RHS is independent of the target and of both tables. -/
theorem equations_varying_iff (out : Source.Whole.Export T v (scope.key x) b.sig.lower)
    (E : Development.Target.EquationCompiler c) (V : Core.Hom Vector.fragment w.frag)
    (before : Core.Hom w.frag G) (after : Core.Hom v.frag G)
    (N : B.Mod (c.sig G)) (M : @Core.Model (Vector.types T) G)
    (reduct : c.mod _ N = ⟨_, M⟩)
    (ops : data w.frame (pull (w := w.frame) hd before M))
    (vec : @Core.Model.reduct (Vector.types T) _ _ (V.comp before) M = Vector.model T)
    (nums : ∀ ν ok, payloads w.frame (pull (w := w.frame) hd before M) ν ok b.checked.term) :
    (∀ ν ok, (B.I.obj _).Sat N (equation (w := w.frame) E out b.term V before after ν ok)) ↔
      out.value (pull out.types after M) = Class.Whole.value hd (source_varying hd b outer).choose
        (source_varying hd b outer).choose_spec.choose (pull (w := w.frame) hd before M) := by
  rw [(source_varying hd b outer).choose_spec.choose_spec _ nums]
  exact compiled_iff (w := w.frame) E out b.term hd V before after N M reduct ops vec

end Silmaril.Logic.Lem.Numeric.Class.Qualified
