module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Targets

import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Equations

/-! # Target equations characterize the original lexical computation -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Core (TypeModel Fragment Hom Model)
open Elaboration (Frame Scope)
open Development.Target (EquationCompiler)
open Silmaril.Inst (Comorphism Institution)

universe u z
variable {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B}
  {T : TypeModel} {w v : Frame} {G : Fragment}
  {sig : Signature} {key : Elaboration.Key}

/-- Characterize the symbolic right-hand side using the two actual
inclusions and the checked operation basis. -/
theorem compiled_iff (E : EquationCompiler c) (out : Whole.Export T v key sig)
    (term : sig.scheme.Body w.frag) (hd : w.types = Vector.types T)
    (V : Hom Vector.fragment w.frag) (before : Hom w.frag G) (after : Hom v.frag G)
    (N : B.Mod (c.sig G)) (M : @Model (Vector.types T) G)
    (reduct : c.mod G N = ⟨_, M⟩)
    (ops : data w (pull hd before M))
    (vec : @Model.reduct (Vector.types T) _ _ (V.comp before) M = Vector.model T) :
    (∀ ν ok, (B.I.obj (c.sig G)).Sat N (equation (w := w) E out term V before after ν ok)) ↔
      out.value (pull out.types after M) = sig.scheme.denote (atModel hd (pull hd before M)) term :=
  Proofs.compiled_iff E out term hd V before after N M reduct ops vec

variable
  {s : Scope} {x : String} {b : Surface.Binding Surface.Expr} {rhs : Surface.Expr}
  (a : Definition T s x b rhs v w) (E : EquationCompiler c)
  (V : Hom Vector.fragment w.frag) (before : Hom w.frag G) (after : Hom v.frag G)

/-- Necessary and sufficient for the chosen operand forest. Use
`Development.Target.hol`, `.hol4 V` or `.isabelle` on the common
signature. No agreement on the output or imported families is assumed. -/
theorem Definition.equations_iff (N : B.Mod (c.sig G)) (M : @Model (Vector.types T) G)
    (reduct : c.mod G N = ⟨_, M⟩)
    (ops : data w (pull a.binding.types before M))
    (vec : @Model.reduct (Vector.types T) _ _ (V.comp before) M = Vector.model T)
    (nums : ∀ ν ok, payloads w (pull a.binding.types before M) ν ok a.term) :
    (∀ ν ok, (B.I.obj (c.sig G)).Sat N (equation (w := w) E a.binding.output a.term V before after ν ok)) ↔
      a.binding.Computes a.trees (pull a.binding.types before M) (pull a.binding.output.types after M) := by
  rw [Whole.Binding.Computes, a.agrees _ ops nums]
  exact compiled_iff E a.binding.output a.term a.binding.types V before after N M reduct ops vec

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
