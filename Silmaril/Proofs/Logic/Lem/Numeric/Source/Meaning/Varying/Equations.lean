module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Targets

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
open Core (TypeModel Fragment Hom Model)
open Elaboration (Frame)
open Development.Target (EquationCompiler)
open Silmaril.Inst (Comorphism Institution)

universe u z
variable {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B}
  {T : TypeModel} {w v : Frame} {G : Fragment}
  {sig : Signature} {key : Elaboration.Key}

theorem compiled_iff (E : EquationCompiler c) (out : Whole.Export T v key sig)
    (term : sig.scheme.Body w.frag) (hd : w.types = Vector.types T)
    (V : Hom Vector.fragment w.frag) (before : Hom w.frag G) (after : Hom v.frag G)
    (N : B.Mod (c.sig G)) (M : @Model (Vector.types T) G)
    (reduct : c.mod G N = ⟨_, M⟩)
    (ops : data w (pull hd before M))
    (vec : @Model.reduct (Vector.types T) _ _ (V.comp before) M = Vector.model T) :
    (∀ ν ok, (B.I.obj (c.sig G)).Sat N (equation (w := w) E out term V before after ν ok)) ↔
      out.value (pull out.types after M) = sig.scheme.denote (atModel hd (pull hd before M)) term := by
  let _ := Vector.types T
  let sc := sig.scheme
  let ds := sc.definitions w.data V term
  have faithful : (M.reduct before).reduct w.data = Core.Data.model := (pull_data hd before M).mp ops
  rw [at_pull, ← Scheme.denote_compile ⟨w.data, faithful⟩ ⟨V, vec⟩]
  change _ ↔ sc.valuesEquiv _ ((atModel out.types (pull out.types after M)).reduct out.hom) =
    sc.valuesEquiv _ (ds.model (M.reduct before))
  rw [at_pull, (sc.valuesEquiv _).injective.eq_iff]
  let mapped : Core.Definitions G sc.fragment := fun t r => (ds t r).map before
  have law := sc.equations_iff E (out.hom.comp after) N mapped
  rw [reduct] at law
  refine law.trans ?_
  have eq : mapped.model M = ds.model (M.reduct before) := by
    funext s r δ
    exact Core.Term.eval_map before M δ (ds s r) (fun j => j.elim0)
  rw [eq]; rfl

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
