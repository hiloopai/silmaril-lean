module

public import Silmaril.Logic.Lem.Numeric.Class.Whole.Factory

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Whole.Factory.Proofs
open Elaboration (World Scope Publication Extension)
open Classes.Reconstruction.Declarations (Added key)
variable {t : Surface.Target} {w v : World} {f : Extension w v}
  {s : Scope} {d : Surface.Decl} {pub : Publication}
  {a : Standard.Prepared t} {hr : w.rules = some (policy a)} {hd : w.types = a.types}

private theorem stored {k q b} (h : Added w k q b f) :
    letI := w.types
    ∃ c : v.frag.Const q, v.lookup k = some ⟨q, c⟩ ∧ v.runtimeAt f.types_eq q c = b.value w.runtime := by
  cases h
  exact ⟨.inr .fresh, by simp [World.prepend, World.extend], rfl⟩

theorem agrees (g : Table a hr hd f s d pub) : g.Agrees := by
  let _ := w.types
  obtain ⟨sym, found, eq⟩ := stored g.added
  have on : w.rules.isSome := by simp [hr]
  refine ⟨sym, found, fun δ i => ?_⟩
  rw [eq, Instance.field_value _ _ on]
  exact (g.rows i).agrees (Development.runtime w) (language a hr hd).runtime ⟨w.dataLaw on, w.listsLaw on⟩ δ

variable (g : Table a hr hd f s d pub)
  (P : Development.InstallPolicy) (C : Development.Contract w.frag)
  {z : World} (tail : Extension v z) (N : Core.Interpretation z.frag)
  (ok : N ∈ (Development.follow P (f.comp tail) C).admitted)

include ok in
private theorem added {k q b} (h : Added w k q b f) :
    letI := N.types
    ∃ c : z.frag.Const q, z.lookup k = some ⟨q, c⟩ ∧
      N.terms q c = b.value (N.terms.reduct (f.comp tail).hom) := by
  cases h with
  | mk _ note =>
    obtain ⟨found, eq⟩ := Development.after_definition P C b ((Extension.note (w.extend k q b) note).comp tail) ⟨N, ok⟩
    exact ⟨_, found, eq⟩

include ok in
theorem equation : g.Equation tail N :=
  added P C tail N ok g.added

include ok in
theorem denotes (basis : (language a hr hd).Basis s.visible (N.reduct (f.comp tail).hom))
    (ops : Classes.Reconstruction.Declarations.Builtins w (N.reduct (f.comp tail).hom)) :
    g.Denotes tail N basis := by
  let _ := N.types
  obtain ⟨sym, found, eq⟩ := equation g P C tail N ok
  refine ⟨sym, found, fun δ i => ?_⟩
  let M := N.terms.reduct (f.comp tail).hom
  erw [eq, Instance.body, Core.Term.value, Classes.Dictionary.get_pack M δ _ w.data ops.1]
  exact (g.rows i).agrees (N.reduct (f.comp tail).hom) basis ops δ

end Silmaril.Logic.Lem.Numeric.Class.Whole.Factory.Proofs
