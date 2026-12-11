module

public import Silmaril.Logic.Lem.Datatype.Source.Whole.Defs

/-! # Characterizing a checked, matching datatype installation -/

public section
namespace Silmaril.Logic.Lem.Datatype.Source.Whole
open Elaboration Reconstruction.Whole

variable {P : Adapter.Prepared} {w v : World} {s : Scope} {l : Surface.Span}
    {ds : List Surface.TypeDef} {pub : Publication}

/-- Size and type parameters belong to the allocated signatures.
No expression body can be supplied, dropped or left untyped. -/
theorem unique_plan (b : Plan ⟨l, .types ds⟩) : b = Fin.elim0 :=
  funext fun i => Fin.elim0 i

/-- Authorization and provision come from the checked script. Requiring
a matching installation adds exactly the original datatype declaration
law, including the constructor equations in the successor world. -/
theorem checked_match_iff (f : Extension w v) :
    (Row.install (s := s) (d := ⟨l, .types ds⟩) (p := pub) f).Checked ∧
      (∃ x : Installation (Datatypes.contract P) f s ⟨l, .types ds⟩ pub, Datatypes.law P x) ↔
    Reconstruction.Authorized w v s ⟨l, .types ds⟩ pub ∧ pub.provided s w v ∧
      Adapter.Declaration P w.frame s ⟨l, .types ds⟩ pub v.frame :=
  ⟨fun ⟨⟨a, p⟩, _, m⟩ => ⟨a, p, m (.id v)⟩,
    fun ⟨a, p, h⟩ => ⟨⟨a, p⟩, Datatypes.certificate f h⟩⟩

theorem after {f : Extension w v} {z} (tail : Extension v z)
    {x : Installation (Datatypes.contract P) f s ⟨l, .types ds⟩ pub} (m : Datatypes.law P x) :
    ∃ a : Adapter.Assigned P s ds, pub = a.pub ∧ a.Meaning z.frame := by
  obtain ⟨_, _, _, eq, a, same, ok⟩ := m tail
  cases Surface.DeclNode.types.inj eq
  exact ⟨a, same, ok⟩

theorem rule {r} {d : Surface.Decl} (hr : w.rules = some r)
    (auth : Reconstruction.Authorized w v s d pub) :
    r.declaration w.frame s d pub v.frame ∨ ∃ cs, r.declarationStep w.frame s d pub v.frame cs := by
  obtain ⟨_, eq, ok⟩ := auth
  cases Option.some.inj (hr.symm.trans eq)
  exact ok.imp_right (fun ⟨cs, step, _⟩ => ⟨cs, step⟩)

theorem owns {r} (g : Adapter.Governed P r ds) : Owns P r (.install s ⟨l, .types ds⟩ pub) :=
  fun _ _ hr auth => g _ _ _ _ _ (rule hr auth)

end Silmaril.Logic.Lem.Datatype.Source.Whole
