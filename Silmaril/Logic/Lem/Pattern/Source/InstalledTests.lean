module

import Silmaril.Logic.Lem.Pattern.Source.Installed
import Silmaril.Logic.Lem.Pattern.Source.Standard
import Silmaril.Logic.Lem.Pattern.Linker.Standard.Thms
import Silmaril.Logic.Lem.Shallow.Targets
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A guarded list let after a later import -/

namespace Silmaril.Logic.Lem.Pattern.Source.InstalledTests
open Core Elaboration Reconstruction.Expression
open scoped Shallow

private def files := lem_files% [
  "base.lem" => "val second : bool let second = let [x;y] = [false;true] in y",
  "use.lem" => "import Base module B = Base let client = B.second"]
private def d := lem_standard% files .hol
private def w := d.development.world
private def p := d.prepared
private theorem hr : w.rules = some p.rules := d.development.files.extension.rules_eq
private theorem hd : w.types = p.types := d.development.files.extension.types_eq
private def sig : Elaboration.Signature := ⟨[],.bool⟩
private def v := lem_export% d.development ["Use", "B", "second"] sig.scheme
private def saved : Body w.frag sig.scheme := v.saved (by lem_rfl)
private def source? := d.development.files.jobs.findSome? fun
  | .definition k ns _ rhs => if k = v.key then some (ns,rhs) else none
  | _ => none
private def src := source?.get (by lem_rfl)
private def checked? := (checkBodyGroup 24 w (p.hooks.runGroup w hr hd) src.1 sig src.2).toOption
private def check := checked?.get (by lem_rfl)

private theorem same : check.term = saved := by lem_rfl
private theorem need : Linker.needsStep src.2.val :=
  by lem_show ((none : Option (Surface.Name × Surface.Expr)) = none); rfl
private theorem source_origin : Linker.Origin p.patterns w src.1 [] [] Fin.elim0 src.2.val .bool saved.erase :=
  same ▸ Linker.origin_in check.lowers hr (.standard p (.here need)) need

example : v.apply Fin.elim0 = true := by lem_rfl
example : (Read.read w src.1 _ _ (standard p (.refl _) w hr hd src.1 [] p.hooks).step
    24 [] Fin.elim0 src.2.val saved).isNone = true := by lem_rfl

private theorem atBool {u : World} {D : TypeModel} (e : u.types = D) (t : Body u.frag ⟨0,.bool⟩) :
    @Term.value _ D _ _ (u.runtimeAt e) t Fin.elim0 = @Term.value _ u.types _ _ u.runtime t Fin.elim0 := by
  cases e
  rfl

-- Agreement on the children suffices even though the pattern cannot hit on [].
example : ∃ (u : World) (f : Extension u w) (lib : Linker.Imports u.frame) (ev : p.patterns.Evidence u.frame)
    (cs : List (Premise u.frag []))
    (tag : Form (p.patterns.resolver ev lib src.1 []) ⟨[],Fin.elim0,src.2.val,.bool⟩ (fun i => site (cs.get i))),
    strict tag (fun i => (cs.get i).term) ∧
    (letI := u.types
     ∀ (children : ∀ i, (site (cs.get i)).Value Fin.elim0),
       (∀ i, children i = ((cs.get i).term.map f.hom).eval (w.runtimeAt f.types_eq) Fin.elim0) →
       meaning Fin.elim0 tag children (fun i => i.elim0) = true) := by
  obtain ⟨u,f,lib,ev,cs,tag,h,_,law⟩ := origin source_origin
  refine ⟨u,f,lib,ev,cs,tag,h,fun children agree => ?_⟩
  rw [← law Fin.elim0 children agree]
  exact (atBool f.types_eq saved).trans (by lem_rfl)

end Silmaril.Logic.Lem.Pattern.Source.InstalledTests
