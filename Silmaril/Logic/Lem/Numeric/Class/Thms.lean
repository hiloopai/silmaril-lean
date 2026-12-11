module

public import Silmaril.Logic.Lem.Numeric.Class.Meaning
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Class.Transport

/-! # Interpretation of the installed selectors and instance dictionaries -/

public section
namespace Silmaril.Logic.Lem.Numeric.Class
open Core (Hom Model TyEnv)
open Elaboration (World Namespace Extension Rules NoteMap Key)
open Reconstruction.Expression (Forms Site Condition Handler Realizes)
variable {w v z : World} {r : Rules} {m : NoteMap Note r.Note} {c : Header} {is : List c.Index}

theorem Selectors.conservative (h : Selectors c m w is v) : Nonempty (Extension w v) :=
  ⟨(Proofs.selectors h).choose⟩

/-- Agreement of the *whole* selector family, including width zero.
No previous class instance or distinguished input dictionary is required. -/
theorem Selectors.realized (h : Selectors c m w is v) (f : Extension w v) :
    ∀ i ∈ is, ∃ g : Hom (c.selector i).fragment v.frag,
      v.familyAt (c.key i) = some ⟨0, 1, c.selector i, g⟩ ∧
      @Model.reduct w.types _ _ g (v.runtimeAt f.types_eq) = @Header.meaning w.types c i :=
  (Proofs.selectors h).choose_spec

namespace Instance
variable (a : Instance) (hr : w.rules = some r) (key : Key) (xs : a.Terms w)
  (f : Extension (a.add w hr m key xs) z)

/-- The same fresh symbol retains all fields, even after another
module overrides which instance clients select. -/
theorem imported :
    letI := w.types
    ∃ sym : z.frag.Const (a.cls.factory a.width), z.lookup key = some ⟨_, sym⟩ ∧
      ∀ (δ : TyEnv 0) j, Classes.Dictionary.get δ (z.runtimeAt f.types_eq _ sym δ) j = (xs j).value w.runtime δ :=
  Proofs.factory a hr key xs f

/-- For a reading of each normalized source binding, the selected
field equals the direct meaning of that tree. The mixed language
needs its local realization laws at the preceding world. -/
theorem source {ns : Namespace} {X : Forms []} {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
    (ys : ∀ i, Reconstruction.Expression.Read.Result w ns code ok [] Fin.elim0 (a.bodies i).val (xs i))
    (δ : TyEnv 0) (μ : Handler X (@Site.Value [] w.types δ))
    (valid : letI := w.types; Realizes (ps := []) w.runtime δ code ok μ) :
    letI := w.types
    ∃ sym : z.frag.Const (a.cls.factory a.width), z.lookup key = some ⟨_, sym⟩ ∧
      ∀ j, Classes.Dictionary.get δ (z.runtimeAt f.types_eq _ sym δ) j =
        (ys j).tree.denote (ps := []) w.runtime δ μ (fun i => i.elim0) := by
  obtain ⟨sym, found, eq⟩ := a.imported hr key xs f
  have on : w.rules.isSome := by rw [hr]; rfl
  exact ⟨sym, found, fun j => (eq δ j).trans (congrFun ((ys j).eval (w.dataLaw on) (w.listsLaw on) valid) _)⟩

end Instance
end Silmaril.Logic.Lem.Numeric.Class
