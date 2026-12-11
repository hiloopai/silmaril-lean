module

public import Silmaril.Logic.Lem.Numeric.Class.Meaning
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Proofs
open Elaboration (World Rules NoteMap Extension Key)
open Core (Hom Model TypeModel)
variable {w v z : World} {c : Header} {r : Rules} {m : NoteMap Note r.Note} {is : List c.Index}

theorem selectors (h : Selectors c m w is v) :
    ∃ f : Extension w v, ∀ i ∈ is, ∃ g : Hom (c.selector i).fragment v.frag,
      v.familyAt (c.key i) = some ⟨0, 1, c.selector i, g⟩ ∧
      @Model.reduct w.types _ _ g (v.runtimeAt f.types_eq) = @Header.meaning w.types c i := by
  induction h with
  | nil w hr => exact ⟨.note w _, by simp⟩
  | cons w hr i _ fresh _ ih =>
    obtain ⟨tail, old⟩ := ih
    let b := c.batch i w
    let after := (Extension.note (w.install b) (w.noteOf hr (m.put (.method c i)))).comp tail
    let f := (Extension.install w b (by simp [hr])).comp after
    refine ⟨f, List.forall_mem_cons.mpr ⟨?_, old⟩⟩
    have found := Elaboration.World.install_family b fresh
      (a := ⟨0, 1, c.selector i, Hom.id _⟩) (by simp [b, Header.batch])
    exact ⟨Hom.right.comp after.hom, after.family found, b.agreement after⟩

variable (a : Instance) (hr : w.rules = some r) (key : Key) (xs : a.Terms w)

theorem factory (f : Extension (a.add w hr m key xs) z) :
    letI := w.types
    ∃ sym : z.frag.Const (a.cls.factory a.width), z.lookup key = some ⟨_, sym⟩ ∧
      ∀ (δ : Core.TyEnv 0) j, Classes.Dictionary.get δ (z.runtimeAt f.types_eq _ sym δ) j =
        (xs j).value w.runtime δ := by
  let v := a.add w hr m key xs
  let e : Elaboration.Entry v.frag := ⟨a.cls.factory a.width, .inr .fresh⟩
  have got : v.lookup key = some e := by simp [v, Instance.add, World.prepend, World.extend, e]
  refine ⟨_, f.lookup got, fun δ j => ?_⟩
  have H := congrFun (congrFun (congrFun f.runtime_reduct _) e.2) δ
  let _ := w.types
  exact (congrArg (fun d => Classes.Dictionary.get δ d j) H).trans (a.field_value w (by simp [hr]) xs δ j)

end Silmaril.Logic.Lem.Numeric.Class.Proofs
