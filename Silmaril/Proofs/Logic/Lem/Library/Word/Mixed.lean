module

public import Silmaril.Logic.Lem.Library.Word.Mixed.Defs
import all Silmaril.Logic.Lem.Library.Word.Mixed.Defs

public section
namespace Silmaril.Logic.Lem.Library.Word.Mixed.Proofs
open Core Elaboration Shallow

-- Share the reduction of the linker across all four lookups.
set_option maxRecDepth 60000 in
private theorem table (b : Backend) :
    ((value b false (name false false), value b false (name false true)),
     (value b true (name true false), value b true (name true true))) =
    ((some (operation false false), some (operation false true)),
     (some (operation true false), some (operation true true))) := by
  cases b <;> lem_rfl

theorem value_eq (b : Backend) (wide sign : Bool) : value b wide (name wide sign) = some (operation wide sign) := by
  obtain ⟨narrow, widen⟩ := Prod.mk.inj (table b)
  cases wide <;> cases sign
  · exact (Prod.mk.inj narrow).1
  · exact (Prod.mk.inj narrow).2
  · exact (Prod.mk.inj widen).1
  · exact (Prod.mk.inj widen).2

theorem targets (b : Backend) (wide sign : Bool) :
    ∃ (d : Dev b) (x : Shallow.Value d ["Client", name wide sign] (scheme wide)),
      Clients.link dimindex b client.val = .ok d ∧ Targets d wide sign x := by
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp (value_eq b wide sign)
  obtain ⟨x,_,hx⟩ := Option.map_eq_some_iff.mp h
  refine ⟨d,x,?_,?_⟩
  · cases e : Clients.link dimindex b client.val <;> simp_all [Except.toOption]
  let _ := dimindex.types .unit
  let M := d.world.runtimeAt d.files.extension.types_eq
  let r : Ref d.world.frag 0 := ⟨scheme wide, x.symbol, Ty.param⟩
  have v : HEq (r.eval M Fin.elim0) (operation wide sign) := by
    have h₁ : HEq (r.eval M Fin.elim0) (x.apply Fin.elim0) := cast_heq _ _
    exact h₁.trans ((cast_heq _ _).symm.trans (heq_of_eq hx))
  unfold Targets
  dsimp only
  constructor
  · intro V
    rw [HOL4.FromLem.Family.read_eq]
    exact v
  · erw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply]
    exact v

end Silmaril.Logic.Lem.Library.Word.Mixed.Proofs
