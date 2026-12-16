module

public import Silmaril.Machine.MachineIR.Dispatch.Defs
import Silmaril.Machine.SQLiteInt.Thms
import Silmaril.Machine.SQLiteSIMD.Thms
import Silmaril.Machine.SQLiteFP.Thms

public section
namespace Silmaril.Proofs.Machine.MachineIR.Dispatch
open Silmaril.Machine.MachineIR
open Silmaril.Machine.MachineIR.Dispatch

theorem summarize_sound {op : Op} {p : Summary} (h : summarize op = some p) :
    p.eval = op.eval := by
  cases op with
  | bir => cases h; rfl
  | prim i n =>
    simp only [summarize] at h
    split at h
    · rename_i q hi
      cases h
      exact (funext (Silmaril.Machine.SQLiteInt.summarize_sound hi)).symm
    · split at h
      · rename_i q hs
        cases h
        exact (funext (Silmaril.Machine.SQLiteSIMD.summarize_sound hs)).symm
      · obtain ⟨q, hf, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (funext (Silmaril.Machine.SQLiteFP.summarize?_sound hf)).symm

theorem fromBytes_sound {bs : List X86.Byte} {p : Summary} (h : fromBytes bs = some p) :
    ∃ i, decodeExact bs = some i ∧ (∀ s, p.eval s = i.exec bs.length s) ∧
      ∀ b, p = .bir b → Scope.block b = true := by
  obtain ⟨op, hop, hp⟩ := Option.bind_eq_some_iff.mp h
  have hv : validate bs op = true := by simp [validate, hop]
  obtain ⟨i, hi, he, scope⟩ := Silmaril.Machine.MachineIR.validate_sound hv
  refine ⟨i, hi, by rw [summarize_sound hp]; exact he, ?_⟩
  intro b hb
  subst p
  apply scope b
  cases op with
  | bir => cases hp; rfl
  | prim =>
    simp only [summarize] at hp
    split at hp
    · cases hp
    · split at hp
      · cases hp
      · obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hp
        cases bad

end Silmaril.Proofs.Machine.MachineIR.Dispatch
