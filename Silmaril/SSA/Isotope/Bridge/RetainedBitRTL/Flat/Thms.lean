module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Defs
public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Execution

/-! # Flat execution and checked refinement for the retained-Bit fragment -/

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat

open Silmaril.Elgot.ITree (HasTrace)
open Silmaril.Logic.ITree
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source

variable {K L m : Nat}

/-- Erasure keeps the actual entry, written rows and ordered exit indices. -/
theorem encode_erase (t : TableRTL K m) : (encode t).erase = t.direct.source :=
  Proofs.encode_erase t

theorem encode_typed (t : TableRTL K m) :
    (encode t).HasType (.snoc .nil Bit) (fun _ => Bit) (fun _ => Bit) :=
  Proofs.encode_typed t

theorem admit_iff {g : Code K m} {t : TableRTL K m} :
    admit? g = some t ↔ encode t = g :=
  ⟨Proofs.admit_sound, fun h => h ▸ Proofs.admit_encode t⟩

/-- Equality of whole weak trees keeps pending requests, each reply
continuation, and returns carrying the original exit ordinal and payload. -/
theorem run_eq_named {g : Code K m} {t : TableRTL K m}
    (h : admit? g = some t) (b : Bool) : run g b = RetainedBitRTL.run t.written b :=
  Proofs.run_eq_named h b

theorem run_eq_source {g : Code K m} {t : Table K m} {r : TableRTL K m}
    (h : admit? g = some r) (source : raise? t = some r) (b : Bool) :
    run g b = Source.runAt t t.start b :=
  (run_eq_named h b).trans (run_eq_raised source b)

theorem ofNamed_run {named : Graph K m} {g : Code K m}
    (h : ofNamed? named = some g) (b : Bool) : run g b = RetainedBitRTL.run named b := by
  obtain ⟨t, accepted, rfl⟩ := Option.map_eq_some_iff.mp h
  exact RetainedBitRTL.admit_sound accepted ▸ run_eq_named (admit_iff.mpr rfl) b

theorem ofSource_run {t : Table K m} {g : Code K m}
    (h : ofSource? t = some g) (b : Bool) : run g b = Source.runAt t t.start b := by
  obtain ⟨r, accepted, rfl⟩ := Option.map_eq_some_iff.mp h
  exact run_eq_source (admit_iff.mpr rfl) accepted b

/-- The flat sentence uses the same handled-trace institution and sees the
native runs of the actual checked flat inputs. -/
theorem compare_iff_valid {g : Code K m} {h : Code L m} {t : TableRTL K m} {u : TableRTL L m}
    (left : admit? g = some t) (right : admit? h = some u) :
    compare? g h = some true ↔ ∀ M : Model.{0,0} Source.Handled.signature.toSignature,
      ∀ b, TraceInstitution.Sat M (translate g h b) := by
  simpa [compare?, left, right, translate, RetainedBitRTL.translate,
    run_eq_named left, run_eq_named right,
    RetainedBitRTL.compare_eq_of_admit (admit_written t) (admit_written u)] using
    RetainedBitRTL.compare_iff_valid (admit_written t) (admit_written u)

/-- A returned worklist witness distinguishes the two native flat trees. -/
theorem counterexample_trace {g : Code K m} {h : Code L m} {w : Witness m}
    (found : counterexample? g h = some w) :
    HasTrace (run g w.input) (trace w.word w.observation.outcome) ∧
      ¬ HasTrace (run h w.input) (trace w.word w.observation.outcome) :=
  Proofs.counterexample_trace found

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat
