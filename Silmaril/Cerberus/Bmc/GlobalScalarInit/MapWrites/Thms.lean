module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.InitializerMapWrites

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites

open CoreAdapter (Path)
open Preexec.ActionMap.Writes (roles)

/-- The initializer's two successful, distinct occurrence emissions yield
separate map entries after the global order phase. No final binding is an
input. The thread arguments stand for the pin's initial and current TIDs. -/
theorem initializer_roles (emit : Path → Option Nat) (initialTid tid : Int) (a b : Nat)
    (ha : emit (Stage.path .create) = some a) (hb : emit (Stage.path .store) = some b) (nd : a ≠ b) :
    ∃ m, initializer emit initialTid tid = some m ∧ roles m a = some ⟨a,initialTid⟩ ∧
      roles m b = some ⟨b,tid⟩ :=
  initializerProof emit initialTid tid a b ha hb nd

end Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites
