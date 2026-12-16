module

public import Silmaril.Dwarf.Bindings.Transfer.Defs
public import Silmaril.Dwarf.Bindings.Sections.Thms
import Silmaril.Proofs.Dwarf.Bindings.Transfer

/-! # Call-time evidence for DWARF 5 targets and arguments -/

public section
namespace Silmaril.Dwarf.Bindings.Transfer

variable {s : Snapshot} {t : Info.Target} {site : CallSite}

theorem scalar_sound {a : Info.Attribute} {v : Nat} (ok : scalar s t a = .ok v) :
    ScalarTrue s t a v :=
  Proofs.Dwarf.Bindings.Transfer.scalar_sound ok

theorem recoverCallee_sound {o : CallOrigin} {c : Callee}
    (ok : recoverCallee s t o = .ok c) : CalleeTrue s t o c :=
  Proofs.Dwarf.Bindings.Transfer.recoverCallee_sound ok

theorem formal_sound {cat : Info.Catalog} {id : DieId}
    (ok : formal cat t = .ok (some id)) :
    ∃ a r f, t.die.attribute 0x80 = some a ∧ a.reference? = some r ∧
      Info.Resolved cat t.owner.header.id r f ∧ f.owner.header.id.space = .info ∧
      f.die.tag = 0x05 ∧ Projection.identity f = id :=
  Proofs.Dwarf.Bindings.Transfer.formal_sound ok

theorem checkArgument_sound {arg : Argument} (ok : checkArgument s site t arg = .ok ()) :
    ArgumentTrue s site t arg :=
  Proofs.Dwarf.Bindings.Transfer.checkArgument_sound ok

theorem checkArguments_sound {ts : List Info.Target} {args : List Argument}
    (ok : checkArguments s site ts args = .ok ()) : ArgumentsTrue s site ts args :=
  Proofs.Dwarf.Bindings.Transfer.checkArguments_sound ok

theorem argument_ids {ts : List Info.Target} {args : List Argument}
    (ok : ArgumentsTrue s site ts args) : args.map Argument.die = ts.map Projection.identity :=
  Proofs.Dwarf.Bindings.Transfer.argument_ids ok

theorem validate_sound {profile : Info.Profile} {ids : List DieId} {key : CallKey}
    {truth : Result Event} (ok : Transfer.validate s profile ids key truth = .ok ()) :
    Transfer.Correct s profile ids key truth :=
  Proofs.Dwarf.Bindings.Transfer.validate_sound ok

end Silmaril.Dwarf.Bindings.Transfer
end
