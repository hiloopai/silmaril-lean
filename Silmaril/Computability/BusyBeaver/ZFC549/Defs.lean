module

public import Silmaril.Computability.BusyBeaver.NamedTable.Defs

public section

namespace Silmaril.Computability.BusyBeaver.ZFC549

/-- The exact output of Wade's pinned `nqlaconic.py --print-tm zf2.nql`. -/
def source : String :=
  include_str "../../../../data/busy-beaver/wade-zfc549/machine.tm"

/-- Parse and type-check the 549 working rows and two read-symbol columns. -/
def parsed : Except NamedTableError (NamedTable 549 2) :=
  NamedTable.parse 549 2 source

/-- The fixture under BB attempted-halt observation, with default state and blank symbol 0. -/
def machine : Except NamedTableError (Machine (Fin 549) (Fin 2)) :=
  parsed.map NamedTable.toMachine

end Silmaril.Computability.BusyBeaver.ZFC549
