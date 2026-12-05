module

public import HddSqlite.Reader
public import Generated.LeanHdd.SqliteS4096

@[expose] public section

namespace HddSqlite.S4096.Full

/-- Read an absolute window of the complete generated file. -/
def read : Nat → Nat → Option Nat := slice Generated.LeanHdd.SqliteS4096.file

end HddSqlite.S4096.Full
