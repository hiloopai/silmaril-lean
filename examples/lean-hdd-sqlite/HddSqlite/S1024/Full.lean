module

public import HddSqlite.Reader
public import Generated.LeanHdd.SqliteS1024

@[expose] public section

namespace HddSqlite.S1024.Full

/-- Read an absolute window of the complete generated file. -/
def read : Nat → Nat → Option Nat := slice Generated.LeanHdd.SqliteS1024.file

end HddSqlite.S1024.Full
