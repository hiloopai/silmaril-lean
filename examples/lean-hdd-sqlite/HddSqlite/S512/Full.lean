module

public import HddSqlite.Reader
public import Generated.LeanHdd.SqliteS512

@[expose] public section

namespace HddSqlite.S512.Full

/-- Read an absolute window of the complete generated file. -/
def read : Nat → Nat → Option Nat := slice Generated.LeanHdd.SqliteS512.file

end HddSqlite.S512.Full
