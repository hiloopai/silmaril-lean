# Foreign-key declarations from two complete CREATE statements

Import [ForeignKeySource.Thms](Thms.lean). The namespace is
`Silmaril.SQLite.Relational.Resolved.ForeignKeySource`.
[Definitions](Defs.lean) · [Examples](Examples.lean)

## Consumers and sources

The [integer FK editor](../../ForeignKey/BoundWrites/Defs.lean) already
accepts `BoundWrites.Declarations`, an ordered list of owners paired with
`ForeignKey.Declaration (Fin 1)`. Each declaration includes the child key,
parent table, optional parent column names and the existing
[Policy](../../ForeignKey/Control.lean). `Resolved.Table` has no FK field.
D2 `TableSchema.foreignKeys` carries explicit keys without actions or
timing. The editor's [policy_independent](../../ForeignKey/BoundWrites/Thms.lean)
shows why a resolved table alone cannot supply the policy.

This module supplies exactly that existing list. Collect every row of
`SELECT name,sql FROM main.sqlite_schema ORDER BY name COLLATE BINARY`
from the same revision as the resolved schema. Preserve NULL and original
text. Keep the rows on refusal. Pass the successful list to
`BoundWrites.prepare?` or `BoundWrites.validate?` unchanged.

```lean
declarations? (rows : List (String × Option String)) :
  Option ForeignKey.BoundWrites.Declarations
```

The [integer editor's SQL fixture](../../../../../../tools/sqlite-foreign-key/check.py)
uses the following exact spellings. Both actions are required. Each ranges
over NO ACTION, RESTRICT, CASCADE, SET NULL and SET DEFAULT. The timing
text is empty or `DEFERRABLE INITIALLY DEFERRED`. For empty timing the
space before the closing parenthesis is **required**.

```text
c  CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE {delete} ON UPDATE {update} {timing}) STRICT
p  CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT
```

## What is proved

| Law | Guarantee |
|---|---|
| `roundtrip`, `policy?_iff`, `source_injective` | The complete pair identifies exactly one policy. Every combination of the two actions and initial timing is covered. |
| `declarations?_iff`, `refusal_iff` | Equality of the whole supplied list to a rendered pair is necessary and sufficient. The result has exactly slot 0 of c, child position 0, parent p(id), both actions and initial timing. There are no declarations on p. |
| `prepare_source` | Given table admission by the existing editor, each of these pairs supplies an accepted input. The examples also prove admission on concrete resolved tables. |
| `ready_source`, `ready_unique` | Any ready editor using the returned list recovers the supplied source from its configuration. The same source cannot give two different policies. |

**Coverage is relative to the supplied list and the finite rendering
above.** A caller could omit an object, fabricate text, or mix revisions.
There is no file reader, parser, catalog authentication, root check or
general SQLite fidelity theorem here. The checker declines alternate
spacing, quoted names, missing or repeated clauses, implicit targets,
additional keys, NULL SQL and additional objects. The separate FK binder
checks the actual tables and parent key. Runtime enforcement and
`PRAGMA defer_foreign_keys` are independent of declared initial timing.

## Beyond this profile

A general producer can return a list of the existing
[`ForeignKey.Declaration (Fin owner.width)`](../../ForeignKey/Defs.lean)
for each resolved table. It must distinguish unprocessed owners from owners
proved to have no keys. Keep source order, including duplicate constraints,
and prove the mapping to catalog slots separately. In this profile the
only slot is zero.

The pinned [Lemon rules](../../../../../Formats/Sqlite/Grammar/Lemon/Pinned/Input.lean)
at lines 432–434, 452–472 and 488–492 distinguish column and table
constraints, action overrides and effective deferral. They are grammar
source, with no typed FK extraction proof. A later shared AST can supply
that evidence. The [amalgamation](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
prepends keys at line 130527, initializes and sets timing at 130572–130618
and walks the list for foreign_key_list at 146828–146853. The PRAGMA
reports component order and actions, omitting timing. Rebind on DDL.

## Pinned comparison

Run from the repository root with Lean, a C compiler and Python 3.
The shell from [SQLite 3.54.1](../../../../../../corpus/sqlite/releases.toml)
executes all 50 Lean renderings. The comparison checks exact catalog
text, both owners' PRAGMAs and whether an orphan fails at INSERT or
COMMIT. Two further controls cover excluded timing syntax and FK order.
These engine comparisons are independent of the Lean proof.

```sh
set -eu
m=Silmaril.Semantics.SQLite.Relational.Schema
lake build --wfail +$m.ForeignKeySource.Examples +$m.Resolved.Examples
s=corpus/sqlite/upstream/sqlite-amalgamation-3540100
d=$(mktemp -d)
cc "$s/shell.c" "$s/sqlite3.c" -ldl -lm -lpthread -o "$d/sqlite3"
cat > "$d/DDL.lean" <<'LEAN'
module
meta import Silmaril.Semantics.SQLite.Relational.Schema.ForeignKeySource.Defs
open Silmaril.SQLite.Relational.Resolved.ForeignKeySource
#eval do
  for p in policies do
    for (name, sql) in source p do
      IO.println (name ++ "|" ++ sql.getD "<NULL>")
LEAN
lake env lean "$d/DDL.lean" > "$d/ddl"
python3 - "$d" <<'PY'
from itertools import product
from pathlib import Path
import subprocess, sys

d = Path(sys.argv[1])
def run(sql):
    return subprocess.run([str(d/"sqlite3"), "-batch", "-bail", ":memory:"],
                          input=sql, capture_output=True, text=True)
assert run("SELECT sqlite_version();").stdout.strip() == "3.54.1"
actions = ["NO ACTION", "RESTRICT", "CASCADE", "SET NULL", "SET DEFAULT"]
rows = (d/"ddl").read_text().splitlines()
assert len(rows) == 100
test = """SELECT name,sql FROM main.sqlite_schema ORDER BY name COLLATE BINARY;
PRAGMA foreign_key_list(p);
PRAGMA foreign_key_list(c);
PRAGMA foreign_keys=ON;
PRAGMA defer_foreign_keys=OFF;
BEGIN;
INSERT INTO c VALUES(7);
SELECT 'inserted';
COMMIT;
"""
for i, (late, delete, update) in enumerate(product([False, True], actions, actions)):
    c, p = rows[2*i:2*i+2]
    ddl = p.split("|",1)[1] + ";\n" + c.split("|",1)[1] + ";\n"
    result = run(ddl + test)
    assert result.returncode and "FOREIGN KEY constraint failed" in result.stderr
    expected = [c, p, f"0|0|p|k|id|{update}|{delete}|NONE"]
    assert result.stdout.splitlines() == expected + (["inserted"] if late else [])

# Unsupported timing syntax can still be immediate.
result = run(ddl.replace(" DEFERRABLE ", " NOT DEFERRABLE ") + test)
assert result.returncode and "FOREIGN KEY constraint failed" in result.stderr
assert "inserted" not in result.stdout

# On this pin FK ids run in reverse declaration order. Component order is retained.
result = run("""CREATE TABLE c(a REFERENCES p,b, FOREIGN KEY(b,a) REFERENCES q(x,y));
SELECT id,seq,"table","from" FROM pragma_foreign_key_list('c') ORDER BY id,seq;""")
assert result.returncode == 0 and result.stdout.splitlines() == ["0|0|q|b","0|1|q|a","1|0|p|a"]
print("50 source pairs, 2 excluded cases")
PY
```
