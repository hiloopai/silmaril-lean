module

public import Silmaril.Data.Keyword.Thms

/-!
# SQLite SQL keywords

The declaration below is the full 147-keyword SQLite vocabulary exposed by
`sqlite3_keyword_count` / `sqlite3_keyword_name` in the repo-pinned SQLite
3.54.1 corpus build (`corpus/elf/sqlite/x86_64/receipt.json`, source input
`https://sqlite.org/2026/sqlite-amalgamation-3540100.zip`, SHA-256
`0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9`).  It is
stored as one ASCII-case-insensitive `KeywordSet`.  This is not a parser
migration: parser owners can opt into this declaration without changing grammar
or AST behavior.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Sql.Keywords

open Silmaril.Data.Keyword

/-- SQLite SQL keywords, normalized with ASCII-only case folding. -/
def sqlite : KeywordSet := keywordSetAsciiFold![
  "ABORT", "ACTION", "ADD", "AFTER", "ALL", "ALTER", "ALWAYS", "ANALYZE", "AND", "AS",
  "ASC", "ATTACH", "AUTOINCREMENT", "BEFORE", "BEGIN", "BETWEEN", "BY", "CASCADE",
  "CASE", "CAST", "CHECK", "COLLATE", "COLUMN", "COMMIT", "CONFLICT", "CONSTRAINT",
  "CREATE", "CROSS", "CURRENT", "CURRENT_DATE", "CURRENT_TIME", "CURRENT_TIMESTAMP",
  "DATABASE", "DEFAULT", "DEFERRABLE", "DEFERRED", "DELETE", "DESC", "DETACH", "DISTINCT",
  "DO", "DROP", "EACH", "ELSE", "END", "ESCAPE", "EXCEPT", "EXCLUDE", "EXCLUSIVE",
  "EXISTS", "EXPLAIN", "FAIL", "FILTER", "FIRST", "FOLLOWING", "FOR", "FOREIGN", "FROM",
  "FULL", "GENERATED", "GLOB", "GROUP", "GROUPS", "HAVING", "IF", "IGNORE", "IMMEDIATE",
  "IN", "INDEX", "INDEXED", "INITIALLY", "INNER", "INSERT", "INSTEAD", "INTERSECT", "INTO",
  "IS", "ISNULL", "JOIN", "KEY", "LAST", "LEFT", "LIKE", "LIMIT", "MATCH", "MATERIALIZED",
  "NATURAL", "NO", "NOT", "NOTHING", "NOTNULL", "NULL", "NULLS", "OF", "OFFSET", "ON", "OR",
  "ORDER", "OTHERS", "OUTER", "OVER", "PARTITION", "PLAN", "PRAGMA", "PRECEDING", "PRIMARY",
  "QUERY", "RAISE", "RANGE", "RECURSIVE", "REFERENCES", "REGEXP", "REINDEX", "RELEASE",
  "RENAME", "REPLACE", "RESTRICT", "RETURNING", "RIGHT", "ROLLBACK", "ROW", "ROWS",
  "SAVEPOINT", "SELECT", "SET", "TABLE", "TEMP", "TEMPORARY", "THEN", "TIES", "TO",
  "TRANSACTION", "TRIGGER", "UNBOUNDED", "UNION", "UNIQUE", "UPDATE", "USING", "VACUUM",
  "VALUES", "VIEW", "VIRTUAL", "WHEN", "WHERE", "WINDOW", "WITH", "WITHOUT"]

/-- Exact-token recognizer on a SQLite keyword spelling. -/
def recognizesString (s : String) : Bool :=
  sqlite.recognizesString s

/-- Prefix classifier for parser diagnostics and scanners. -/
def classifyString (s : String) : Classified :=
  sqlite.classifyString s

end Silmaril.Formats.Sqlite.Sql.Keywords
