module

public import Silmaril.Cli.Args.Defs

@[expose] public section
namespace Silmaril.Cli.Spec.Sqlar

def exits : List (Nat × String) :=
  [(0, "success"), (1, "archive, selection or I/O error"), (2, "usage error")]

def common : List Opt := [
  flag "native" [] "List with the immutable Lean reader (restricted profile)",
  flag "verbose" ["v"] "Show metadata or processed names",
  opt "directory" .path ["C"] "Existing source or extraction root",
  flag "extract" ["x"] "Extract under the root without replacing existing paths"]

/-- The standalone sqlar dialect, with -C as an extension. -/
def standalone : Command := Command.withHelp {
  name := "sqlar-lean"
  about := "Add files by default. Use sqlar-lean ar --help for SQLite shell operations."
  exits
  opts := common ++ [
    flag "list" ["l"] "List members",
    flag "delete" ["d"] "Delete matching members",
    flag "no-compress" ["n"] "Store new data uncompressed"]
  pos := [arg "archive" .path, arg "names" .str .many "Paths to add or SQLite glob patterns"]
}

/-- SQLite's .archive dialect. There is no current connection, so -f is required. -/
def shell : Command := Command.withHelp {
  name := "ar"
  about := "Choose one SQLite archive operation."
  exits
  opts := common ++ [
    { opt "file" .path ["f"] "SQLite archive" with required := true },
    flag "create" ["c"] "Replace the archive projection",
    flag "insert" ["i"] "Insert or replace",
    flag "update" ["u"] "Skip matching mode and modification time",
    flag "remove" ["r"] "Remove named members and descendants",
    flag "list" ["t"] "List members",
    flag "glob" ["g"] "Use SQLite glob patterns for member selectors",
    flag "dryrun" ["n"] "Print planned effects without applying them"]
  pos := [arg "names" .str .many]
}

/-- SQLite also accepts tar-style bundles such as cvfC ARCHIVE DIR operand.
Only the first word is a bundle, with one subsequent word per valued option. -/
def traditional : List Char → List String → List String
  | [], rest => "--" :: rest
  | c :: cs, rest =>
    let flag := "-" ++ String.singleton c
    if c == 'f' || c == 'C' then
      match rest with
      | [] => [flag]
      | value :: vs => flag :: value :: traditional cs vs
    else flag :: traditional cs rest

def normalize : List String → List String
  | [] => []
  | x :: xs => if x.startsWith "-" then x :: xs else traditional x.toList xs

end Silmaril.Cli.Spec.Sqlar
