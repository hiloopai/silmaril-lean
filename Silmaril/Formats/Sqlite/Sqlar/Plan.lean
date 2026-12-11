module

public import Silmaril.Formats.Sqlite.Sqlar.Defs

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar

def pad (s : String) : String :=
  String.ofList (List.replicate (10 - s.length) ' ') ++ s

def permissions (mode : Nat) (shell : Bool) : String :=
  String.join ([64, 8, 1].map fun k =>
    let n := mode / k % 8
    if shell then (if n ≥ 4 then "r" else "-") ++
      (if n % 4 ≥ 2 then "w" else "-") ++ (if n % 2 = 1 then "x" else "-")
    else toString n)

def storedSize (m : Member) : Nat :=
  match m.row.data with
  | .null => 0
  | .text t => t.length
  | .blob b => b.size

/-- Interpreter selector for the cached source payload. -/
def usePacked (m : Member) : Bool := storedSize m < m.row.sz.toNat

def listing (q : Request) (m : Member) : String := Id.run do
  if !q.verbose then return m.name
  let jd := DateTime.unixEpoch + m.row.mtime * 1000
  let time := if DateTime.validIJD jd then
    (DateTime.renderCivil .datetime { iJD := some jd }).getD "(null)" else "(null)"
  let perm := permissions m.row.mode q.shell
  let sz := pad (toString m.row.sz)
  if q.shell then
    let kind := match m.content with | .directory => "d" | .link _ => "l" | .file _ => "-"
    return s!"{kind}{perm} {sz}  {time}  {m.name}"
  return s!"{sz} {pad (toString (storedSize m))} {perm} {time} {m.name}"

def added (q : Request) (m : Member) : String :=
  if q.shell then m.name else
  let suffix := match m.content with
    | .link t => " -> " ++ t
    | .file b => if storedSize m < b.size then
        s!" (deflate {100 - 100 * storedSize m / b.size}%)" else ""
    | .directory => ""
  "  added: " ++ m.name ++ suffix

structure Plan where
  edit : Edit
  write : Archive
  lines : List String

def proposal (q : Request) (a disk : Archive) : Plan :=
  let e := edits q a disk
  let w := extracted q a
  let lines := match q.op with
    | .list => (a.filter (selected q)).map (listing q)
    | .remove => if q.shell then [] else
        (a.filter (selected q)).map (fun m => "DELETE " ++ listing q m)
    | .extract => if q.verbose then w.map Member.name else []
    | _ => if q.verbose then e.put.map (added q) else []
  ⟨e, w, lines⟩

def preview (q : Request) (p : Plan) : Plan :=
  let lines := if q.op = .list then p.lines else
    (p.edit.erase.map ("DELETE " ++ ·)) ++ (p.edit.put.map fun m => "PUT " ++ m.name) ++
    (p.write.map fun m => "EXTRACT " ++ m.name)
  ⟨{}, [], lines⟩

def selectorsOK (q : Request) (a : Archive) : Bool :=
  (q.op != .remove || !q.names.isEmpty) &&
  (q.op.adds || q.names.all fun p =>
    relative p && (!q.shell || a.any fun m => direct q p m.name))

def plan (q : Request) (a disk : Archive) : Except String Plan :=
  if ¬Tree a ∨ ¬Tree disk then .error "invalid archive or source tree" else
  if !selectorsOK q a then .error "invalid or missing selector" else
  let p := proposal q a disk
  if ¬Tree (p.edit.apply a) then .error "conflicting or oversized result" else
  if !(p.write.all (installable p.write)) then .error "unsafe or unselected link target" else
  .ok (if q.dryrun then preview q p else p)

end Silmaril.Formats.Sqlite.Sqlar
