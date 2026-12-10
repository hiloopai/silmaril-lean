module

public import Silmaril.Machine.X86.Paging.Tree.Defs

/-! Optional ordinary access policy and post-success A/D observations.
No table writes or fault side effects. -/

@[expose] public section

namespace Silmaril.Machine.X86.Paging

inductive Operation where
  | read | write | execute
  deriving DecidableEq, Repr

structure Request where
  op : Operation
  user : Bool
  writeProtect : Bool
  deriving DecidableEq, Repr

/-- CR0.WP affects only supervisor writes. SMEP, SMAP, protection keys
and shadow stacks are disabled. -/
def Request.allowed (q : Request) (r : Rights) : Bool :=
  (!q.user || r.user) &&
    match q.op with
    | .read => true
    | .write => r.writable || (!q.user && !q.writeProtect)
    | .execute => r.executable

variable {p : Profile}

def Flags.mark (f : Flags) : Flags := { f with accessed := true }

/-- A path-local postcondition for a successful uncached access. This
constructs a new observation and has no effect on the snapshot. -/
def Translation.mark (t : Translation p) (op : Operation) : Translation p :=
  { t with
    links := t.links.map Flags.mark
    flags := t.flags.mark
    attributes := { t.attributes with dirty := t.attributes.dirty || op == .write } }

/-- Applied only after translation succeeds. None means protection denial. -/
def Request.apply? (q : Request) (t : Translation p) : Option (Translation p) :=
  if q.allowed t.rights then some (t.mark q.op) else none

end Silmaril.Machine.X86.Paging
