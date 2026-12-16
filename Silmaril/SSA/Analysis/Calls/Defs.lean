module

public import Silmaril.SSA.Analysis.Defs
public import Silmaril.SSA.SimpleProfiles.Thms

/-! # Call residuals in SimpleProfiles on Neel Krishnaswami's typed SSA -/

@[expose] public section

namespace Silmaril.SSA.Analysis.Calls

open SimpleProfiles CallsABI

/-- Every typed reply selects its own continuation. -/
structure ReturnEdge (env : Env) (α : Type) where
  site : Site env
  args : site.decl.sig.Args
  next : site.decl.sig.Ret → Tree (wrappers env) α
  reply : site.decl.sig.Ret

variable {env : Env} {α W E : Type}

/-- Points are residual programs. A step appends the entire handler trace
and passes the updated world to the continuation, even for ignored results. -/
def flow (m : Model W E) (root : Tree (wrappers env) α) (pre : W → Prop) :
    Flow (Tree (wrappers env) α) where
  State _ := List E × W
  start := root
  entry s := s.1 = [] ∧ pre s.2
  Edge := ReturnEdge env α
  src e := .ask e.site e.args e.next
  dst e := e.next e.reply
  step e s t := ∃ tr, e.site.call m e.args s.2 tr e.reply t.2 ∧ t.1 = s.1 ++ tr

end Silmaril.SSA.Analysis.Calls
