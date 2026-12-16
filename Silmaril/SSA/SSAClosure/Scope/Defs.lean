module

public import Silmaril.SSA.SSAClosure.Defs
public import Silmaril.SSA.SSANesting.Finite.Thms
public import Silmaril.SSA.Krishnaswami.Ord.RegNames.Thms

/-! # Computing typed captures from a graph of literal references -/

@[expose] public section

namespace SSA.Closure.Scope

open SSA.Ord

variable {S : Sig} {T : S.Ty → Type}

/-- Read the types of a list of globally named variables in declaration order. -/
abbrev ctx (xs : List (Sigma T)) : Ctx S := xs.map Sigma.fst

def name : (xs : List (Sigma T)) → ∀ ⦃A⦄, Var (ctx xs) A → T A
  | x :: _, _, .z => x.2
  | _ :: xs, _, .s i => name xs i

/-- Resolve by binder identity. Type transport follows from equality of names. -/
def lookup [DecidableEq (Sigma T)] (x : Sigma T) :
    (ys : List (Sigma T)) → x ∈ ys → Var (ctx ys) x.1
  | [], h => (List.not_mem_nil h).elim
  | y :: ys, h =>
    if e : y = x then (congrArg Sigma.fst e) ▸ (Var.z : Var (ctx (y :: ys)) y.1)
    else .s (lookup x ys ((List.mem_cons.mp h).resolve_left (Ne.symm e)))

variable {B X Y : Type} (F : Flow B X Y) [Fintype B] [DecidableEq B]
  [∀ n x, Decidable (x ∈ F.use n)] [∀ n x, Decidable (x ∈ F.bound n)]
  [∀ n y, Decidable (y ∈ F.jump n)]

/-- Keep the backward-live names, including indirect dependencies of
literals in the body. The table order is stable across creation sites. -/
def captures (universeNames : List X) (n : Option B) : List X :=
  universeNames.filter fun x => decide (n ∈ F.liveBlocks x)

end SSA.Closure.Scope
