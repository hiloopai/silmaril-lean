module

public import Silmaril.SSA.SSAParameters.Strengthen.Defs

/-! Simplify known branches before testing a recursive group for incoming edges. -/

@[expose] public section

namespace SSA.Parameters

variable {S : Sig} {Γ K L N M : Ctx S}

/-- All rewrites preserve evaluation of an impure scrutinee or pair component. -/
def contract : Rgn S Γ K → Rgn S Γ K
  | .let_ (ε := .pure) a r => r.subst₁ a
  | .letpair (.pair a b) r => .let_ a (.let_ b.wk r)
  | .case (.inl a) r _ => .let_ a r
  | .case (.inr b) _ t => .let_ b t
  | r => r

def sweep {Γ K : Ctx S} : Rgn S Γ K → Rgn S Γ K
  | .br x a => .br x a
  | .let_ a r => contract (.let_ a (sweep r))
  | .letpair a r => contract (.letpair a (sweep r))
  | .case a r t => contract (.case a (sweep r) (sweep t))
  | .wh N r W => .wh N (sweep r) (fun _ x => sweep (W x))

/-- A fixed number of bottom-up passes. Substituting a pure let can expose a new tag. -/
def simplify : Nat → Rgn S Γ K → Rgn S Γ K
  | 0, r => r
  | n + 1, r => simplify n (sweep r)

def unprefix (N : Ctx S) : PRen (N ++ K) K :=
  fun A x => Var.appCases N (motive := fun _ => Option (Var K A)) (fun _ => none) some x

def cut? (N : Ctx S) (r : Rgn S Γ (N ++ K)) : Option (Rgn S Γ K) :=
  pull r (unchanged Γ) (unprefix N)

/-- Form one recursive group. D is the prefix to delete, M the retained suffix. -/
def group (D M : Ctx S) (r : Rgn S Γ (D ++ (M ++ L)))
    (W : Rgn.LSubst S Γ M (D ++ (M ++ L))) (U : Blocks S Γ (M ++ L) D) : Rgn S Γ L :=
  .wh (D ++ M) (r.lren (Ren.assocInv D)) (Rgn.catBlocks W U)

/-- Inspect only the entry and retained bodies. Removed blocks may jump anywhere. -/
def prune? (n : Nat) (D M : Ctx S) (r : Rgn S Γ (D ++ (M ++ L)))
    (W : Rgn.LSubst S Γ M (D ++ (M ++ L))) : Option (Rgn S Γ L) :=
  (cut? D (simplify n r)).bind fun s =>
    (gather M fun _ x => cut? D (simplify n (W x))).map (.wh M s)

end SSA.Parameters
