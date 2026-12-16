module

public import Silmaril.SSA.SSAClosure.Scope.Defs
import Silmaril.Proofs.SSA.SSAClosure.Scope

/-! # Which dominance and scope checks do closure literals require? -/

public section

namespace SSA.Closure.Scope

open SSA.Ord

variable {S : Sig} {T : S.Ty → Type}

theorem name_mem (xs : List (Sigma T)) {A : S.Ty} (i : Var (ctx xs) A) :
    ⟨A, name xs i⟩ ∈ xs :=
  Proofs.name_mem xs i

theorem name_inj {xs : List (Sigma T)} (h : xs.Nodup) : Inj (name xs) :=
  Proofs.name_inj h

variable [DecidableEq (Sigma T)]

theorem name_lookup (x : Sigma T) (ys : List (Sigma T)) (h : x ∈ ys) :
    name ys (lookup x ys h) = x.2 :=
  Proofs.name_lookup x ys h

/-- Compute all fields by looking up typed binder identities. -/
@[expose] def select (xs ys : List (Sigma T)) (h : xs ⊆ ys) : Ren (ctx xs) (ctx ys) :=
  fun A i => lookup ⟨A, name xs i⟩ ys (h (name_mem xs i))

theorem select_np (xs ys : List (Sigma T)) (h : xs ⊆ ys) :
    NP (name xs) (name ys) (select xs ys h) :=
  fun A i => name_lookup ⟨A, name xs i⟩ ys _

theorem exists_select_iff (xs ys : List (Sigma T)) :
    (∃ ρ : Ren (ctx xs) (ctx ys), NP (name xs) (name ys) ρ) ↔ xs ⊆ ys :=
  ⟨fun ⟨ρ, h⟩ => Proofs.subset_of_np ρ h, fun h => ⟨_, select_np xs ys h⟩⟩

/-- With distinct names every valid elaboration uses exactly these fields. -/
theorem select_unique (xs ys : List (Sigma T)) (h : xs ⊆ ys) (hy : Inj (name ys))
    (ρ : Ren (ctx xs) (ctx ys)) (hn : NP (name xs) (name ys) ρ) : ρ = select xs ys h := by
  funext A i
  exact hy _ _ ((hn i).trans (select_np xs ys h i).symm)

/-- Elaborate a typed label literal without a hand-written environment. -/
@[expose] def literal {M : Schema} {R : M.T} {k : M.Kind} {N : M.sig.Ty → Type}
    [DecidableEq (Sigma N)] (free now : List (Sigma N)) (i : M.Site k (ctx free))
    (h : free ⊆ now) (b : Body M R (M.code k :: ctx now)) : Body M R (ctx now) :=
  .label i (select free now h) b

variable {B X Y : Type} {F : Flow B X Y} {n p : Option B} {b : B} {D : B → Option B} {x : X}

/-- A captured binding belongs to the creating block or to a strict
lexical ancestor that strictly dominates creation in the reference graph.
No path to a dynamic caller is required. -/
theorem capture_owner (tree : F.IsDer D) (ref : F.edge n b)
    (live : x ∈ F.live (some b)) (owner : x ∈ F.bound p) :
    p = n ∨ Flow.SAnc D p n ∧ F.SDom p n :=
  Proofs.capture_owner tree ref live owner

/-- Entry closure suffices even without a layout or global reachability.
The owner is either the creator or a strict dominator of the creator.
On an unreachable creator this all-path condition is vacuous. -/
theorem capture_dominates (entry : F.live none ⊆ F.inp) (ref : F.edge n b)
    (live : x ∈ F.live (some b)) (owner : x ∈ F.bound p) : F.Dom p n :=
  Proofs.capture_dominates entry ref live owner

variable [Fintype B] [DecidableEq B]
  [∀ n x, Decidable (x ∈ F.use n)] [∀ n x, Decidable (x ∈ F.bound n)]
  [∀ n y, Decidable (y ∈ F.jump n)]

theorem mem_captures (xs : List X) : x ∈ captures F xs n ↔ x ∈ xs ∧ x ∈ F.live n :=
  Proofs.mem_captures xs

/-- Given an exhaustive list of names and the caller's live-ins, exactly
one local check remains. Required definitions of this block must precede
the literal. With typed names this discharges the premise of `literal`. -/
theorem captures_iff (ref : F.edge n b) (xs now : List X)
    (covers : ∀ x ∈ F.live (some b), x ∈ xs) (incoming : ∀ x ∈ F.live n, x ∈ now) :
    captures F xs (some b) ⊆ now ↔ ∀ x ∈ F.live (some b), x ∈ F.bound n → x ∈ now :=
  Proofs.captures_iff ref xs now covers incoming

end SSA.Closure.Scope
