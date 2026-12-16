module

public import Silmaril.Proofs.SSA.RecordDerivations.Projections

/-! Cancel projection β redexes outside all binding constructs. -/

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {p : sig.CTy} {t u : RTm (model N) Γ l (.lab k)} {A : sig.Ty}

def first : RTm (model N) Γ l (.lab (.prod k j)) → RTm (model N) Γ l (.lab k)
  | .pair s _ => s
  | x => .fst x

def second : RTm (model N) Γ l (.lab (.prod k j)) → RTm (model N) Γ l (.lab j)
  | .pair _ s => s
  | x => .snd x

def norm : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} →
    RTm (model N) Γ l p → RTm (model N) Γ l p
  | _, _, _, .fst r => first (norm r)
  | _, _, _, .snd r => second (norm r)
  | _, _, _, .pair r s => .pair (norm r) (norm s)
  | _, _, _, r => r

private theorem first_wk (s : RTm (model N) Γ l (.lab (.prod k j))) :
    first (s.wk (A := A)) = (first s).wk := by
  cases s <;> rfl

private theorem second_wk (s : RTm (model N) Γ l (.lab (.prod k j))) :
    second (s.wk (A := A)) = (second s).wk := by
  cases s <;> rfl

theorem norm_wk (r : RTm (model N) Γ l p) : norm (r.wk (A := A)) = (norm r).wk := by
  induction r <;> try rfl
  case fst r ih => exact (congrArg first ih).trans (first_wk (norm r))
  case snd r ih => exact (congrArg second ih).trans (second_wk (norm r))
  case pair r s a b => exact congrArg₂ RTm.pair a b

private theorem simplify_first (s : RTm (model N) Γ l (.lab (.prod k j))) :
    Same (.fst s) (first s) := by
  cases s <;> try exact Same.id _
  exact beta (.fst ..) trivial

private theorem simplify_second (s : RTm (model N) Γ l (.lab (.prod k j))) :
    Same (.snd s) (second s) := by
  cases s <;> try exact Same.id _
  exact beta (.snd ..) trivial

private def Reduced : {p : sig.CTy} → RTm (model N) Γ l p → Prop
  | .reg, _ => True
  | .lab _, r => Same r (norm r)

private theorem reduced (r : RTm (model N) Γ l p) : Reduced r := by
  induction r <;> try exact trivial
  all_goals try exact Same.id _
  case fst r ih => exact (Same.fst ih).comp (simplify_first (norm r))
  case snd r ih => exact (Same.snd ih).comp (simplify_second (norm r))
  case pair r s a b => exact Same.pair a b
  case slet => cases ‹sig.CTy› <;> first | exact trivial | exact Same.id _

theorem same_norm (r : RTm (model N) Γ l (.lab k)) : Same r (norm r) := reduced r

theorem same_of_norm (h : norm t = norm u) : Same t u :=
  ((h ▸ same_norm t) : Same t (norm u)).comp (same_norm u).flip

end SSA.RecordDerivations.Proofs
