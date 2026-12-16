module

public import Silmaril.SSA.Krishnaswami.Lex.RulesFix.Thms

/-!
# Changing lexical SSA block parameters

New work on Neel Krishnaswami's *λ_SSA, ordinary SSA, and the label calculus*,
§5 point 7. See NOTICES/KrishnaswamiSSA. A dropped payload is represented by
unit since every label in this syntax takes exactly one pure argument.
-/

@[expose] public section

namespace SSA.Parameters

variable {S : Sig} {Γ K L N M : Ctx S} {A B : S.Ty}

/-- The body in each row can still jump to the *old* recursive labels.
In a drop row the entire body, including nested definitions, lacks the binder. -/
inductive Row (S : Sig) (Γ K : Ctx S) : S.Ty → S.Ty → Type
  | keep {A : S.Ty} (body : Rgn S (A :: Γ) K) : Row S Γ K A A
  | drop {A : S.Ty} (body : Rgn S Γ K) : Row S Γ K A .unit
  | via {A B : S.Ty} (project : Tm S .pure (A :: Γ) B) (body : Rgn S (B :: Γ) K) : Row S Γ K A B

def Row.arg : Row S Γ K A B → Tm S .pure (A :: Γ) B
  | .keep _ => .var .z
  | .drop _ => .unit
  | .via e _ => e

def Row.before : Row S Γ K A B → Rgn S (A :: Γ) K
  | .keep b => b
  | .drop b => b.ren Ren.wk
  | .via e b => .let_ e (b.ren Ren.wk.lift)

def Row.body : Row S Γ K A B → Rgn S (B :: Γ) K
  | .keep b => b
  | .drop b => b.ren Ren.wk
  | .via _ b => b

/-- Keep label positions fixed while changing any subset of the payload types. -/
inductive Plan (S : Sig) (Γ K : Ctx S) : Ctx S → Ctx S → Type
  | nil : Plan S Γ K [] []
  | cons {A B : S.Ty} {N M : Ctx S} (row : Row S Γ K A B) (rest : Plan S Γ K N M) :
      Plan S Γ K (A :: N) (B :: M)

namespace Plan

def lookup {N M : Ctx S} : Plan S Γ K N M → Var N A → Σ B, Var M B × Row S Γ K A B
  | .cons row _, .z => ⟨_, .z, row⟩
  | .cons _ rest, .s x =>
      let v := rest.lookup x
      ⟨v.1, .s v.2.1, v.2.2⟩

def body {N M : Ctx S} : Plan S Γ K N M → Var M B → Rgn S (B :: Γ) K
  | .cons row _, .z => row.body
  | .cons _ rest, .s y => rest.body y

def before (p : Plan S Γ K N M) : Rgn.LSubst S Γ N K :=
  fun _ x => (p.lookup x).2.2.before

def forward (p : Plan S Γ K N M) : Rgn.LSubst S Γ N (M ++ L) :=
  fun _ x => .br (p.lookup x).2.1.appL (p.lookup x).2.2.arg

/-- Extend by the identity on exits. Label substitution also handles nested where-blocks. -/
def jumps (p : Plan S Γ (N ++ L) N M) : Rgn.LSubst S Γ (N ++ L) (M ++ L) :=
  Rgn.LSubst.ext M p.forward

def after (p : Plan S Γ (N ++ L) N M) : Blocks S Γ L M :=
  fun _ y => (p.body y).lsubst p.jumps.wk

def apply (p : Plan S Γ (N ++ L) N M) (entry : Rgn S Γ (N ++ L)) : Rgn S Γ L :=
  .wh M (entry.lsubst p.jumps) p.after

end Plan

end SSA.Parameters
