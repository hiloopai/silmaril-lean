module

public import Silmaril.SSA.SSAClosurePaths.Schedule.Defs

/-! # Ordered responses and administrative jump counts of a CPS activation -/

@[expose] public section

namespace SSA.Closure.Paths.Source

variable {M : Schema} {I : Runtime M} {R : M.T} {A : Type}

/-- One jump into a selected arm and one to its shared join. -/
def arm (p : Plan I A) : Plan I A := .tick (p.bind fun v => .tick (.done v))

/-- Count the tag tests up to and including the selected site. -/
def select {X : Type} {x : X} : {s : List X} → At s x → Plan I A → Plan I A
  | _, .here, p => arm p
  | _, .there i, p => arm (select i p)

variable (I)

/-- Interpret the source directly. Only the case rule inserts silent jumps. -/
def body : {Γ : Ctx M.sig} → Body M R Γ → I.ctx Γ → Plan I (Outcome I R)
  | _, .ret v, γ => .done (.inl (I.model.interpP v.tm γ))
  | _, .call f a, γ => .done (.inr (resume (I.model.interpP f.tm γ) (I.model.interpP a.tm γ)))
  | _, .abort v, γ => (I.model.interpP v.tm γ).elim
  | _, .label i ρ b, γ => body b (γ, I.close i ρ γ)
  | _, .let_ v b, γ => body b (γ, I.model.interpP v.tm γ)
  | _, .pop p v b, γ => body b (γ, I.pureOp p (I.model.interpP v.tm γ))
  | _, .eop f v b, γ => .ask ⟨f, I.model.interpP v.tm γ⟩ fun y => body b (γ, y.val)
  | _, .letpair v b, γ =>
    let ab := I.model.interpP v.tm γ
    body b ((γ, ab.1), ab.2)
  | _, .case v l r, γ =>
    arm (Sum.elim (fun a => body l (γ, a)) (fun b => body r (γ, b)) (I.model.interpP v.tm γ))

variable {Γ : Ctx M.sig} (P : Program M Γ R)

def activate : Call M I.ground → Plan I (Outcome I R)
  | .enter i env a => select i (body I (P.block i) (I.locals _ env, a))

/-- The result test transfers to its selected arm. A final return also
crosses the outer join. A continuing activation makes one more internal
transfer to the next call, accounted for by the machine itself. -/
def finish (v : Outcome I R) : Plan I (Target I [R] ⊕ Option (Call M I.ground)) :=
  .tick (match v with
    | .inl x => .tick (.done (.inl (.mk .z x)))
    | .inr c => .done (.inr (some c)))

def machine (γ : I.ctx Γ) : Machine I (Option (Call M I.ground)) (Target I [R])
  | none => (body I P.main γ).bind (finish I)
  | some c => (activate I P c).bind (finish I)

end SSA.Closure.Paths.Source
