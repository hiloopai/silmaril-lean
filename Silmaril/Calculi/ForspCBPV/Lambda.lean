module

public import Silmaril.Calculi.ForspCBPV.Source

/-!
# Two weak lambda calculi and their translations to CBPV

Both use named lexical binding. By-value evaluates the operator first and
binds the result of evaluating the operand. By-name suspends the operand
in the caller's environment and evaluates it afresh on each lookup.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspCBPV

inductive Term (D : Type) where
  | var (x : String)
  | lit (d : D)
  | lam (x : String) (body : Term D)
  | app (f a : Term D)

variable {D : Type}

namespace CBV

mutual
  inductive Result (D : Type) where
    | lit (d : D)
    | lam (x : String) (body : Term D) (env : Context D)

  inductive Context (D : Type) where
    | nil
    | bind (x : String) (v : Result D) (tail : Context D)
end

def Context.find (x : String) : Context D → Option (Result D)
  | .nil => none
  | .bind y v tail => if x = y then some v else tail.find x

inductive Eval : Context D → Term D → Result D → Prop where
  | var {ρ x v} : ρ.find x = some v → Eval ρ (.var x) v
  | lit {ρ d} : Eval ρ (.lit d) (.lit d)
  | lam {ρ x m} : Eval ρ (.lam x m) (.lam x m ρ)
  | app {ρ f a x m σ v r} :
      Eval ρ f (.lam x m σ) → Eval ρ a v → Eval (.bind x v σ) m r → Eval ρ (.app f a) r

def translate : Term D → Comp D
  | .var x => .ret (.var (.user x))
  | .lit d => .ret (.lit d)
  | .lam x m => .ret (.thunk (.lam (.user x) (translate m)))
  | .app f a => .bind (translate f) .fn (.bind (translate a) .arg
      (.app (.force (.var .fn)) (.var .arg)))

mutual
  /-- Closure bodies and all captured user bindings correspond. -/
  inductive Represents : Result D → Val D → Prop where
    | lit (d) : Represents (.lit d) (.lit d)
    | lam {ρ σ} (x m) : Matches ρ σ →
        Represents (.lam x m ρ) (.thunk (.lam (.user x) (translate m)) σ)

  /-- Translating an operand can capture an extra operator binding. -/
  inductive Matches : Context D → Env D → Prop where
    | nil : Matches .nil .nil
    | bind {ρ σ v w} (x) : Represents v w → Matches ρ σ →
        Matches (.bind x v ρ) (.bind (.user x) w σ)
    | fn {ρ σ} (w) : Matches ρ σ → Matches ρ (.bind .fn w σ)
end

end CBV

namespace CBN

/-- Each argument remembers its own calling context. -/
inductive Context (D : Type) where
  | nil
  | bind (x : String) (arg : Term D) (caller tail : Context D)

inductive Result (D : Type) where
  | lit (d : D)
  | lam (x : String) (body : Term D) (env : Context D)

def Context.find (x : String) : Context D → Option (Term D × Context D)
  | .nil => none
  | .bind y a caller tail => if x = y then some (a, caller) else tail.find x

inductive Eval : Context D → Term D → Result D → Prop where
  | var {ρ x a σ r} : ρ.find x = some (a, σ) → Eval σ a r → Eval ρ (.var x) r
  | lit {ρ d} : Eval ρ (.lit d) (.lit d)
  | lam {ρ x m} : Eval ρ (.lam x m) (.lam x m ρ)
  | app {ρ f a x m σ r} :
      Eval ρ f (.lam x m σ) → Eval (.bind x a ρ σ) m r → Eval ρ (.app f a) r

def translate : Term D → Comp D
  | .var x => .force (.var (.user x))
  | .lit d => .ret (.lit d)
  | .lam x m => .lam (.user x) (translate m)
  | .app f a => .app (translate f) (.thunk (translate a))

def Context.embed : Context D → Env D
  | .nil => .nil
  | .bind x a caller tail => .bind (.user x) (.thunk (translate a) caller.embed) tail.embed

def Result.embed : Result D → Terminal D
  | .lit d => .ret (.lit d)
  | .lam x m ρ => .lam (.user x) (translate m) ρ.embed

end CBN
end Silmaril.Calculi.ForspCBPV
