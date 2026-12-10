module

public import Silmaril.Logic.Isabelle.Logics.CCL.Programs.Thms

/-! # Executable weak-head evaluation and derived forms of Term.thy -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

/-- The pair handler gets the tag in x, the payload in y and the capture in env. -/
def Body.when (t f g c : Body) : Body :=
  .cases t .bot .bot
    (.cases .x (.subst f .env .y .y) (.subst g .env .y .y) .bot .bot .env) .bot c

def Term.when (t : Term) (f g : Body) (c : Term) :=
  (Body.when .x f g .env).call c t

def Term.nil := Term.inl .tt
def Term.cons (h t : Term) := Term.inr (.pair h t)

/-- Unary letrec. In h, env denotes the recursive function and x its argument. -/
def Term.recFun (h : Body) := Term.fix (.lam h .x) .tt

def Term.letrec (h b : Body) (c : Term) := b.call c (.recFun h)

/-- Fuel bounds derivation height. Failure at one bound does not prove divergence. -/
def eval? : ℕ → Term → Option Value
  | 0, _ => none
  | _ + 1, .bit b => some (.bit b)
  | _ + 1, .pair x y => some (.pair x y)
  | _ + 1, .lam b c => some (.lam b c)
  | n + 1, .app f x =>
    match eval? n f with
    | some (.lam b c) => eval? n (b.call c x)
    | _ => none
  | n + 1, .cases t d e p l c =>
    match eval? n t with
    | some v => eval? n (v.select d e p l c)
    | none => none

end Silmaril.Logic.Isabelle.Logics.CCL
