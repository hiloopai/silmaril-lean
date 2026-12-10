module

public import Silmaril.Logic.Isabelle.Logics.Computational.Defs
public import Silmaril.Logic.Isabelle.Logics.LCF.Language.Thms

/-! # Lowering sorted LCF formulas into the shared Isabelle/FOL signature -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

open Computational

inductive Symbol where
  | act {a b} (t : Tm a b)
  | pair (a b : Ty)
  | check {g} (p : Form g)
  | order (a : Ty)
  deriving Countable

instance : Inhabited Symbol := ⟨.order .void⟩

noncomputable section
variable (M : Model)

/-- A single sort with surjective projections onto all the LCF sorts. -/
abbrev Box := ∀ a, M.D a
def put (a : Ty) (x : M.D a) : Box M := Function.update (fun _ => ⊥) a x

theorem get_put (a : Ty) (x : M.D a) : put M a x a = x := Function.update_self _ _ _

def algebra : Algebra Symbol where
  U := Box M
  default _ := ⊥
  op s x y := match s with
    | .act (a := a) (b := b) t => put M b (denote M t (x a))
    | .pair a b => put M (.prod a b) (x a, y b)
    | _ => x
  rel s x y := match s with
    | .order a => x a ≤ y a
    | .check (g := g) p => holds M p (x g)
    | _ => False

abbrev firstOrder := (algebra M).model

variable {k : ℕ} {a b : Ty}

def act (t : Tm a b) (x : FOL.Term k) := unary (Symbol.act t) x
def constant (t : Tm .void a) : FOL.Term k := con (Symbol.act t)
def pack (a b : Ty) (x y : FOL.Term k) := binary (Symbol.pair a b) x y

/-- Application, FIX, conditionals, pairs and sums have explicit argument trees.
The open body of each lambda is stored in its symbol. -/
def lowerTm : {g a : Ty} → Tm g a → FOL.Term k → FOL.Term k
  | g, _, .input, x => act (.input : Tm g g) x
  | _, a, .par n, _ => constant (.par (a := a) n)
  | _, a, .uu, _ => constant (.uu (a := a))
  | _, _, .bit b, _ => constant (.bit b)
  | _, _, .void, _ => constant .void
  | _, _, .lam t, x => act (.lam t) x
  | _, b, .app (a := a) f t, x =>
    act (.app (.fst .input) .arg : Tm (.prod (.arr a b) a) b)
      (pack (.arr a b) a (lowerTm f x) (lowerTm t x))
  | _, a, .fix f, x => act (.fix .input : Tm (.arr a a) a) (lowerTm f x)
  | _, a, .cond p t u, x =>
    act (.cond (.fst .input) (.fst .arg) (.snd .arg) : Tm (.prod .tr (.prod a a)) a)
      (pack .tr (.prod a a) (lowerTm p x) (pack a a (lowerTm t x) (lowerTm u x)))
  | _, .prod a b, .pair t u, x => pack a b (lowerTm t x) (lowerTm u x)
  | _, a, .fst (b := b) p, x => act (.fst .input : Tm (.prod a b) a) (lowerTm p x)
  | _, b, .snd (a := a) p, x => act (.snd .input : Tm (.prod a b) b) (lowerTm p x)
  | _, .sum a b, .inl t, x => act (.inl .input : Tm a (.sum a b)) (lowerTm t x)
  | _, .sum a b, .inr t, x => act (.inr .input : Tm b (.sum a b)) (lowerTm t x)
  | _, c, .when (a := a) (b := b) f h t, x =>
    act (.when (.fst .input) (.fst .arg) (.snd .arg) :
        Tm (.prod (.arr a c) (.prod (.arr b c) (.sum a b))) c)
      (pack (.arr a c) (.prod (.arr b c) (.sum a b)) (lowerTm f x)
        (pack (.arr b c) (.sum a b) (lowerTm h x) (lowerTm t x)))
  | _, _, .sub t u, x => lowerTm t (lowerTm u x)

/-- Object connectives, equality and quantifiers lower to FOL constructors. -/
def lower : {g : Ty} → Form g → {k : ℕ} → FOL.Term k → FOL.Formula k
  | _, .bot, _, _ => .bot
  | g, .pred n, _, x => pred (Symbol.check (.pred (g := g) n)) x
  | _, .eq t u, _, x => .eq (lowerTm t x) (lowerTm u x)
  | _, .less (a := a) t u, _, x => rel (Symbol.order a) (lowerTm t x) (lowerTm u x)
  | _, .conj p q, _, x => .conj (lower p x) (lower q x)
  | _, .disj p q, _, x => .disj (lower p x) (lower q x)
  | _, .imp p q, _, x => .imp (lower p x) (lower q x)
  | g, .all (a := a) p, _, x => .all (lower p (pack g a x.shift (.var 0)))
  | g, .ex (a := a) p, _, x => .ex (lower p (pack g a x.shift (.var 0)))
  | _, .adm p, _, x => pred (Symbol.check (.adm p)) x
  | _, .sub p t, _, x => lower p (lowerTm t x)

def judgment {g} (p : Form g) : FOL.Seq := seq (lower p (.var (0 : Fin 1)))

/-- Laws can be used under FOL binders and local assumptions, at any environment term. -/
inductive Extra : Rules where
  | law {g k Γ} {p : Form g} (h : Law p) (x : FOL.Term k) : Extra [] ⟨k, Γ, lower p x⟩

abbrev system := extend Extra
abbrev sat (m : Model) (j : FOL.Seq) := j.ValidIn (firstOrder m)

end
end Silmaril.Logic.Isabelle.Logics.LCF
