module

public import Silmaril.Logic.Isabelle.Logics.Computational.Thms
public import Silmaril.Logic.Isabelle.Logics.CCL.Sets.Thms

/-! # Programs, sets and their first-order symbols in Isabelle/CCL -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

open Computational

/-- Set parameters are unrestricted. Tarski unfolding must test monotonicity. -/
inductive MapExp where
  | par (n : ℕ)
  | id | compl
  | gen (twoSided : Bool)
  deriving Countable, Repr, DecidableEq

inductive SetExp where
  | collect (predicate : ℕ)
  | empty
  | singleton (x : Term)
  | cup (a b : SetExp)
  | cap (a b : SetExp)
  | map (f : MapExp) (a : SetExp)
  | closure (f : MapExp) (a : SetExp)
  | lfp (f : MapExp)
  | gfp (f : MapExp)
  deriving Countable, Repr, DecidableEq

structure Model where
  pred : ℕ → Program → Prop
  maps : ℕ → Set Program → Set Program

def standard : Model := ⟨fun _ _ => True, fun _ A => A⟩

def MapExp.denote (M : Model) : MapExp → Set Program → Set Program
  | .par n => M.maps n
  | .id => _root_.id
  | .compl => (·ᶜ)
  | .gen q => CCL.gen q

def SetExp.denote (M : Model) : SetExp → Set Program
  | .collect n => {x | M.pred n x}
  | .empty => ∅
  | .singleton x => {cls x}
  | .cup a b => a.denote M ∪ b.denote M
  | .cap a b => a.denote M ∩ b.denote M
  | .map f a => f.denote M (a.denote M)
  | .closure f a => CCL.closure (f.denote M) (a.denote M)
  | .lfp f => CCL.lfp (f.denote M)
  | .gfp f => CCL.gfp (f.denote M)

inductive Symbol where
  | bit (b : Bool)
  | body (b : Body) (capture : Term)
  | cases (d e : Term) (p l : Body)
  | set (a : SetExp)
  | map (f : MapExp)
  | cap | cup | order | mem
  | test (n : ℕ)
  | eval (t : Term) (v : Value)
  deriving Countable

instance : Inhabited Symbol := ⟨.order⟩

noncomputable section

/-- Both projections are surjective. Object equality of closed program terms
uses behavioral classes; evaluation tests retain their original syntax. -/
abbrev Box := Program × Set Program
def obj (t : Term) : Box := (cls t, ∅)
def setBox (a : Set Program) : Box := (cls .bot, a)
def reprTerm (x : Box) : Term := Quotient.out x.1

def algebra (M : Model) : Algebra Symbol where
  U := Box
  default := obj .bot
  op s x y := match s with
    | .bit b => obj (.bit b)
    | .body b c => obj (b.run c (reprTerm x) (reprTerm y))
    | .cases d e p l => obj (.cases (reprTerm x) d e p l (reprTerm y))
    | .set a => setBox (a.denote M)
    | .map f => setBox (f.denote M x.2)
    | .cap => setBox (x.2 ∩ y.2)
    | .cup => setBox (x.2 ∪ y.2)
    | _ => x
  rel s x y := match s with
    | .order => Below (reprTerm x) (reprTerm y)
    | .mem => x.1 ∈ y.2
    | .test n => M.pred n x.1
    | .eval t v => Eval t v
    | _ => False

abbrev firstOrder (M : Model) := (algebra M).model

variable {k : ℕ}

def call (b : Body) (c : Term) (x : FOL.Term k) := binary (Symbol.body b c) x x

/-- The two suspended case alternatives and branch code live in the case symbol. -/
def quote : Term → FOL.Term k
  | .bit b => con (Symbol.bit b)
  | .pair x y => binary (Symbol.body (.pair .x .y) .tt) (quote x) (quote y)
  | .app x y => binary (Symbol.body (.app .x .y) .tt) (quote x) (quote y)
  | .lam b e => call (.lam b .x) .tt (quote e)
  | .cases t d e p l c => binary (Symbol.cases d e p l) (quote t) (quote c)

def mapSet (f : MapExp) (a : FOL.Term k) := unary (Symbol.map f) a

def quoteSet : SetExp → FOL.Term k
  | .cup a b => binary Symbol.cup (quoteSet a) (quoteSet b)
  | .cap a b => binary Symbol.cap (quoteSet a) (quoteSet b)
  | .map f a => mapSet f (quoteSet a)
  | a => con (Symbol.set a)

/-- Extract one program coordinate before comparing possibly open terms. -/
def project (x : FOL.Term k) := call .x .tt x

def mem (x a : FOL.Term k) := rel Symbol.mem x a
def less (x y : FOL.Term k) := rel Symbol.order x y
def subset (a b : FOL.Term k) : FOL.Formula k :=
  .all (.imp (mem (.var 0) a.shift) (mem (.var 0) b.shift))

def mono (f : MapExp) : FOL.Formula 0 :=
  .all (.all (.imp (subset (.var 1) (.var 0)) (subset (mapSet f (.var 1)) (mapSet f (.var 0)))))

def equal (s t : Term) : FOL.Formula 0 := .eq (quote s) (quote t)
def po (s t : Term) : FOL.Formula 0 := less (quote s) (quote t)
def member (t : Term) (a : SetExp) : FOL.Formula 0 := mem (quote t) (quoteSet a)
def included (a b : SetExp) : FOL.Formula 0 := subset (quoteSet a) (quoteSet b)
def setEq (a b : SetExp) : FOL.Formula 0 := .eq (quoteSet a) (quoteSet b)

/-- Pointwise test of two functions on every program. -/
def functionTest (a : SetExp) (b : Body) (c : Term) (b' : Body) (c' : Term) : FOL.Formula 0 :=
  .all (mem (binary (Symbol.body (.pair .x .y) .tt)
    (call b c (.var 0)) (call b' c' (.var 0))) (quoteSet a))

/-- Eliminate the existential head witnesses in SIM using projections and eta.
Only EQgen requires the second bottom in the divergence case. -/
def generator (q : Bool) (a : SetExp) (s t : Term) : FOL.Formula 0 :=
  let bottom := if q then (equal s .bot).conj (equal t .bot) else equal s .bot
  let bit := fun b => (equal s (.bit b)).conj (equal t (.bit b))
  let pair := (equal s s.repair).conj ((equal t t.repair).conj
    ((member (.pair s.fst t.fst) a).conj (member (.pair s.snd t.snd) a)))
  let lam := (equal s s.eta).conj ((equal t t.eta).conj
    (functionTest a (.app .env .x) s (.app .env .x) t))
  bottom.disj ((bit true).disj ((bit false).disj (pair.disj lam)))

/-- An auxiliary meta-judgment, indexed by exact program and result syntax. -/
def evaluation (t : Term) (v : Value) : FOL.Seq := seq (k := 0) (prop (Symbol.eval t v))

end
end Silmaril.Logic.Isabelle.Logics.CCL
