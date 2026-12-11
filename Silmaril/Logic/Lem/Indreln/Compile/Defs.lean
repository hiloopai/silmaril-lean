module

public import Silmaril.Logic.Lem.Indreln.Compile.Quantifier
public import Silmaril.Logic.Lem.Indreln.Defs
public import Silmaril.Logic.Lem.Indreln.Binders.Defs
public import Silmaril.Logic.Lem.Core.Library.Defs

/-! # Elimination of an inductive block into nonrecursive Core declarations

The body for a predicate applied to arguments asks whether every family
of predicates satisfying every rule accepts those arguments. Only the
earlier symbols, Boolean conditionals and full universal quantification
are used. No recursive symbol or least fixed point is a primitive.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln

open Core Binders

variable {T : TypeModel} {n m d k : Nat} {F : Fragment} {σ : Signature n m} {Γ : Ctx n d} {Δ : Ctx n k}

abbrev predicateTypes (σ : Signature n m) : Ctx n m := fun i => predTy (σ i).types

/-- Read a tuple of Core predicates extensionally. -/
def relations {δ : TyEnv n} (ps : Env δ (predicateTypes σ)) : Relations T σ δ :=
  fun i => {xs | applyPred (σ i).types (ps i) xs = true}

open Classical in
noncomputable def characteristic {δ : TyEnv n} (X : Relations T σ δ) :
    Env δ (predicateTypes σ) :=
  fun i => Curried.curry δ (σ i).types .bool (fun xs => decide (xs ∈ X i))

inductive Symbol (σ : Signature n m) : Scheme → Type where
  | rel (i : Fin m) : Symbol σ ⟨n, predicateTypes σ i⟩

def declarations (σ : Signature n m) : Fragment := ⟨Symbol σ⟩

namespace Compile

abbrev language (F : Fragment) : Fragment := F.sum (Data.fragment.sum ⟨Quantifier⟩)

noncomputable def model (M : Model F) : Model (language F) :=
  M.sum (Data.model.sum quantifierModel)

abbrev Formula (F : Fragment) (Γ : Ctx n d) := Term (language F) Γ .bool

def cond (p q r : Formula F Γ) : Formula F Γ :=
  .app (.app (.app ((Data.cond .bool).map (Hom.left.comp Hom.right)) p) q) r

def all (a : Ty n) (t : Formula F (Γ.push a)) : Formula F Γ :=
  .app (.global (F := language F) ⟨_, Sum.inr (Sum.inr Quantifier.all), fun _ => a⟩) (.lam t)

def alls {k : Nat} {Γ : Ctx n k} : {d : Nat} → (ts : Ctx n d) →
    Formula F (under Γ ts) → Formula F Γ
  | 0, _, t => t
  | _ + 1, ts, t => all (ts 0) (alls (Fin.tail ts) t)

def expr {a : Ty n} (v : Ren Γ Δ) (t : Term F Γ a) : Term (language F) Δ a :=
  (rename v t).map Hom.left

def atom (p : Ren (predicateTypes σ) Δ) (v : Ren Γ Δ) (a : Atom F σ Γ) : Formula F Δ :=
  Term.apps (as := (σ a.rel).types) (p.var a.rel) fun j => expr v (a.args j)

def premise (p : Ren (predicateTypes σ) Δ) (v : Ren Γ Δ) : Premise F σ Γ → Formula F Δ
  | .test t => expr v t
  | .call a => atom p v a
  | .both l r => cond (premise p v l) (premise p v r) (.bool false)
  | .either l r => cond (premise p v l) (.bool true) (premise p v r)

def clause (p : Ren (predicateTypes σ) Δ) (r : Rule F σ) : Formula F Δ :=
  let preds := p.comp (outer Δ r.locals.types)
  let vars := inner Δ r.locals.types
  alls r.locals.types (cond (premise preds vars r.premise) (atom preds vars r.head) (.bool true))

def clauses (p : Ren (predicateTypes σ) Δ) : List (Rule F σ) → Formula F Δ
  | [] => .bool true
  | r :: rs => cond (clause p r) (clauses p rs) (.bool false)

/-- A test for closedness in any enclosing context. -/
abbrev Test (F : Fragment) (σ : Signature n m) :=
  ∀ {d} {Γ : Ctx n d}, Ren (predicateTypes σ) Γ → Formula F Γ

/-- Membership in every family satisfying the test. -/
def intersectionIn (Γ : Ctx n d)
    (test : ∀ {l} {Ξ : Ctx n l}, Ren Γ Ξ → Ren (predicateTypes σ) Ξ → Formula F Ξ) (i : Fin m) :
    Term (language F) Γ (predicateTypes σ i) :=
  let ts := (σ i).types
  let ps := predicateTypes σ
  let ctx := under Γ ts
  let preds := inner ctx ps
  let env := (outer Γ ts).comp (outer ctx ps)
  let args := (inner Γ ts).comp (outer ctx ps)
  let conclusion := Term.apps (as := ts) (preds.var i) args.var
  lams ts (alls ps (cond (test env preds) conclusion (.bool true)))

def intersection (test : Test F σ) (i : Fin m) :
    Term (language F) (Fin.elim0 : Ctx n 0) (predicateTypes σ i) :=
  intersectionIn Fin.elim0 (fun _ p => test p) i

/-- The closed Core term for the ith member of the block. -/
def declaration (B : Block F σ) (i : Fin m) :
    Term (language F) (Fin.elim0 : Ctx n 0) (predicateTypes σ i) :=
  intersection (fun p => clauses p B.rules) i

/-- Instantiate a generated predicate at an open call over the earlier fragment. -/
def query (B : Block F σ) (a : Atom F σ Γ) : Formula F Γ :=
  Term.apps (as := (σ a.rel).types) (rename (fun i => i.elim0) (declaration B a.rel))
    (fun j => (a.args j).map Hom.left)

/-- Call the generated global at the block's type parameters, without
inlining its body. This term can be used as a test in a later block. -/
def invoke (a : Atom F σ Γ) : Term (F.sum (declarations σ)) Γ .bool :=
  Term.apps (as := (σ a.rel).types) (global (Sum.inr (Symbol.rel a.rel)))
    (fun j => (a.args j).map Hom.left)

def definitions (B : Block F σ) : Definitions (language F) (declarations σ)
  | _, .rel i => declaration B i

/-- Hide the auxiliary logical symbols from subsequent declarations. -/
noncomputable def extend (B : Block F σ) (M : Model F) : Model (F.sum (declarations σ)) :=
  M.sum ((definitions B).model (model M))

end Compile
end Silmaril.Logic.Lem.Indreln
