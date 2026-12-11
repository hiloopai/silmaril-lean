module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Check

/-! # Checking products and conditionals inside linked Word bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Reduction
open Elaboration Core Directives
variable {w : World} {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}
abbrev T (w : World) (Γ : Ctx 0 m) := Term w.frag Γ
/-- Equality with the input in every local environment, including under lambdas. -/
abbrev Result (x : T w Γ a) :=
  {y : T w Γ a // letI := w.types; ∀ δ ρ, y.eval w.runtime δ ρ = x.eval w.runtime δ ρ}
def same (x y : T w Γ a) : Option (PLift (x = y)) := do
  let ⟨h⟩ ← Linker.sameSyntaxWith w.symbolEq x.erase y.erase
  return ⟨Term.erase_injective h⟩
def cut (a : Ty 0) (u : T w Γ b) : Option {r : T w Γ (a.arr b) × T w Γ a // u = r.1.app r.2} :=
  match u with
  | .app (a := c) f x => if h : c = a then some (h ▸ ⟨(f, x), rfl⟩) else none
  | _ => none

variable (on : w.rules.isSome)
def first (f : T w Γ ((a.prod b).arr a)) (x : T w Γ (a.prod b)) : Option (Result (f.app x)) := do
  let ⟨e⟩ ← same f ((Data.fst a b).map w.data)
  let ⟨⟨g, v⟩, h⟩ ← cut b x
  let ⟨⟨p, u⟩, k⟩ ← cut a g
  let ⟨l⟩ ← same p ((Data.pair a b).map w.data)
  return ⟨u, by
    let _ := w.types
    intro δ ρ; simp only [e, h, k, l, Term.eval, Term.eval_map, w.dataLaw on, Data.eval_fst, Data.eval_pair]⟩

def second (f : T w Γ ((a.prod b).arr b)) (x : T w Γ (a.prod b)) : Option (Result (f.app x)) := do
  let ⟨e⟩ ← same f ((Data.snd a b).map w.data)
  let ⟨⟨g, v⟩, h⟩ ← cut b x
  let ⟨⟨p, u⟩, k⟩ ← cut a g
  let ⟨l⟩ ← same p ((Data.pair a b).map w.data)
  return ⟨v, by
    let _ := w.types
    intro δ ρ; simp only [e, h, k, l, Term.eval, Term.eval_map, w.dataLaw on, Data.eval_snd, Data.eval_pair]⟩

def cond (p : T w Γ .bool) (u v : T w Γ a) :=
  (((Data.cond a).map w.data).app p |>.app u).app v

theorem cond_eq (on : w.rules.isSome) (p : T w Γ .bool) (u v : T w Γ a) :
    letI := w.types
    ∀ δ ρ, (cond p u v).eval w.runtime δ ρ =
      if (show Bool from p.eval w.runtime δ ρ) = true then u.eval w.runtime δ ρ else v.eval w.runtime δ ρ := by
  let _ := w.types
  intro δ ρ; simp only [cond, Term.eval, Term.eval_map, w.dataLaw on]; exact Data.eval_cond _ _ _ _ _ _

def switch (p : T w Γ .bool) (u v : T w Γ a) : Option (Result (cond p u v)) :=
  if let some ⟨e⟩ := same p (.bool true) then some ⟨u, by intro δ ρ; rw [cond_eq on, e]; rfl⟩
  else if let some ⟨e⟩ := same p (.bool false) then some ⟨v, by intro δ ρ; rw [cond_eq on, e]; rfl⟩
  else if let some ⟨e⟩ := same u v then some ⟨u, by intro δ ρ; rw [cond_eq on, e, ite_self]⟩
  else if h : a = .bool then do
    let ⟨e⟩ ← same (h ▸ u) (.bool true)
    let ⟨f⟩ ← same (h ▸ v) (.bool false)
    return ⟨h.symm ▸ p, by
      cases h; change u = _ at e; change v = _ at f
      intro δ ρ; rw [cond_eq on, e, f]
      cases @Term.eval _ w.types _ w.runtime δ _ _ _ p ρ <;> rfl⟩
  else none

def branch (f : T w Γ (a.arr a)) (x : T w Γ a) : Option (Result (f.app x)) := do
  let ⟨⟨g, u⟩, h⟩ ← cut a f
  let ⟨⟨i, p⟩, e⟩ ← cut .bool g
  let ⟨t⟩ ← same i ((Data.cond a).map w.data)
  let y ← switch on p u x
  have eq : cond p u x = f.app x := by rw [h, e, t]; rfl
  return eq ▸ y

def project : {a b : Ty 0} → (f : T w Γ (a.arr b)) → (x : T w Γ a) → Option (Result (f.app x))
  | .prod p q, r, f, x =>
    ((if e : r = p then
      let f' : T w Γ ((p.prod q).arr p) := e ▸ f
      (first on f' x).map fun y => ⟨e.symm ▸ y.val, by cases e; exact y.property⟩
    else none) <|>
    (if e : r = q then
      let f' : T w Γ ((p.prod q).arr q) := e ▸ f
      (second on f' x).map fun y => ⟨e.symm ▸ y.val, by cases e; exact y.property⟩
    else none))
  | _, _, _, _ => none

def apply (f : T w Γ (a.arr b)) (x : T w Γ a) : Result (f.app x) :=
  let c := if h : b = a then
    let f' : T w Γ (a.arr a) := h ▸ f
    (branch on f' x).map fun y => (⟨h.symm ▸ y.val, by cases h; exact y.property⟩ : Result (f.app x))
  else none
  (c <|> project on f x).getD ⟨Inline.apply f x, fun δ ρ => @Inline.eval_apply _ w.types _ _ _ _ _ w.runtime δ f x ρ⟩

def simplify : {m : Nat} → {Γ : Ctx 0 m} → {a : Ty 0} → (x : T w Γ a) → Result x
  | _, _, _, .app f x =>
    let u := simplify f
    let v := simplify x
    let z := apply on u.val v.val
    ⟨z.val, fun δ ρ => (z.property δ ρ).trans (by simp only [Term.eval, u.property δ ρ, v.property δ ρ])⟩
  | _, _, _, .lam u =>
    let v := simplify u
    ⟨.lam v.val, fun δ ρ => funext fun x => v.property δ (@Env.push _ _ w.types _ _ _ ρ x)⟩
  | _, _, _, x => ⟨x, fun _ _ => rfl⟩

open CrossTarget Standard.VerifiedTargets
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

theorem enabled : (world d).rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl

/-- Unfold the actual link down to the named dependencies, then simplify the
administrative branches and projections introduced by pattern compilation. -/
def reduced (keep : List Key) (x : Closed (world d).frag a) : Closed (world d).frag a :=
  (simplify (enabled d) (Linker.beta (unfoldTerm d.development.files.extension keep.contains x))).val

theorem valueAt {u v : Closed w.frag a} {D} (h : w.types = D)
    (e : @Term.value _ w.types _ _ w.runtime u Fin.elim0 = @Term.value _ w.types _ _ w.runtime v Fin.elim0) :
    @Term.value _ D _ _ (w.runtimeAt h) u Fin.elim0 = @Term.value _ D _ _ (w.runtimeAt h) v Fin.elim0 := by
  cases h; exact e

theorem reduced_eq (keep : List Key) (x : Closed (world d).frag a) :
    Observations.eval d (reduced d keep x) = Observations.eval d x := by
  let _ := (world d).types; apply valueAt (Observations.carriers d)
  unfold reduced Term.value
  rw [(simplify _ _).property, Linker.eval_beta, unfold_eval _ (Development.adaptedModel d.development).property]

def matches? (keep : List Key) (x y : Closed (world d).frag a) :
    Option (PLift (Observations.eval d x = Observations.eval d y)) := do
  let ⟨e⟩ ← same (reduced d keep x) (reduced d keep y)
  return ⟨(reduced_eq d keep x).symm.trans ((congrArg _ e).trans (reduced_eq d keep y))⟩

end Silmaril.Logic.Lem.Library.Word.Schemas.Reduction
