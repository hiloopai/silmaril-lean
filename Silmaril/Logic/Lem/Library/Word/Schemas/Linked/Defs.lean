module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Reduction
public import Silmaril.Logic.Lem.Library.Word.Schemas.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Bindings

/-! # Typed templates for the linked Word functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked
open Elaboration Core CrossTarget Observations
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

abbrev Local (Γ : Ctx 0 m) := @Env _ _ (D d) Fin.elim0 Γ
abbrev Code (Γ : Ctx 0 m) (a : Ty 0) := Term (world d).frag Γ a

/-- A typed term in the final world with a compositional reading under binders.
Every reference is obtained from an installation or a checked dependency. -/
structure Template (Γ : Ctx 0 m) (a : Ty 0) where
  term : Code d Γ a
  run : Local d Γ → val d a
  law : ∀ ρ, @Term.eval _ (D d) _ (M d) Fin.elim0 _ _ _ term ρ = run ρ

def inst {u} (c : (world d).frag.Const u) (σ : Fin u.arity → Ty 0) (eq : u.body.subst σ = a)
    (v : val d a) (e : HEq (M d u c (fun i => @Ty.denote _ (D d) Fin.elim0 (σ i))) v) : Template d Γ a :=
  letI := D d
  let r : Ref (world d).frag 0 := ⟨u, c, σ⟩
  ⟨r.term eq, fun _ => v, fun ρ => eq_of_heq ((r.eval_term eq (M d) Fin.elim0 ρ).trans e)⟩

namespace Template
variable {d}
def var (i : Fin m) : Template d Γ (Γ i) := ⟨.var i, fun ρ => ρ i, fun _ => rfl⟩
def bool (x : Bool) : Template d Γ .bool := ⟨.bool x, fun _ => x, fun _ => rfl⟩
def lam (a : Ty 0) (u : Template d (Γ.push a) b) : Template d Γ (a.arr b) :=
  letI := D d
  ⟨.lam u.term, fun ρ x => u.run (ρ.push x), fun ρ => funext fun x => u.law (ρ.push x)⟩
def ap (f : Template d Γ (a.arr b)) (u : Template d Γ a) : Template d Γ b :=
  ⟨.app f.term u.term, fun ρ => f.run ρ (u.run ρ), fun ρ => by simp only [Term.eval, f.law, u.law]⟩
def ap2 (f : Template d Γ (a.arr (b.arr c))) (u : Template d Γ a) (v : Template d Γ b) :=
  (f.ap u).ap v
def closed (f : Template d Fin.elim0 a) := f.run (fun i => i.elim0)

abbrev Known (d : Standard.Linked t ss) (a : Ty 0) (x : val d a) :=
  {u : Code d Fin.elim0 a // eval d u = x}
def use {x : val d a} (u : Known d a x) : Template d Γ a :=
  ⟨Indreln.Binders.rename (fun i => i.elim0) u.val, fun _ => x, fun ρ => by
    rw [Indreln.Binders.eval_rename]
    exact (congrArg _ (funext fun i => i.elim0)).trans u.property⟩

theorem dataAt {w : World} {E} (h : w.types = E) (on : w.rules.isSome) :
    letI := E; (w.runtimeAt h).reduct w.data = Data.model := by cases h; exact w.dataLaw on
theorem listsAt {w : World} {E} (h : w.types = E) (on : w.rules.isSome) :
    letI := E; (w.runtimeAt h).reduct w.lists = Lists.model := by cases h; exact w.listsLaw on

def data (t : Term Data.fragment Γ a) (x : val d a)
    (law : ∀ ρ, @Term.eval _ (D d) _ (@Data.model (D d)) Fin.elim0 _ _ _ t ρ = x) : Template d Γ a :=
  ⟨t.map (world d).data, fun _ => x, fun ρ => by
    let _ := D d
    unfold M; rw [Term.eval_map, dataAt (carriers d) (Reduction.enabled d)]
    exact law ρ⟩
def lists (t : Term Lists.fragment Γ a) (x : val d a)
    (law : ∀ ρ, @Term.eval _ (D d) _ (@Lists.model (D d)) Fin.elim0 _ _ _ t ρ = x) : Template d Γ a :=
  ⟨t.map (world d).lists, fun _ => x, fun ρ => by
    let _ := D d
    unfold M; rw [Term.eval_map, listsAt (carriers d) (Reduction.enabled d)]
    exact law ρ⟩
def pair (x : Template d Γ a) (y : Template d Γ b) : Template d Γ (a.prod b) :=
  (data (Data.pair a b) Prod.mk (fun ρ => @Data.eval_pair (D d) _ _ _ _ ρ _ _)).ap2 x y
def fst (x : Template d Γ (a.prod b)) : Template d Γ a :=
  (data (Data.fst a b) Prod.fst (fun ρ => @Data.eval_fst (D d) _ _ _ _ ρ _ _)).ap x
def snd (x : Template d Γ (a.prod b)) : Template d Γ b :=
  (data (Data.snd a b) Prod.snd (fun ρ => @Data.eval_snd (D d) _ _ _ _ ρ _ _)).ap x
def cond (p : Template d Γ .bool) (x y : Template d Γ a) : Template d Γ a :=
  let f := data (d := d) (Γ := Γ) (Data.cond a) (fun (b : Bool) u v => if b then u else v)
    (fun ρ => funext fun p => funext fun u => funext fun v => @Data.eval_cond (D d) _ _ _ _ ρ a p u v)
  (f.ap2 p x).ap y
def nil : Template d Γ bits :=
  lists (Lists.nil .bool) [] (fun ρ => @Lists.eval_nil (D d) _ _ _ _ ρ _)
def cons (x : Template d Γ .bool) (y : Template d Γ bits) : Template d Γ bits :=
  (lists (Lists.cons .bool) List.cons (fun ρ => @Lists.eval_cons (D d) _ _ _ _ ρ _)).ap2 x y
def fold (f : Template d Γ (.arr .bool (a.arr a))) (z : Template d Γ a)
    (xs : Template d Γ bits) : Template d Γ a :=
  let r := lists (d := d) (Γ := Γ) (Lists.foldr .bool a) List.foldr (fun ρ => @Lists.eval_foldr (D d) _ _ _ _ ρ _ _)
  (r.ap2 f z).ap xs

theorem atEval {A B : TypeModel} (h : A = B) {n} {a : Ty n}
    {f : (δ : TyEnv n) → @Val _ A δ a} {g : (δ : TyEnv n) → @Val _ B δ a}
    (eq : HEq f g) (δ) : HEq (f δ) (g δ) := by cases h; cases eq_of_heq eq; rfl

def lit (x : Scalar.Sym ⟨0, a⟩) (y : val d a)
    (h : HEq (Scalar.model d.prepared.types _ x Fin.elim0) y) : Template d Γ a :=
  let u := Compound.scalarSymbol d x
  inst d u.val Ty.param a.subst_id y (by
    have eq := d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm
    exact (tr (carriers d) u.val Fin.elim0).symm.trans ((atEval eq u.property _).trans h))

def numeral (i : Nat) : Template d Γ Scalar.numeral := lit (.numeral i) i .rfl
def op (e : Scalar.External) : Template d Γ e.ty :=
  lit (.external e) (e.meaning (Numbers.FixedTypes.extend ((P d).extend d.prepared.types)) Fin.elim0) (by
    cases e <;> try rfl
    all_goals cases ‹Scalar.Number› <;> rfl)
def nat (i : Nat) : Template d Γ .nat := (op (.fromNumeral .nat)).ap (numeral i)
end Template

open Linked.Template
abbrev Spine (a : Ty 0) := bits.prod a
abbrev T0 (a : Ty 0) := Template d Fin.elim0 a
/-- The folded pair retains the sublist alongside the recursive result. -/
def spine (a : Ty 0) (next : Template d ((Γ.push .bool).push (Spine a)) a)
    (init : Template d Γ a) (xs : Template d Γ bits) : Template d Γ a :=
  (fold (lam .bool (lam (Spine a) ((cons (var 1) (var 0).fst).pair next))) (nil.pair init) xs).snd

abbrev Bs := List Bool

def roll {A} (f : Bool → Bs → A → A) (z : A) (xs : Bs) :=
  xs.foldr (fun b (p : Bs × A) => (b :: p.1, f b p.1 p.2)) ([], z)
abbrev recOn {A} (f : Bool → Bs → A → A) (z : A) (xs : Bs) := (roll f z xs).2

/-- Compare both terms in the same world after value-preserving reductions.
The template equation alone says nothing about the linked body. -/
def checked {x : val d a} (k : List Key) (source : Closed (world d).frag a)
    (p : T0 d a) (proof : p.closed = x) : Option (PLift (eval d source = x)) := do
  let ⟨h⟩ ← Reduction.matches? d k source p.term
  return ⟨h.trans ((p.law _).trans proof)⟩

def atBool (k : Key) (a : Ty 0) : Option (Closed (world d).frag a) := do
  let ⟨s, c⟩ ← (world d).lookup k
  let r : Ref (world d).frag 0 := ⟨s, c, fun _ => .bool⟩
  if h : r.type = a then return r.term h else none

def verify {x : val d a} (key : Key) (keep : List Key) (p : T0 d a) (eq : p.closed = x) :
    Option (Known d a x) := do
  let u ← atBool d key a
  let ⟨h⟩ ← checked d keep u p eq
  return ⟨u, h⟩

abbrev fns (e : Exports (world d)) := project e (M d)

def pat {s} (q : Pattern.Primitives.Sym s) (σ : Fin s.arity → Ty 0) (hit : s.body.subst σ = a)
    (v : val d a) (h : HEq (@Pattern.Primitives.model (world d).types s q
      (fun i => @Ty.denote _ (D d) Fin.elim0 (σ i))) v) : Template d Γ a :=
  letI := (world d).types
  let inc := (Compound.literalTests d).tests
  inst d (inc.hom s q) σ hit v (by
    have eq := congrFun (congrFun (congrFun inc.agrees s) q) (fun i => @Ty.denote _ (D d) Fin.elim0 (σ i))
    exact (tr (carriers d) _ _).symm.trans ((heq_of_eq eq).trans h))

def cmpNat (e : Exports (world d)) (k : Ty 0) [DecidableEq (val d k)] : Template d Γ (Basic.cmpTy k) :=
  inst d e.eq.val (fun _ => k) rfl (fun (x y : val d k) => decide (x = y)) (by exact Proofs.equality d e k)

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked
