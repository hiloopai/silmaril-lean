module

public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Recursion.Ranked.Quotient

/-! # Recognizing a certified quotient through actual dictionary definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked
open Core
open Elaboration (World)
open Directives
open Directives.Linker (sameSyntaxWith)
open Indreln.Binders

variable {F : Fragment} {n d k : Nat} {a : Ty n}

private theorem rename_cast {Γ : Ctx n d} {Δ : Ctx n k} (r : Ren Γ Δ) {b : Ty n} (h : a = b)
    (t : Term F Γ a) : rename r (h ▸ t) = h ▸ rename r t := by cases h; rfl

/-- Partial inverse of a variable renaming. In particular, dropping a
binder must not lose a use of it hidden in a lambda. -/
def narrow {d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k} (r : Ren Γ Δ) {a : Ty n}
    (t : Term F Δ a) : Option {u : Term F Γ a // rename r u = t} :=
  match t with
  | .var i => do
    let j ← (List.finRange d).find? (fun j => (r j).val == i)
    if h : (r j).val = i then
      let eq : Γ j = Δ i := (r j).property.symm.trans (congrArg Δ h)
      return ⟨eq ▸ .var j, by subst i; rw [rename_cast]; simp [rename, Ren.var, eqRec_eq_cast]⟩
    else none
  | .global g => some ⟨.global g, rfl⟩
  | .bool x => some ⟨.bool x, rfl⟩
  | .lam t => do
    let ⟨u, e⟩ ← narrow (r.push _) t
    return ⟨.lam u, congrArg Term.lam e⟩
  | .app f t => do
    let ⟨g, ef⟩ ← narrow r f
    let ⟨u, et⟩ ← narrow r t
    return ⟨.app g u, congrArg₂ Term.app ef et⟩

variable (w : World)

/-- A key is only an index. Check the complete scheme and identity
against the stored definition before using its runtime agreement. -/
def saved (s : Scheme) (c : w.frag.Const s) :
    let _ := w.types
    Option {t : Elaboration.Body w.frag s // t.value w.runtime = w.runtime s c} := do
  let .definition key := w.observe s c | none
  let ⟨q, sym, _, t, agrees⟩ ← w.bodyAt key
  if h : q = s then
    let ⟨same⟩ ← w.symbolEq s (h ▸ sym) c
    return ⟨h ▸ t, by cases h; cases same; exact (funext agrees).symm⟩
  else none

def savedRules : Inline.Rules w.frag := fun s c => (saved w s c).map Subtype.val

theorem saved_agrees : @Inline.Rules.Agrees _ w.types (savedRules w) w.runtime := by
  intro s c t h
  obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact b.property

abbrev binary (a : Ty 0) := Ty.arr a (.arr a a)

def Divides {a : Ty 0} (t : Term w.frag Fin.elim0 (binary a)) : Prop :=
  letI := w.types
  Val Fin.elim0 a = Nat ∧ HEq (t.value w.runtime Fin.elim0) Nat.div

/-- Test the actual basis symbol, independently of the name used to reach it. -/
def primitive {a : Ty 0} (t : Term w.frag Fin.elim0 (binary a)) : Option (PLift (Divides w t)) := do
  letI := w.types
  match e : t.erase with
  | .global r => do
    let .quotient arg _ carrier law := w.observe r.scheme r.sym | none
    if h : arg = a ∧ r.type = binary a then
      have et : t = r.term h.2 := Term.erase_injective (e.trans (Ref.erase_term _ _).symm)
      return ⟨h.1 ▸ carrier, by rw [et]; exact (r.eval_term _ _ _ _).trans (law _)⟩
    else none
  | _ => none

/-- Recheck an erased subtree without comparing or interpreting its symbols. -/
def recover {Γ : Ctx n d} (t : Linked F n d) (a : Ty n) :
    Option {u : Term F Γ a // u.erase = t} :=
  match h : t.check Γ a with
  | none => none
  | some u => some ⟨u, (Linked.check_eq_some_iff u).mp h⟩

def first {a b : Ty 0} (x : Term w.frag Fin.elim0 a) (y : Term w.frag Fin.elim0 b) :
    Term w.frag Fin.elim0 a :=
  .app ((Data.fst a b).map w.data) (.app (.app ((Data.pair a b).map w.data) x) y)

theorem first_value {a b : Ty 0} (x : Term w.frag Fin.elim0 a) (y : Term w.frag Fin.elim0 b)
    (on : w.rules.isSome) :
    let _ := w.types
    (first w x y).value w.runtime Fin.elim0 = x.value w.runtime Fin.elim0 := by
  let _ := w.types
  simp only [first, Term.value, Term.eval, Term.eval_map, w.dataLaw on]
  rfl

/-- Check both instantiated product operations. The field itself can be
opaque to symbol comparison. -/
def project {a : Ty 0} (t : Term w.frag Fin.elim0 a) (on : w.rules.isSome) :
    Option {v : Term w.frag Fin.elim0 a //
      @Term.value _ w.types _ _ w.runtime v Fin.elim0 = @Term.value _ w.types _ _ w.runtime t Fin.elim0} :=
  match h : t.erase with
  | .app p (.app (.app mk x) y) => do
    let ⟨b, _⟩ ← y.infer Fin.elim0
    let ⟨x', hx⟩ ← recover (Γ := Fin.elim0) x a
    let ⟨y', hy⟩ ← recover (Γ := Fin.elim0) y b
    let ⟨hp⟩ ← sameSyntaxWith w.symbolEq p ((Data.fst (Γ := Fin.elim0) a b).map w.data).erase
    let ⟨hm⟩ ← sameSyntaxWith w.symbolEq mk ((Data.pair (Γ := Fin.elim0) a b).map w.data).erase
    have eq : t = first w x' y' := Term.erase_injective (by rw [h, hp, hm, first, Term.erase, Term.erase,
      Term.erase, hx, hy])
    return ⟨x', by rw [eq]; exact (first_value w x' y' on).symm⟩
  | _ => none

/-- Agreement on the closed value of a dictionary field. -/
abbrev Reduced {a : Ty 0} (t : Term w.frag Fin.elim0 a) :=
  {u : Term w.frag Fin.elim0 a //
    @Term.value _ w.types _ _ w.runtime u Fin.elim0 = @Term.value _ w.types _ _ w.runtime t Fin.elim0}

def projectTail {a : Ty 0} (t : Term w.frag Fin.elim0 a) (on : w.rules.isSome) :
    Option (Reduced w t) :=
  match h : t.erase with
  | .app p (.app (.app mk x) y) => do
    let _ := w.types
    let ⟨b, _⟩ ← x.infer Fin.elim0
    let ⟨x', hx⟩ ← recover (Γ := Fin.elim0) x b
    let ⟨y', hy⟩ ← recover (Γ := Fin.elim0) y a
    let snd := (Data.snd (Γ := Fin.elim0) b a).map w.data
    let pair := (Data.pair (Γ := Fin.elim0) b a).map w.data
    let ⟨hp⟩ ← sameSyntaxWith w.symbolEq p snd.erase
    let ⟨hm⟩ ← sameSyntaxWith w.symbolEq mk pair.erase
    have eq : t = .app snd (.app (.app pair x') y') :=
      Term.erase_injective (by simp only [h, hp, hm, Term.erase, hx, hy])
    return ⟨y', by simp only [eq, snd, pair, Term.value, Term.eval, Term.eval_map, w.dataLaw on]; rfl⟩
  | _ => none

/-- Follow a spine of projections in a multi-method dictionary. Check
the pair and the selector at each level, without evaluating any field. -/
def projections (on : w.rules.isSome) {a : Ty 0} :
    Nat → (t : Term w.frag Fin.elim0 a) → Reduced w t
  | k+1, .app f x =>
    let y := projections on k x
    let u := Term.app f y.val
    let r := (project w u on <|> projectTail w u on).getD ⟨u, rfl⟩
    ⟨r.val, r.property.trans (congrArg (@Term.value _ w.types _ _ w.runtime f Fin.elim0) y.property)⟩
  | _, t => ⟨t, rfl⟩

def field (on : w.rules.isSome) {a : Ty 0} (t : Term w.frag Fin.elim0 a) : Reduced w t :=
  letI := w.types
  let u := Inline.expand (savedRules w).templates t
  let v := projections w on 8 u
  ⟨v.val, v.property.trans (Inline.eval_rules w.runtime Fin.elim0 _ (saved_agrees w) t _)⟩

/-- Bounded unfolding of agreeing saved bodies, beta reduction, and
first projection suffice for ordinary one-method division dictionaries. -/
def division {a : Ty 0} (on : w.rules.isSome) :
    Nat → (t : Term w.frag Fin.elim0 (binary a)) → Option (PLift (Divides w t))
  | 0, t => primitive w t
  | fuel+1, t => primitive w t <|> do
    let _ := w.types
    let u := Inline.expand (savedRules w).templates t
    let v := (project w u on).getD ⟨u, rfl⟩
    let ⟨h, eq⟩ ← division on fuel v.val
    have hu : u.value w.runtime Fin.elim0 = t.value w.runtime Fin.elim0 :=
      Inline.eval_rules w.runtime Fin.elim0 _ (saved_agrees w) t _
    return ⟨h, (heq_of_eq (v.property.trans hu).symm).trans eq⟩

end Silmaril.Logic.Lem.Recursion.Ranked
