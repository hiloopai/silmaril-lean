module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Thms

/-! # Dependencies of a linked Boolean predicate -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate
open Core Elaboration
open Library.Lists.Inline.Check (resolve)

abbrev andTy : Ty 0 := .arr .bool (.arr .bool .bool)

structure Symbols (v : Elaboration.Frame) where
  conj : v.frag.Const ⟨0, andTy⟩
  all : v.frag.Const ⟨1, Traversal.All.ty Traversal.All.elem⟩
  andFound : v.lookup ["Bool","&&"] = some ⟨_, conj⟩
  allFound : v.lookup Traversal.All.key = some ⟨_, all⟩

variable {v : Elaboration.Frame} {w z : World}

def Symbols.ops (s : Symbols v) : Operations :=
  ⟨v.runtime _ s.conj Fin.elim0, fun a => v.runtime _ s.all (fun _ => a)⟩

abbrev Checked (v : Elaboration.Frame) := {s : Symbols v // s.ops = standard}

def library? (w : World) (on : w.rules.isSome) : Option (Checked w.frame) := do
  let g ← Traversal.All.check? w on
  let c ← resolve w ["Bool","&&"] andTy
  let op : Bool → Bool → Bool := c.value Fin.elim0
  if h : ∀ x y, op x y = (x && y) then
    return ⟨⟨c.sym, g.val.sym, c.found, g.val.found⟩, congrArg₂ Operations.mk
      (funext fun x => funext (h x))
      (funext fun a => funext fun f => funext fun xs => g.property (fun _ => a) f xs)⟩
  else none

def Symbols.after (s : Symbols w.frame) (e : Extension w z) : Symbols z.frame :=
  ⟨e.hom _ s.conj, e.hom _ s.all, e.lookup s.andFound, e.lookup s.allFound⟩

/-- A prior call is bound by identity, not by an assumed truth table. -/
inductive Argument (v : Elaboration.Frame) : Option Prior → Type where
  | unused : Argument v none
  | supplied {p : Prior} (sym : v.frag.Const ⟨0, test p.arg⟩)
    (found : v.lookup p.key = some ⟨_, sym⟩) : Argument v (some p)

def argument? (w : World) : (p : Option Prior) → Option (Argument w.frame p)
  | none => some .unused
  | some p => (resolve w p.key (test p.arg)).map fun g => .supplied g.sym g.found

namespace Argument
def term : {p : Option Prior} → Argument v p → Term v.frag Fin.elim0 (test (domain p))
  | _, .unused => .lam (.bool false)
  | _, .supplied sym _ => Indreln.Binders.global sym

def value (δ : TyEnv 0) : {p : Option Prior} → Argument v p → @Val 0 v.types δ (test (domain p))
  | _, .unused => fun _ => false
  | _, .supplied sym _ => v.runtime _ sym δ

def after (e : Extension w z) : {p : Option Prior} → Argument w.frame p → Argument z.frame p
  | _, .unused => .unused
  | _, .supplied sym h => .supplied (e.hom _ sym) (e.lookup h)

theorem term_value {p} (g : Argument v p) (δ : TyEnv 0) :
    @Term.value _ v.types _ _ v.runtime g.term δ = g.value δ := by
  cases g with
  | unused => rfl
  | supplied sym _ => let _ := v.types; exact eq_of_heq ((Ref.mk _ sym Ty.param).eval_term (Ty.subst_id _) v.runtime δ _)
end Argument

def Subject.imported (a : Subject) (v : Elaboration.Frame) : Prop :=
  ∀ c : a.tag, ((a.key? c).bind v.lookup).map Sigma.fst = some ⟨0, a.group.ctorTy Fin.elim0 a.root c⟩

instance (a : Subject) (v : Elaboration.Frame) : Decidable (a.imported v) := by
  unfold Subject.imported
  infer_instance

structure Exports (v : Elaboration.Frame) (k : Elaboration.Key) (p : Program) where
  h : p.subject.group.Realizes v.types
  fn : v.frag.Const p.scheme
  found : v.lookup k = some ⟨_, fn⟩
  library : Checked v
  prior : Argument v p.prior
  equations : ∀ δ, letI := v.types
    p.Equations δ h library.val.ops (prior.value δ) (v.runtime _ fn δ)

variable {p : Program} {k : Elaboration.Key}

theorem Exports.unique (u : Exports v k p) (δ : TyEnv 0) :
    v.runtime _ u.fn δ = p.run (I := v.types) δ u.h (u.prior.value δ) :=
  letI := v.types
  p.unique δ u.h _ _ (u.library.property ▸ u.equations δ)

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate
