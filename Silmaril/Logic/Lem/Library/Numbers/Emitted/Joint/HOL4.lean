module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Types
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Types

/-! # Lower qualified ground expressions with binders and Cartesian words -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol
open Core Standard.VerifiedTargets.Emitted
variable {a b : Ty 0} {d : Nat} {Γ : Ctx 0 d}

instance : Subsingleton (Shape a) := ⟨Proofs.same⟩

theorem Shape.injective (s : Shape a) (t : Shape b) (h : s.ty = t.ty) :
    (⟨a,s⟩ : Σ c, Shape c) = ⟨b,t⟩ := Proofs.types s t h

structure Declaration (r : Ref F 0) (s : Shape r.type) where
  const : HOL4.Instance O 0
  visible : const.visible signature
  name : Joint.name r = [const.key.thy,const.key.name]
  type : const.type = s.ty

def declaration? (r : Ref F 0) (s : Shape r.type) : Option (Declaration r s) :=
  match h : name r with
  | [thy,id] =>
    let k := HOL4.QName.mk thy id
    match e : signature.lookup k with
    | none => none
    | some p =>
      let ts := s.arguments k
      if enough : p.params ≤ ts.length then
        let args := fun i : Fin p.params => ts[i.val]'(Nat.lt_of_lt_of_le i.isLt enough)
        let c := HOL4.Instance.mk k p args
        if eq : c.type = s.ty then some ⟨c,e,h,eq⟩ else none
      else none
  | _ => none

def Declaration.term {r s} (x : Declaration r s) (Δ) : HOL4.Term signature Δ s.ty :=
  x.type ▸ .const x.const x.visible

/-- The seven observed instances of intrinsic HOL4 equality. -/
abbrev operand (k : Option Arithmetic.Kind) := k.elim Reals.R Arithmetic.Kind.ty

def equal (k : Option Arithmetic.Kind) : Term F Γ (comparison (operand k)) :=
  (Ground.ref Prod.snd (["min","="],comparison (operand k))).term (Reals.closed_type _ _)

abbrev Context (Γ : Ctx 0 d) := (i : Fin d) → Shape (Γ i)

def Context.push (w : Context Γ) (s : Shape a) : Context (Γ.push a) := Fin.cases s w

inductive Code : {d : Nat} → {Γ : Ctx 0 d} → Context Γ → {a : Ty 0} → Term F Γ a → Shape a → Type
  | bool {w} (b : Bool) : Code w (.bool b) .bool
  | var {d : Nat} {Γ : Ctx 0 d} {w} (i : Fin d) : Code (Γ := Γ) w (.var i) (w i)
  | eq {w} (k : Option Arithmetic.Kind) (s : Shape (operand k)) : Code w (equal k) (.arr s (.arr s .bool))
  | input {w r s} (x : Declaration r s) : Code w (.global r) s
  | app {w f x s t} : Code w f (.arr s t) → Code w x s → Code w (.app f x) t
  | lam {d : Nat} {Γ : Ctx 0 d} {w : Context Γ} {u s t} : Code (w.push s) u t → Code w (.lam u) (.arr s t)

def eqAt? (w : Context Γ) (k : Option Arithmetic.Kind) (s : Shape (operand k))
    (u : Term F Γ (comparison (operand k))) : Option (Code w u (.arr s (.arr s .bool))) := do
  let ⟨e⟩ ← Directives.Linker.sameSyntaxWith Ground.symbolEq u.erase (equal (Γ := Γ) k).erase
  return (Term.erase_injective e).symm ▸ Code.eq k s

def equality? (w : Context Γ) : {a : Ty 0} → (s : Shape a) → (u : Term F Γ a) → Option (Code w u s)
  | _, .arr .nat (.arr .nat .bool), u => eqAt? w (some (.num .naturals)) .nat u
  | _, .arr .int (.arr .int .bool), u => eqAt? w (some (.num .integers)) .int u
  | _, .arr .rat (.arr .rat .bool), u => eqAt? w (some (.num .rationals)) .rat u
  | _, .arr .real (.arr .real .bool), u => eqAt? w none .real u
  | _, .arr .bytes (.arr .bytes .bool), u => eqAt? w (some .strings) .bytes u
  | _, .arr .w32 (.arr .w32 .bool), u => eqAt? w (some (.num .int32)) .w32 u
  | _, .arr .w64 (.arr .w64 .bool), u => eqAt? w (some (.num .int64)) .w64 u
  | _, _, _ => none

def inspect : Nat → {d : Nat} → {Γ : Ctx 0 d} → (w : Context Γ) → {a : Ty 0} →
    (u : Term F Γ a) → (s : Shape a) → Option (Code w u s)
  | _ + 1, _, _, _, _, .bool b, .bool => some (.bool b)
  | _ + 1, _, g, w, .(g i), .var i, s => some ((Subsingleton.elim (w i) s) ▸ Code.var i)
  | _ + 1, _, _, w, _, .global r, s =>
    if name r == ["min","="] then equality? w s (.global r) else (declaration? r s).map Code.input
  | n + 1, _, _, w, _, .lam u, .arr s t => (inspect n (w.push s) u t).map Code.lam
  | n + 1, _, _, w, _, .app (a := b) f x, s => do
    let t ← shape? b
    return .app (← inspect n w f (.arr t s)) (← inspect n w x t)
  | _, _, _, _, _, _, _ => none

abbrev Bindings (w : Context Γ) (Δ : List (HOL4.Ty O 0)) := ∀ i, HOL4.Var Δ (w i).ty

def Bindings.push {w : Context Γ} {Δ} (j : Bindings w Δ) (s : Shape a) : Bindings (w.push s) (s.ty :: Δ) :=
  Fin.cases .here fun i => .there (j i)

def Code.lower {d : Nat} {Γ : Ctx 0 d} {a : Ty 0} {w : Context Γ} {u : Term F Γ a} {s : Shape a} {Δ}
    (c : Code w u s) (v : Bindings w Δ) : HOL4.Term signature Δ s.ty :=
  match c with
  | .bool b => .bool b
  | .var i => .var (v i)
  | .eq _ k => HOL4.FromLem.Basic.eqT k.ty
  | .input x => x.term Δ
  | .app f x => .app (f.lower v) (x.lower v)
  | .lam (s := t) body => .lam t.ty (body.lower (v.push t))

structure Resolved (p : Row) (s : Shape a) where
  term : Closed F a
  decoded : p.term? false a = some term
  code : Code (fun i => i.elim0) term s

def resolve? (p : Row) (s : Shape a) : Option (Resolved p s) := do
  let ⟨v,h⟩ ← (p.term? false a).attach
  return ⟨v,h,← inspect p.fields.length (fun i => i.elim0) v s⟩

def Resolved.lower {p} {s : Shape a} (x : Resolved p s) : HOL4.Term signature [] s.ty :=
  x.code.lower (fun i => i.elim0)

abbrev parameters : Shape openTy := .arr (.arr .rat .int) (.arr (.arr .rat .int) .bool)

abbrev kernel (m : Meaning) := Cartesian.kernel m

/-- A constant equation on the entire substituted carrier. -/
def Declaration.Law {r s} (x : Declaration r s) (m : Meaning) : Prop :=
  letI := Native.D
  (x.term []).closed ((kernel m).restrict signature) = s.encode (r.eval (model false) Fin.elim0)

def Aligned (m : Meaning) (rs : List (Ref F 0)) : Prop :=
  ∀ r ∈ rs, ∀ s (x : Declaration r s), x.Law m

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol
