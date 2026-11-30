module

public import Silmaril.Logic.Smt.NelsonOppen.Purification.Interface

@[expose] public section

/-! A scope-indexed sequence of definitions and assertions used to construct the purified lists. -/

namespace Silmaril.Logic.Smt.NelsonOppen.Purification

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k m n : Nat}
variable {Γ : Fin k → S} {Δ : Fin m → S} {Ξ : Fin n → S}

namespace ScopeExtension

def trans (e : NelsonOppen.ScopeExtension Γ Δ) :
    {n : Nat} → {Ξ : Fin n → S} →
    NelsonOppen.ScopeExtension Δ Ξ → NelsonOppen.ScopeExtension Γ Ξ
  | _, _, .refl => e
  | _, _, .push d s => .push (trans e d) s

theorem sort_old (e : NelsonOppen.ScopeExtension Γ Δ) (i : Fin k) :
    Δ (e.old i) = Γ i := by
  induction e with
  | refl => rfl
  | push e s ih => simpa only [NelsonOppen.ScopeExtension.old, Fin.cons_succ] using ih

end ScopeExtension

/-- A variable reference of a specified sort in the current scope. -/
abbrev Var (Γ : Fin k → S) (s : S) := {i : Fin k // Γ i = s}

def Var.rename {s : S} (v : Var Γ s) (e : ScopeExtension Γ Δ) : Var Δ s :=
  ⟨e.old v.val, (ScopeExtension.sort_old e v.val).trans v.property⟩

def Var.term {s : S} (v : Var Γ s) : EQ.Term L.toFOL.toSignature Γ s :=
  v.property ▸ EQ.Term.var v.val

/-- A final assertion mentions variables only. -/
inductive Assertion (L : Language S) (Γ : Fin k → S) where
  | eq (positive : Bool) {s : S} (lhs rhs : Var Γ s)
  | rel (positive : Bool) {n : Nat} {w : Fin n → S} (r : L.Rel n w)
      (args : ∀ j, Var Γ (w j))

def signed (positive : Bool) (φ : FOL.Formula L.toFOL Γ) : FOL.Formula L.toFOL Γ :=
  if positive then φ else .not φ

def Assertion.toFormula (a : Assertion L Γ) (e : ScopeExtension Γ Δ) :
    FOL.Formula L.toFOL Δ :=
  match a with
  | .eq pos lhs rhs => signed pos (.eq ((lhs.rename e).term) ((rhs.rename e).term))
  | .rel pos r args => signed pos (.rel r fun j => ((args j).rename e).term)

/-- A value whose type depends on the current finite sorted scope. -/
abbrev Family (S : Type) := (m : Nat) → (Fin m → S) → Type

/-- A definition inserts a fresh variable, then runs its continuation in the larger scope. -/
inductive Program (L R : Language S) (α : Family S) :
    {k : Nat} → (Fin k → S) → Type where
  | done {k : Nat} {Γ : Fin k → S} (value : α k Γ) : Program L R α Γ
  | define {k : Nat} {Γ : Fin k → S} {n : Nat} {w : Fin n → S} {s : S}
      (op : (L.sum R).Op n w s) (args : ∀ j, Var Γ (w j))
      (next : Program L R α (Fin.cons s Γ)) : Program L R α Γ
  | assertLeft {k : Nat} {Γ : Fin k → S} (a : Assertion L Γ)
      (next : Program L R α Γ) : Program L R α Γ
  | assertRight {k : Nat} {Γ : Fin k → S} (a : Assertion R Γ)
      (next : Program L R α Γ) : Program L R α Γ

namespace Program

variable {α β : Family S}

def bind : {k : Nat} → {Γ : Fin k → S} → Program L R α Γ →
    (∀ {m} {Δ : Fin m → S}, ScopeExtension Γ Δ → α m Δ → Program L R β Δ) →
    Program L R β Γ
  | _, _, .done a, f => f .refl a
  | _, _, .define (s := s) op args next, f =>
    .define op args (next.bind fun e a => f (ScopeExtension.trans (.push .refl s) e) a)
  | _, _, .assertLeft a next, f => .assertLeft a (next.bind f)
  | _, _, .assertRight a next, f => .assertRight a (next.bind f)

structure Result (L R : Language S) (α : Family S) (Γ : Fin k → S) where
  output : Purification L R Γ
  value : α output.size output.scope

def definition {w : Fin n → S} {s : S} (op : L.Op n w s)
    (args : ∀ j, Var Γ (w j)) (e : ScopeExtension (Fin.cons s Γ) Δ) :
    FOL.Formula L.toFOL Δ :=
  let target : Var (Fin.cons s Γ) s := ⟨0, rfl⟩
  let arg (j : Fin n) : Var (Fin.cons s Γ) (w j) :=
    (args j).rename (.push .refl s)
  .eq (target.rename e).term (.app op fun j => ((arg j).rename e).term)

/-- Read the two formula lists against the final common scope. -/
def finish : {k : Nat} → {Γ : Fin k → S} → Program L R α Γ → Result L R α Γ
  | _, _, .done a => ⟨⟨_, _, .refl, [], []⟩, a⟩
  | _, _, .define (s := s) op args next =>
    let r := next.finish
    let out := r.output
    let ext := ScopeExtension.trans (.push .refl s) out.extension
    match op with
    | .inl op => ⟨⟨_, out.scope, ext, definition op args out.extension :: out.left, out.right⟩, r.value⟩
    | .inr op => ⟨⟨_, out.scope, ext, out.left, definition op args out.extension :: out.right⟩, r.value⟩
  | _, _, .assertLeft a next =>
    let r := next.finish
    let out := r.output
    ⟨{ out with left := a.toFormula out.extension :: out.left }, r.value⟩
  | _, _, .assertRight a next =>
    let r := next.finish
    let out := r.output
    ⟨{ out with right := a.toFormula out.extension :: out.right }, r.value⟩

end Program

/-- Traverse an argument tuple in index order, keeping every reference in the final scope. -/
def flattenArgs : {n k : Nat} → {Γ : Fin k → S} → {w : Fin n → S} →
    (∀ (j : Fin n) {m} {Δ : Fin m → S},
      ScopeExtension Γ Δ → Program L R (fun _ Ξ => Var Ξ (w j)) Δ) →
    Program L R (fun _ Δ => ∀ j : Fin n, Var Δ (w j)) Γ
  | 0, _, _, _, _ => .done (fun j => j.elim0)
  | n + 1, _, _, _, work =>
    (work 0 .refl).bind fun e head =>
      (flattenArgs (fun j : Fin n => fun d => work j.succ (ScopeExtension.trans e d))).bind
        fun d tail => .done (Fin.cons (head.rename d) tail)

/-- Flatten an application after its arguments and return its new variable. -/
def flattenTerm : {s : S} → EQ.Term (L.sum R).toFOL.toSignature Γ s →
    {m : Nat} → {Δ : Fin m → S} → ScopeExtension Γ Δ → Program L R (fun _ Ξ => Var Ξ s) Δ
  | _, .var i, _, _, e => .done (Var.rename ⟨i, rfl⟩ e)
  | _, .app op args, _, _, e =>
    (flattenArgs fun j => fun d => flattenTerm (args j) (ScopeExtension.trans e d)).bind
      fun _ vs => .define op vs (.done ⟨0, rfl⟩)

abbrev UnitFamily : Family S := fun _ _ => Unit

def flattenLiteral (lit : Literal (L.sum R) Γ) (e : ScopeExtension Γ Δ) :
    Program L R UnitFamily Δ :=
  match lit.atom with
  | .eq lhs rhs =>
    (flattenTerm lhs e).bind fun d vl =>
      (flattenTerm rhs (ScopeExtension.trans e d)).bind fun f vr =>
        .assertLeft (.eq lit.positive (vl.rename f) vr) (.done ())
  | .rel r args =>
    (flattenArgs fun j => fun d => flattenTerm (args j) (ScopeExtension.trans e d)).bind
      fun _ vs => match r with
        | .inl r => .assertLeft (.rel lit.positive r vs) (.done ())
        | .inr r => .assertRight (.rel lit.positive r vs) (.done ())

def flatten : List (Literal (L.sum R) Γ) →
    {m : Nat} → {Δ : Fin m → S} → ScopeExtension Γ Δ → Program L R UnitFamily Δ
  | [], _, _, _ => .done ()
  | lit :: rest, _, _, e => (flattenLiteral lit e).bind fun d _ =>
    flatten rest (ScopeExtension.trans e d)

end Silmaril.Logic.Smt.NelsonOppen.Purification
