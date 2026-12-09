module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ Δ : List VarSort}
set_option backward.isDefEq.respectTransparency false

def Var.weakenVals {s : VarSort} (i : Var Γ s) : (n : Nat) → Var (vals Γ n) s
  | 0 => i
  | n + 1 => .there (i.weakenVals n)

/-- Ignore an entire vector of newly bound values. -/
def Substitution.weakenVals (Γ : List VarSort) (n : Nat) : Substitution Γ (vals Γ n) :=
  fun {s} (i : Var Γ s) => Term.var s (i.weakenVals n)

def boundCaptures (Γ : List VarSort) :
    (bs : List Binder) → List (String × Val (vals Γ bs.length))
  | [] => []
  | b :: bs =>
    let rest := reindexCaptures Substitution.weakenVal (boundCaptures Γ bs)
    match b with
    | .anon => rest
    | .named x => (x, .var .here) :: rest

private theorem boundCaptures_names (bs : List Binder) :
    (boundCaptures Γ bs).map Prod.fst = Binder.names bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [boundCaptures, reindexCaptures, List.map_cons, List.map_map,
      Function.comp_def] <;> rw [ih] <;> rfl

/-- A named CPS binding with a common lexical capture table. The fresh-name
condition concerns the capture table only. The right fold retains the frozen
semantics of repeated and anonymous runtime binders. -/
structure LetCont (Γ : List VarSort) where
  name : Binder
  params : List Binder
  captures : List (String × Val Γ)
  recursiveBody : Expr
  enclosingBody : Expr
  fresh : ∀ x ∈ captures.map Prod.fst, x ∉ Binder.names (name :: params)
  recursiveClosed : recursiveBody.Closed (Binder.names (name :: params) ++ captures.map Prod.fst)
  enclosingClosed : enclosingBody.Closed (Binder.names [name] ++ captures.map Prod.fst)

/-- The only contract introduced by F-letcont. Its input list may refer to
the continuation arguments and ambient slots. The self value is outside
the scope of the entry lifetime context and resource demand. -/
structure LetCont.Contract (Γ : List VarSort) (n : Nat) where
  entry : LocalLifetimes Γ
  demand : Resources (vals Γ n)

def LetCont.Contract.bind {n : Nat} (contract : LetCont.Contract Γ n) (σ : Substitution Γ Δ)
    (target : Val Δ) : Continuation Δ :=
  ⟨target, contract.entry.replace σ, n, contract.demand.subst (σ.liftVals n)⟩

/-- The nearest slot is self, followed by the ordered parameters. -/
abbrev LetCont.RecScope (b : LetCont Γ) := .val :: vals Γ b.params.length

def LetCont.recAmbient (b : LetCont Γ) : Substitution Γ b.RecScope :=
  Substitution.weakenVals Γ (b.params.length + 1)

def LetCont.recCaptures (b : LetCont Γ) : List (String × Val b.RecScope) :=
  let bound : List (String × Val b.RecScope) := boundCaptures Γ (b.name :: b.params)
  bound ++ reindexCaptures b.recAmbient b.captures

def LetCont.enclosingCaptures (b : LetCont Γ) : List (String × Val (.val :: Γ)) :=
  let bound : List (String × Val (.val :: Γ)) := boundCaptures Γ [b.name]
  bound ++ reindexCaptures Substitution.weakenVal b.captures

def LetCont.recursiveJudgment (b : LetCont Γ) (contract : LetCont.Contract Γ b.params.length)
    (E : Edges Γ) (C : Continuations Γ) :
    BodyJudgment b.RecScope :=
  ⟨E.replace b.recAmbient, contract.entry.replace b.recAmbient,
    contract.bind b.recAmbient (.var .here) :: C.subst b.recAmbient,
    contract.demand.subst Substitution.weakenVal,
    .template b.recursiveBody b.recCaptures (by
      have h : b.recCaptures.map Prod.fst = Binder.names (b.name :: b.params) ++
          b.captures.map Prod.fst := by
        unfold recCaptures
        rw [List.map_append]
        exact congr (congrArg List.append (boundCaptures_names (Γ := Γ) (b.name :: b.params))) (by
          simp only [reindexCaptures, List.map_map, Function.comp_def])
      exact h.symm ▸ b.recursiveClosed)⟩

def LetCont.enclosingJudgment (b : LetCont Γ) (contract : LetCont.Contract Γ b.params.length)
    (E : Edges Γ) (L : LocalLifetimes Γ) (C : Continuations Γ) (T : Resources Γ) :
    BodyJudgment (.val :: Γ) :=
  let σ : Substitution Γ (.val :: Γ) := Substitution.weakenVal
  ⟨E.replace σ, L.replace σ, contract.bind σ (.var .here) :: C.subst σ, T.subst σ,
    .template b.enclosingBody b.enclosingCaptures (by
      have h : b.enclosingCaptures.map Prod.fst = Binder.names [b.name] ++
          b.captures.map Prod.fst := by
        unfold enclosingCaptures
        rw [List.map_append]
        exact congr (congrArg List.append (boundCaptures_names (Γ := Γ) [b.name])) (by
          simp only [reindexCaptures, List.map_map, Function.comp_def])
      exact h.symm ▸ b.enclosingClosed)⟩

def LetCont.code (b : LetCont Γ) : Code Γ :=
  .template (.letCont b.name b.params b.recursiveBody b.enclosingBody) b.captures (by
    have hc := b.recursiveClosed
    have hb := b.enclosingClosed
    change (b.enclosingBody.isClosed _ &&
      (b.recursiveBody.isClosed _ && true)) = true
    rw [show Binder.names [.anon, b.name] = Binder.names [b.name] from rfl, hb, hc]
    rfl)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
