module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Source

/-! # Removing just the introduced abstractions of a split equation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration Reconstruction.Expression

variable {F : Fragment} {get : Lookup F} {ns : Namespace} {X : Forms []}

/-- Each trailing argument is an ordinary lambda on its original binder.
The index records the whole tree, so a bare body cannot be substituted
for another expression of the same type. -/
inductive Boundary (get : Lookup F) (ns : Namespace) (X : Forms []) (e : Surface.Expr) :
    (ps : List Surface.Pattern) → {ls : List String} → {Γ : Ctx 0 ls.length} → {a : Ty 0} →
      Tree get ns [] X ls Γ (curry ps e).val a → Type 1 where
  | done {ls Γ a} (t : Tree get ns [] X ls Γ e.val a) : Boundary get ns X e [] t
  | lam {ls Γ a b p ps x} (d : distinct (p :: ps)) (h : DomainIn ns [] p x a)
      {t : Tree get ns [] X (x :: ls) (Γ.push a) (curry ps e).val b} :
      Boundary get ns X e ps t → Boundary get ns X e (p :: ps) (Γ := Γ) (Tree.lam d h t)

def boundary? (e : Surface.Expr) : (ps : List Surface.Pattern) → {ls : List String} → {Γ : Ctx 0 ls.length} →
    {a : Ty 0} → (t : Tree get ns [] X ls Γ (curry ps e).val a) → Option (Boundary get ns X e ps t)
  | [], _, _, _, t => some (.done t)
  | _ :: ps, _, _, _, .lam d h t => (boundary? e ps t).map (.lam d h)
  | _ :: _, _, _, _, .form .. => none

variable {g : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}

/-- In a signed declaration the written RHS already is the branch.
In a split declaration each artificial parameter has an ordinary binder. -/
def Boundaries : (u : Rows g s bs) → Trees u get X → Prop
  | .matched .., _ => True
  | .split _ eqs .., trees => ∀ i c,
      Nonempty (Boundary get s.visible X (eqs i c).row.2 (eqs i c).after (trees i c))

def boundaries? : (u : Rows g s bs) → (ts : Trees u get X) → Option (PLift (Boundaries u ts))
  | .matched .., _ => some ⟨trivial⟩
  | .split _ eqs .., trees =>
    match Read.children? fun i : g.Id => Read.children? fun c : g.G.Tag i =>
        boundary? (eqs i c).row.2 (eqs i c).after (trees i c) with
    | none => none
    | some ok => some ⟨fun i c => ⟨ok i c⟩⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
