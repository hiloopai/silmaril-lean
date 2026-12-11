module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternEmit
public import Silmaril.Logic.Lem.Directives.Family.Indexed.Thms

/-! # Observing the winning named case on the original ordered rows -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns
open Core Elaboration
open Directives.Family (Layout Priority.Column Indexed.Winner)
variable {D : TypeModel} {O : @Pattern.Observations D} {z : World} {M : Model z.frag}
    {ps : List String} {ns : Namespace} {g : Store} {sizes : List (String × Nat)}
    {l : Pattern.Locals ps.length} {rows : Pattern.Expression.Rows}
    {R : Pattern.Resolver M ps.length} {δ : TyEnv ps.length} {ρ : Env δ l.ctx} {ops : @Ops D _ δ}
    {r : Ty ps.length}

private theorem apply_eq {α β γ : Type} {f : α → γ} {g : β → γ} {x : α} {y : β}
    (e : HEq f g) (i : HEq x y) : f x = g y := by cases i; cases e; rfl

theorem Arms.first {a : Ty ps.length} {A : Arms ns ps sizes l a rows g.values g.ordinary}
    {B : Pattern.Source.Arms R l a rows} (impl : A.Implements ops B)
    {rhs : ∀ j, (A.sites r j).Value δ} {ts : ∀ j, (B.sites r j).Code z.frag}
    (children : HEq rhs (fun j => (ts j).eval M δ)) {i x y}
    (hit : Pattern.First δ ρ x (B.clauses ts) i y) (miss : Val δ r) :
    A.Hits ops ρ x ∧ A.select ops rhs ρ x miss = y := by
  obtain ⟨j, σ, _, first, eq⟩ := B.first ts hit
  rw [apply_eq (Arms.selects impl r) children]
  exact ⟨(Arms.hits_iff impl ρ x).mpr ⟨j, σ, first.1⟩, (B.select_eq first _ miss).trans eq⟩

variable {ty t cut hist} {c : Priority.Column ns (l.map Prod.fst) ty (rows.map Prod.fst)}
    {w : Indexed.Winner (z := z) c t cut hist} {ν σ} {u : w.Use ν σ}

/-- The query comes from these rows in this scope. Open body agreement
and the case laws transfer the result back to the typed source matcher.
A successful split gives a hit independently of the value on misses. -/
theorem Arms.named (e : u.Named r)
    {A : Arms ns ps sizes l (w.layout ν σ).carrier rows g.values g.ordinary}
    {B : Pattern.Source.Arms R l (w.layout ν σ).carrier rows}
    (impl : A.Implements ops B) {rhs : ∀ j, (A.sites r j).Value δ}
    {ts : ∀ j, (B.sites r j).Code z.frag} (children : HEq rhs (fun j => (ts j).eval M δ))
    (x : Term z.frag l.ctx (w.layout ν σ).carrier)
    (bs : ∀ j, Term z.frag l.ctx ((w.layout ν σ).branch r j))
    (alt : Layout.Default w.registered.exhaustive (Term z.frag l.ctx r))
    (data : M.reduct z.data = Data.model) (law : e.Realizes M δ ρ)
    (order : (w.layout ν σ).RowsAt δ ρ (u.make M δ ρ)
      (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) (B.clauses ts)) (miss : Val δ r) :
    A.Hits ops ρ (x.eval M δ ρ) ∧ A.select ops rhs ρ (x.eval M δ ρ) miss = (e.call x bs alt).eval M δ ρ := by
  obtain ⟨_, first⟩ := (e.first_iff δ ρ x data law order _).mp rfl
  exact Arms.first impl children first miss

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns
