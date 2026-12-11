module

public import Silmaril.Logic.Lem.Pattern.Source.Rows
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Meaning
import Silmaril.Proofs.Logic.Lem.Pattern.Source.License

/-! # Ordered reductions, local licensing and direct interpretation -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Linker Reconstruction.Expression
open Pattern.Expression (Rows packed pack)

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps ls : List String} {Γ : Ctx ps.length ls.length} {l : Locals ps.length}
  {a r : Ty ps.length} {R : Resolver M ps.length} {rows : Rows}

/-- This equation uses open child meanings, even if they contain other source forms.
It holds also on a hit in a partial matrix and for *any* choice on misses. -/
theorem Arms.select_iff (A : Arms R l a rows) {δ : TyEnv ps.length} {ρ : Env δ l.ctx} {x : Val δ a}
    (full : A.Hits δ ρ x) (rhs : ∀ i, (A.sites r i).Value δ) (miss y : Val δ r) :
    A.select δ rhs ρ x miss = y ↔
      ∃ i σ, A.Priority δ ρ x i σ ∧ rhs i (toScope (scope _).property δ σ) = y :=
  ⟨fun e => let ⟨i,σ,h⟩ := A.hit_iff.mp full; ⟨i,σ,h,(A.select_eq h rhs miss).symm.trans e⟩,
   fun ⟨_,_,h,e⟩ => (A.select_eq h rhs miss).trans e⟩

variable {δ : TyEnv ps.length} (s : SameScope l ls Γ) {e : Surface.ExprNode}

/-- The scrutinee is interpreted in the outer scope. Only the winning
RHS receives the additional bindings. -/
theorem input_hit {src : Surface.Expr} (h : Input R e src rows) (A : Arms R l a rows)
    (children : ∀ i, Site.Value δ (Fin.cons (α := fun _ => Site ps) (atScope l src a) (A.sites r) i))
    (ρ : Env δ Γ) {i σ}
    (hit : A.Priority δ (s.env δ ρ) (children 0 (toScope (scope _).property δ (s.env δ ρ))) i σ) :
    meaning δ (.input s h A) children ρ = children i.succ (toScope (scope _).property δ σ) :=
  A.select_eq hit (fun j => children j.succ) _

/-- Saturation packs arguments in source order, preserving nested products. -/
theorem function_hit {k} (ts : Ctx ps.length (k+1)) (h : Parameters e (k+1) rows)
    (A : Arms R l (packed ts) rows) (rhs : ∀ i, (A.sites r i).Value δ)
    (ρ : Env δ Γ) (xs : Env δ ts) {i σ} (hit : A.Priority δ (s.env δ ρ) (pack δ ts xs) i σ) :
    Curried.uncurry δ ts r (meaning δ (.function s ts h A) rhs ρ) xs =
      rhs i (toScope (scope _).property δ σ) :=
  by erw [meaning, Curried.uncurry_curry]; exact A.select_eq hit rhs _

/-- At the resolver's model, even the off-domain branches agree with
the designated point. Permission for such a miss is a separate question. -/
theorem evaluation (L : Includes M Lists.model) (δ : TyEnv ps.length) {q : Site ps} {n} {qs : Fin n → Site ps}
    (tag : Form R q qs) (bs : ∀ i, (qs i).Code F) :
    (code L tag bs).eval M δ = meaning δ tag (fun i => (bs i).eval M δ) :=
  Proofs.evaluation L δ tag bs

theorem realizes (L : Includes M Lists.model) (δ : TyEnv ps.length) :
    Realizes M δ (code (R := R) L) strict (meaning δ) :=
  fun tag bs _ => evaluation L δ tag bs

open Elaboration in
/-- The containing policy need only include the strict pattern rules.
Children can use the entire policy, each under its own lexical scope. -/
theorem licensed {P : Profile} {t : Surface.Target} {q : Rules} {w : World} {ns : Namespace}
    (inc : (rulesWith P t D).Included q) (hr : w.rules = some q)
    (lib : Imports w.frame) (v : P.Evidence w.frame)
    (lists : @Includes w.types _ _ w.runtime (@Lists.model w.types)) :
    Licensed w ns (code (R := P.resolver v lib ns ps) lists) strict :=
  Proofs.licensed inc hr lib v lists

end Silmaril.Logic.Lem.Pattern.Source
