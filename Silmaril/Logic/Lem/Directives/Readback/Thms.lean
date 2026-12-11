module

public import Silmaril.Logic.Lem.Directives.Readback.Check
public import Silmaril.Logic.Lem.Datatype.Operators.Transport
import Silmaril.Proofs.Logic.Lem.Directives.Readback.Sites

/-! # Agreement at a native replacement and its uses

Native operations are interpreted in source coordinates, as in
`Emitted.Expanded`. The operation law is separate from syntax and
carrier checks. Agreement at one call does not license an eta expansion.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback
open Core Elaboration Standard.VerifiedTargets Indreln.Binders
variable {t : Surface.Target} {reg w fs} {b : Build t reg w fs} {q : Names}

theorem Site.mem (s : Site b) : s ∈ Readback.selected b := Proofs.mem s

theorem selected_iff (b : Build t reg w fs) {path node} :
    (∃ s ∈ Readback.selected b, s.scope.path = path ∧ s.decl.val = node) ↔
      InSources fs path node ∧ native? node = some t :=
  ⟨fun ⟨s, _, hp, hd⟩ => ⟨hp ▸ hd ▸ (b.install_origin s.job).1, hd ▸ s.selected⟩,
   fun h => Proofs.source b h.1 h.2⟩

variable {F G : Fragment} {I : Emitted.ImportsTable F} {A B : Ty 0} {D : TypeModel}
  {out : Term F Fin.elim0 A} (u : TermUse q I b A out)

def TermUse.source {z : Term F Fin.elim0 B} (u : TermUse q I b A z) : Term b.world.frag Fin.elim0 A := u.ref.term u.type

theorem TermUse.value {z : Term F Fin.elim0 B} (u : TermUse q I b A z)
    (M : Model b.world.frag) {x} (h : u.ref = x) :
    HEq (u.source.value M Fin.elim0) (M x.scheme x.sym (fun i => (x.args i).denote Fin.elim0)) := by
  subst x; exact u.ref.eval_term u.type M Fin.elim0 (fun i => i.elim0)

/-- The residual obligation at a first-class use. Both models matter. -/
def TermUse.Agrees (M : Model b.world.frag) (N : Model F) :=
  u.source.value M Fin.elim0 = out.value N Fin.elim0

theorem TermUse.agrees_iff (M : Model b.world.frag) (N : Model F) :
    u.Agrees M N ↔ HEq (M u.ref.scheme u.ref.sym (fun i => (u.ref.args i).denote Fin.elim0))
      (out.value N Fin.elim0) := by
  have h := u.ref.eval_term u.type M Fin.elim0 (Γ := Fin.elim0) (fun i => i.elim0)
  exact ⟨fun e => h.symm.trans (heq_of_eq e), fun e => eq_of_heq (h.trans e)⟩

variable {k d : Nat} {as : Fin k → Ty 0} {Γ : Ctx 0 d}
  {rhs : Term F Fin.elim0 (Ty.arrows as A)}

/-- Supply any prefix of the arguments under caller binders. -/
def applyUnder (z : Term F Fin.elim0 (Ty.arrows as A)) (ys : ∀ i, Term F Γ (as i)) :=
  Linker.beta (Term.apps (rename (fun i => i.elim0) z) ys)

theorem eval_applyUnder (N : Model F) (ρ : Env Fin.elim0 Γ)
    (z : Term F Fin.elim0 (Ty.arrows as A)) (ys : ∀ i, Term F Γ (as i)) :
    (applyUnder z ys).eval N Fin.elim0 ρ =
      Curried.uncurry Fin.elim0 as A (z.value N Fin.elim0) (fun i => (ys i).eval N Fin.elim0 ρ) := by
  erw [applyUnder, Linker.eval_beta, Term.eval_apps, eval_rename]
  rw [show (Ren.pull (fun i => i.elim0) ρ : Env Fin.elim0 Fin.elim0) = (fun i => i.elim0) from funext fun i => i.elim0]
  rfl

variable (v : TermUse q I b (Ty.arrows as A) rhs) (M : Model b.world.frag) (N : Model F)

def TermUse.AgreesAt (xs : Curried.Args Fin.elim0 as) :=
  Curried.uncurry Fin.elim0 as A (v.source.value M Fin.elim0) xs =
    Curried.uncurry Fin.elim0 as A (rhs.value N Fin.elim0) xs

theorem TermUse.all_iff : (∀ xs, v.AgreesAt M N xs) ↔ v.Agrees M N :=
  ⟨fun h => (Datatype.uncurried Fin.elim0 as A).injective (funext h),
   fun eq xs => congrArg (fun f => Curried.uncurry Fin.elim0 as A f xs) eq⟩

theorem TermUse.call_iff (xs : ∀ i, Term b.world.frag Γ (as i)) (ys : ∀ i, Term F Γ (as i))
    (ρ : Env Fin.elim0 Γ) (same : ∀ i, (xs i).eval M Fin.elim0 ρ = (ys i).eval N Fin.elim0 ρ) :
    (applyUnder v.source xs).eval M Fin.elim0 ρ = (applyUnder rhs ys).eval N Fin.elim0 ρ ↔
      v.AgreesAt M N (fun i => (xs i).eval M Fin.elim0 ρ) := by
  rw [eval_applyUnder, eval_applyUnder, ← funext same]; rfl

variable {l : Inline.Templates G b.world.frag 0} {r : Inline.Templates G F 0}

/-- Feed the existing ordered checker. This is an import row. Its law
remains open until proved against the linked source instance. -/
def TermUse.row (x : Ref G 0) (a : TermUse q I b x.type (r x))
    (source : (l x).value M Fin.elim0 = a.source.value M Fin.elim0) :
    Emitted.Equation (Emitted.realizes l M r N) where
  lhs := x
  uses := []
  holds := a.Agrees M N
  local_iff _ := ⟨source.trans, source.symm.trans⟩

end Silmaril.Logic.Lem.Directives.Readback
