module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Use

/-! # A marked imported identifier in the open body of a callback -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Expanded
open Core Elaboration Reconstruction.Expression Directives.Linker
variable {w : World} {ns : Namespace} {ps : List String} {t : Surface.Target}

/-- The ordinary reference and its entire instance survive in the tree.
A marked spelling changes only the Core code used for the reference. -/
inductive Form (w : World) (ns : Namespace) (ps : List String) (t : Surface.Target) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | ref {ls Γ p key} (b : SavedBody w.runtime w.lookup key) (σ : Fin b.scheme.arity → Ty ps.length) :
      ls.finIdxOf? p.root.val = none → ns.Resolves (components p) key → marked t ns p key →
      Form w ns ps t ⟨ls, Γ, .ident p, b.scheme.body.subst σ⟩ Fin.elim0

def code : Handler (Form w ns ps t) (Site.Code w.frag)
  | _, _, _, .ref b σ .., _ => insertBody ⟨b.scheme, b.sym, σ⟩ b.term

def ready : Condition (Form w ns ps t) w.frag
  | _, _, _, .ref (key := k) b .., _ => w.inlineAt k = some b

def meaning (δ : TyEnv ps.length) : Handler (Form w ns ps t) (@Site.Value ps w.types δ)
  | _, _, _, .ref b σ .., _ => letI := w.types; fun _ => Ref.eval w.runtime δ ⟨b.scheme, b.sym, σ⟩

theorem ordinary {q : Site ps} {n} {qs : Fin n → Site ps} (tag : Form w ns ps t q qs) :
    Typed (registered w.lookup) ns ps (Reconstruction.Expression.ordinary ps) q.locals q.ctx q.node q.type := by
  cases tag with | ref b σ free hit _ =>
    exact .global σ free hit (congrArg (Option.map Sigma.fst) b.found)

theorem licensed {r} (inc : (Directives.Linker.rules t).Included r) (hr : w.rules = some r) :
    Licensed w ns (X := Form w ns ps t) code ready := by
  rintro _ _ _ ⟨b, σ, free, hit, mark⟩ _ _ _
  refine (congrArg (Site.Lowered w ns _) (Term.map_id _)).mp ?_
  exact (unfoldRef inc hr free hit mark ⟨_,b.sym,σ⟩ b.found b.term (funext b.agrees).symm).lowers

theorem realizes (δ : TyEnv ps.length) :
    @Realizes ps (Form w ns ps t) w.types w.frag w.runtime δ code ready (meaning δ) := by
  rintro _ _ _ ⟨b, σ, _, _, _⟩ _ _
  exact funext (eval_insertBody w.runtime ⟨_,b.sym,σ⟩ b.term (funext b.agrees).symm δ)

def propose (t : Surface.Target) (w : World) (ns : Namespace) (ps : List String) :
    Read.Proposer w (X := Form w ns ps t) code ready
  | ⟨ls,Γ,.ident p,a⟩, u => do
    if free : ls.finIdxOf? p.root.val = none then
      let .ok ⟨k,hk⟩ := ns.resolve p.root.span (components p) | none
      if mark : marked t ns p k then
        let some ⟨b,hb⟩ := (w.inlineAt k).attach | none
        let .ok ⟨σ,eq⟩ := Elaboration.arguments b.scheme a p.root.span | none
        let tag : Form w ns ps t ⟨ls,Γ,.ident p,a⟩ Fin.elim0 := eq ▸ .ref b σ free hk mark
        let cs : (i : Fin 0) → Site.Code (ps := ps) w.frag i.elim0 := fun i => i.elim0
        let some ⟨e⟩ := Read.same? w (code tag cs) u | none
        return ⟨0, _, tag, cs, e, by subst a; exact hb⟩
      else none
    else none
  | _, _ => none

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Expanded
