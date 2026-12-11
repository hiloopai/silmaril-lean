module

public import Silmaril.Logic.Lem.Scheduling.Isolation.Thms
import Silmaril.Proofs.Logic.Lem.Scheduling.Isolation.Chains

/-! # Model and runtime agreement on a common chain of ordinary definitions -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation
open Core

variable {w u v : World} {k : Key} {ns : Namespace} {e : Surface.Expr} {s : Scheme}
    {z : Inference.Expr w.frag 0} {a : Body w.frag s}

variable {S : Lem.Development.Signature} {spec : Option Signature}

/-- An explicit source signature fixes the scheme. In a stock world no further evidence is needed. -/
theorem recorded_of_signed {sig : Signature} (job : Lem.Development.Presents S k ns (some sig) e)
    (ordinary : OrdinaryBody S.world k ns e) : Recorded S.world k ns e sig.scheme :=
  Proofs.recorded_of_signed job ordinary

/-- Evaluate a resolved definition in any admitted model, at every type assignment. -/
theorem definition_at (i : ScopeMap w S.world) (job : Lem.Development.Presents S k ns spec e)
    {sym : S.frag.Const s} (found : S.world.lookup k = some ⟨s, sym⟩)
    (h : Resolved w ns [] e.val z) (ok : Inference.check Fin.elim0 z s.body = some a)
    (ordinary : OrdinaryBody S.world k ns e) (N : S.Model) :
    letI := N.val.types
    ∀ δ, N.val.terms s sym δ = a.value (N.val.terms.reduct i.hom) δ :=
  Proofs.definition_at i job found h ok ordinary N

variable {T : Lem.Development.Signature} {jobs : List Job}

/-- Both presentations contain the definition jobs. The maps from the common
chain commute with the original inclusions. Two admitted models agree on the
chain exactly when they agree on the imports. -/
theorem shared_models (i : Extension w S.world) (j : Extension w T.world)
    (l : ∀ k ns spec e, Job.definition k ns spec e ∈ jobs → Lem.Development.Presents S k ns spec e)
    (r : ∀ k ns spec e, Job.definition k ns spec e ∈ jobs → Lem.Development.Presents T k ns spec e)
    (chain : Shared w jobs S.world T.world u) :
    ∃ (inc : Extension w u) (f : ScopeMap u S.world) (g : ScopeMap u T.world),
      inc.hom.comp f.hom = i.hom ∧ inc.hom.comp g.hom = j.hom ∧ ∀ (M : S.Model) (N : T.Model),
        M.val.reduct f.hom = N.val.reduct g.hom ↔ M.val.reduct i.hom = N.val.reduct j.hom :=
  Proofs.shared_models i j l r chain

/-- Use equal reducts to compare concrete claims in arbitrary interpretations. -/
theorem compare_claims (f : ScopeMap u w) (g : ScopeMap u v) (x : Claim w) (y : Claim v)
    (jobs : x.job = y.job) (det : Determined u x.job) (p : Ordinary x) (q : Ordinary y)
    (M : Interpretation w.frag) (N : Interpretation v.frag) (eq : M.reduct f.hom = N.reduct g.hom) :
    @Term.value _ M.types _ _ M.terms x.term Fin.elim0 =
      @Term.value _ N.types _ _ N.terms y.term Fin.elim0 :=
  Proofs.compare_claims f g x y jobs det p q M N eq

variable {t : Surface.Target} {reg : Registry} {b₀ : World} {fs gs : List Surface.File}
    {b : Build t reg b₀ fs} {c : Build t reg b₀ gs}

open Lem.Development (runtime)

/-- The linked files supply the definition equations. The runtimes agree on their common imports. -/
theorem shared_runtime (i : Extension w b.world) (j : Extension w c.world)
    (perm : b.files.jobs.Perm c.files.jobs) (chain : Shared w b.files.jobs b.world c.world u) :
    ∃ (f : ScopeMap u b.world) (g : ScopeMap u c.world),
      (runtime b.world).reduct f.hom = (runtime c.world).reduct g.hom :=
  Proofs.shared_runtime i j perm chain

/-- Equal runtime reducts give the same polymorphic value at every shared identity. -/
theorem compare_values (f : ScopeMap u b.world) (g : ScopeMap u c.world)
    (eq : (runtime b.world).reduct f.hom = (runtime c.world).reduct g.hom)
    {px py} (x : Shallow.Value b px s) (y : Shallow.Value c py s) (key : x.key = y.key)
    {sym : u.frag.Const s} (found : u.lookup x.key = some ⟨s, sym⟩) :
    x.apply = y.apply :=
  Proofs.compare_values f g eq x y key found

variable {r : Rules} {D : Core.TypeModel} {hooks : Hooks (some r) D} {prev xs ys : List Surface.File}
    {a : DevelopmentWith r D prev} {l : DevelopmentWith r D (prev ++ xs)}
    {q : DevelopmentWith r D (prev ++ ys)} {px py : Key}

/-- The same observation maps work for all claims and values over the chain. -/
theorem after_shared_runtime (ind : Independent xs) (perm : xs.Perm ys)
    (left : linkAfter hooks a xs = .ok l) (right : linkAfter hooks a ys = .ok q)
    (chain : Shared a.world l.files.jobs l.world q.world u) :
    ∃ (f : ScopeMap u l.world) (g : ScopeMap u q.world),
      (runtime l.world).reduct f.hom = (runtime q.world).reduct g.hom :=
  Proofs.after_shared_runtime ind perm left right chain

/-- Compare public names for a symbol in the chain, including at function types. -/
theorem after_value_eq (ind : Independent xs) (perm : xs.Perm ys)
    (left : linkAfter hooks a xs = .ok l) (right : linkAfter hooks a ys = .ok q)
    (chain : Shared a.world l.files.jobs l.world q.world u)
    (x : Shallow.Value l px s) (y : Shallow.Value q py s) (key : x.key = y.key)
    {sym : u.frag.Const s} (found : u.lookup x.key = some ⟨s, sym⟩) :
    x.apply = y.apply :=
  Proofs.after_value_eq ind perm left right chain x y key found

/-- The claim may call definitions introduced by the new files. -/
theorem after_shared_run (ind : Independent xs) (perm : xs.Perm ys)
    (left : linkAfter hooks a xs = .ok l) (right : linkAfter hooks a ys = .ok q)
    (chain : Shared a.world l.files.jobs l.world q.world u)
    (un : UniqueJob l.files.jobs k) (x : Shallow.NamedClaim l k) (y : Shallow.NamedClaim q k)
    (det : Determined u x.claim.job) (p₁ : Ordinary x.claim) (p₂ : Ordinary y.claim) :
    x.claim.run = y.claim.run :=
  Proofs.after_shared_run ind perm left right chain un x y det p₁ p₂

end Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation
