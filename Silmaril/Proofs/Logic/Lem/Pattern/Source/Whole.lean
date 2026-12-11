module

public import Silmaril.Logic.Lem.Pattern.Source.Whole.Defs
public import Silmaril.Logic.Lem.Pattern.Occurrence.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Whole.Proofs
open Core Elaboration Reconstruction.Whole Reconstruction.Expression
variable {w v z : World} {f : Extension w v} {sig : Scheme} {k : Key} {u : Body w.frag sig}

theorem after (ok : Original f k u) (g : Extension v z) : Original (f.comp g) k u := by
  obtain ⟨b,hb,eq⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨c,hc,heq⟩ := g.body b hb
  unfold Original
  rw [hc, Option.map_some, heq, eq]
  exact congrArg (fun t => some (⟨sig,t⟩ : Expansion z.frag)) (Term.map_comp f.hom g.hom u).symm

private theorem agreesAt {D : TypeModel} (hd : v.types = D)
    (b : SavedBody v.runtime v.lookup k) (δ : TyEnv b.scheme.arity) :
    v.runtimeAt hd b.scheme b.sym δ = @Term.value _ D _ _ (v.runtimeAt hd) b.term δ := by
  cases hd
  exact b.agrees δ

theorem exported (ok : Original f k u) : Linker.Export v.frame f.types_eq k u w.runtime := by
  obtain ⟨b,_,eq⟩ := Option.map_eq_some_iff.mp ok
  have law := agreesAt f.types_eq b
  cases b with
  | mk ty sym found t agree =>
    have hs : ty = sig := congrArg Sigma.fst eq
    subst ty
    have ht : t = u.map f.hom := eq_of_heq (Sigma.mk.inj eq).2
    subst t
    refine ⟨sym,found, fun δ => ?_⟩
    exact (law δ).trans (by simp only [Term.value, Term.eval_map, f.runtime_reduct])

variable {V : Linker.Profile} {s : Scope} {ts b pub} {ps : List String} {P : Profile}
    {A : Alignment P} {h : Header V w s ts b pub ps} {x : h.Tree P}

theorem registered_after (ok : h.Registered v) (g : Extension v z) : h.Registered z := by
  intro i
  obtain ⟨sym,k,found,grouped⟩ := ok i
  exact ⟨g.hom _ sym, k, g.lookup found, (g.inferred_lookup found).trans grouped⟩

theorem binds (ok : h.Matches A f x) (g : Extension v z) :
    letI := w.frame.types
    letI := V.observations h.ev
    Linker.Binds z.frame (f.comp g).types_eq s h.pat (x.emit (A.code w s.visible ps)) :=
  Linker.binds_of_projections h.total (fun i => exported (after (ok.original i) g))

theorem simultaneous (ok : h.Matches A f x) (g : Extension v z)
    (active : w.rules.isSome) (δ : TyEnv ps.length)
    (μ : Handler (P.forms w s.visible ps) (@Site.Value ps w.types δ))
    (ext : letI := w.types; Realizes (ps := ps) w.runtime δ (A.code w s.visible ps) (A.ok w s.visible ps) μ) :
    letI := w.frame.types
    letI := V.observations h.ev
    let y := x.denote (ps := ps) w.frame.runtime δ μ (fun i => i.elim0)
    ∃ σ, h.pat.Matches δ y [] (fun i => i.elim0) σ ∧ h.pat.Binds δ y [] (fun i => i.elim0) σ ∧
      (∀ τ, h.pat.Matches δ y [] (fun i => i.elim0) τ → τ = σ) ∧
      ∀ i, ∃ op : z.frag.Const (Linker.scheme (h.pat.scope []) i),
        z.lookup (Linker.key s (h.pat.scope []) i) = some ⟨_,op⟩ ∧
        z.runtimeAt (f.comp g).types_eq _ op δ = σ i := by
  let _ := w.frame.types
  let _ := V.observations h.ev
  obtain ⟨σ,hit,values⟩ := binds ok g δ
  have eval := x.eval_emit (w.dataLaw active) (w.listsLaw active) ext ok.meets
  have e := congrFun eval (fun i => i.elim0)
  have got : h.pat.Matches δ (x.denote (ps := ps) w.frame.runtime δ μ (fun i => i.elim0)) [] (fun i => i.elim0) σ :=
    e ▸ hit
  exact ⟨σ, got, h.pat.matches_binds got, fun _ hm => h.pat.matches_unique δ _ _ hm got, values⟩

end Silmaril.Logic.Lem.Pattern.Source.Whole.Proofs
