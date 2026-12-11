module

public import Silmaril.Logic.Lem.Scheduling.Isolation.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation.Proofs
open Core

variable {w u v : World} {k : Key} {ns : Namespace} {e : Surface.Expr} {s : Scheme}
    {z : Inference.Expr w.frag 0} {a : Body w.frag s}

private theorem aligned_body {sig : Signature} (b : Checked u ns sig.params [] Fin.elim0 e.val sig.result)
    {group : Option (Shape.Scheme sig.scheme)}
    (fresh : u.lookup k = none) (tail : Extension (u.extend k sig.scheme b.term group) v)
    (i : ScopeMap w v) (h : Resolved w ns [] e.val z) {a : Body w.frag sig.scheme}
    (ok : Inference.check Fin.elim0 z sig.result = some a) (ordinary : OrdinaryBody v k ns e) :
    b.term.map (Hom.left.comp tail.hom) = a.map i.hom := by
  have move := i.resolve h
  apply ((Resolved.check_iff_unique (ps := sig.params) move (a.map i.hom)).mp
    (Inference.check_map i.hom ok) _).mp
  rcases ordinary with stock | saved
  · let f := (Extension.add u k sig.scheme b.term fresh group).comp tail
    have low := b.lowers.map f
    have eq := ((move.lowers_iff stock).mp low).2
    rw [Term.erase_map]
    change Resolved v ns [] e.val (Inference.forget (b.term.erase.map f.hom))
    rw [eq]; exact move
  · obtain ⟨d, hd, body⟩ : ∃ d, (u.extend k sig.scheme b.term group).bodyAt k = some d ∧
        d.expansion = ⟨sig.scheme, b.term.map Hom.left⟩ := u.saves k sig.scheme b.term
    obtain ⟨c, hc, eq⟩ := tail.body d hd
    rw [body, Expansion.map] at eq
    change c.expansion = ⟨sig.scheme, (b.term.map Hom.left).map tail.hom⟩ at eq
    have both : (b.term.map Hom.left).map tail.hom = b.term.map (Hom.left.comp tail.hom) :=
      (Term.map_comp Hom.left tail.hom b.term).symm
    have eq' := eq.trans (congrArg (fun z => (⟨sig.scheme, z⟩ : Expansion v.frag)) both)
    have tree := congrArg (fun t : Expansion v.frag => Inference.forget t.2.erase) eq'
    obtain ⟨d, eqd, hd⟩ := saved
    cases Option.some.inj (eqd.symm.trans hc)
    exact tree ▸ hd

variable {S : Lem.Development.Signature} {spec : Option Signature}

theorem recorded_of_signed {sig : Signature} (job : Lem.Development.Presents S k ns (some sig) e)
    (ordinary : OrdinaryBody S.world k ns e) : Recorded S.world k ns e sig.scheme := by
  obtain ⟨_, _, _, _, _, accepted, name, _⟩ := job
  rcases accepted with declared | ⟨bad, _⟩
  · cases declared; exact ⟨⟨_, name⟩, ordinary⟩
  · cases bad

theorem definition_at (i : ScopeMap w S.world) (job : Lem.Development.Presents S k ns spec e)
    {sym : S.frag.Const s} (found : S.world.lookup k = some ⟨s, sym⟩)
    (h : Resolved w ns [] e.val z) (ok : Inference.check Fin.elim0 z s.body = some a)
    (ordinary : OrdinaryBody S.world k ns e) (N : S.Model) :
    letI := N.val.types
    ∀ δ, N.val.terms s sym δ = a.value (N.val.terms.reduct i.hom) δ := by
  obtain ⟨u, sig, b, tail, fresh, _, name, law⟩ := job
  cases Option.some.inj (name.symm.trans found)
  let _ := N.val.types
  have body := aligned_body b fresh tail i h ok ordinary
  let dt := Lem.Development.definition (define (s := sig.scheme) b.term) sig.scheme .fresh
  have sat : Lem.ToHOL.family.holds (N.val.reduct tail.hom) dt :=
    (Lem.ToHOL.family.plain.sat_map tail.hom N.val dt).mp (N.property.2 _ law)
  have defn : N.val.terms sig.scheme (tail.hom _ (.inr .fresh)) =
      (define (s := sig.scheme) b.term).model (N.val.terms.reduct (Hom.left.comp tail.hom)) sig.scheme .fresh :=
    (Lem.Development.definition_iff _ _ _ _).mp sat
  intro δ
  calc
    _ = b.term.value (N.val.terms.reduct (Hom.left.comp tail.hom)) δ := congrFun defn δ
    _ = (b.term.map (Hom.left.comp tail.hom)).value N.val.terms δ := by
      simp only [Term.value, Term.eval_map]
    _ = _ := by rw [body]; simp only [Term.value, Term.eval_map]

private def send {s : Scheme} (f : Hom w.frag v.frag) (sym : v.frag.Const s) :
    Hom (w.frag.sum (single s)) v.frag
  | _, .inl x => f _ x
  | _, .inr .fresh => sym

private def join (f : ScopeMap w v) {sym : v.frag.Const s}
    (name : v.lookup k = some ⟨s, sym⟩) (a : Body w.frag s) : ScopeMap (w.extend k s a) v where
  hom := send f.hom sym
  data := f.data
  lists := f.lists
  names x y h := by
    change (if x = k then some (⟨s, .inr .fresh⟩ : Entry (w.frag.sum (single s)))
      else (w.lookup x).map (Entry.map Hom.left)) = some y at h
    split at h
    · subst x; cases Option.some.inj h; exact name
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact f.names _ _ hc

private def expand {s : Scheme} (a : Body w.frag s) (M : Interpretation w.frag) :
    Interpretation (w.frag.sum (single s)) :=
  ⟨M.types, @Definitions.extend M.types _ _ (define a) M.terms⟩

private theorem lift_reduct (i : ScopeMap w S.world) (job : Lem.Development.Presents S k ns spec e)
    (h : Resolved w ns [] e.val z) (ok : Inference.check Fin.elim0 z s.body = some a)
    (rec : Recorded S.world k ns e s) :
    ∃ f : ScopeMap (w.extend k s a) S.world, Hom.left.comp f.hom = i.hom ∧ ∀ N : S.Model,
      N.val.reduct f.hom = expand a (N.val.reduct i.hom) := by
  obtain ⟨⟨sym, found⟩, ord⟩ := rec
  refine ⟨join i found a, rfl, fun N => ?_⟩
  let _ := N.val.types
  apply congrArg (Interpretation.mk N.val.types)
  funext s' x
  cases x with
  | inl c => rfl
  | inr c =>
    cases c
    exact funext (definition_at i job found h ok ord N)

variable {T : Lem.Development.Signature} {jobs : List Job}

theorem shared_models (i : Extension w S.world) (j : Extension w T.world)
    (l : ∀ k ns spec e, Job.definition k ns spec e ∈ jobs → Lem.Development.Presents S k ns spec e)
    (r : ∀ k ns spec e, Job.definition k ns spec e ∈ jobs → Lem.Development.Presents T k ns spec e)
    (chain : Shared w jobs S.world T.world u) :
    ∃ (inc : Extension w u) (f : ScopeMap u S.world) (g : ScopeMap u T.world),
      inc.hom.comp f.hom = i.hom ∧ inc.hom.comp g.hom = j.hom ∧ ∀ (M : S.Model) (N : T.Model),
        M.val.reduct f.hom = N.val.reduct g.hom ↔ M.val.reduct i.hom = N.val.reduct j.hom := by
  induction chain with
  | imports =>
    let a := Lem.Development.inclusion Lem.Development.pinned i (Lem.Development.fixed w)
    let b := Lem.Development.inclusion Lem.Development.pinned j (Lem.Development.fixed w)
    refine ⟨.id w, .ofEmbedding a, .ofEmbedding b, Lem.Development.inclusion_hom _ i _,
      Lem.Development.inclusion_hom _ j _, fun M N => ?_⟩
    simp only [ScopeMap.ofEmbedding, a, b, Lem.Development.inclusion_hom]
  | add _ mem fresh h ok hl hr ih =>
    obtain ⟨inc, a, b, ia, ib, same⟩ := ih
    obtain ⟨f, fa, hf⟩ := lift_reduct a (l _ _ _ _ mem) h ok hl
    obtain ⟨g, gb, hg⟩ := lift_reduct b (r _ _ _ _ mem) h ok hr
    refine ⟨inc.comp (.add _ _ _ _ fresh), f, g, ?_, ?_, fun M N => ?_⟩
    · exact (congrArg inc.hom.comp fa).trans ia
    · exact (congrArg inc.hom.comp gb).trans ib
    rw [hf M, hg N, ← same M N]
    exact ⟨fun p => congrArg (Interpretation.reduct Hom.left) p, congrArg _⟩

variable {t : Surface.Target} {reg : Registry} {b₀ : World} {fs gs : List Surface.File}
    {b : Build t reg b₀ fs} {c : Build t reg b₀ gs}

open Lem.Development (runtime fixed pinned)

theorem shared_runtime (i : Extension w b.world) (j : Extension w c.world)
    (perm : b.files.jobs.Perm c.files.jobs) (chain : Shared w b.files.jobs b.world c.world u) :
    ∃ (f : ScopeMap u b.world) (g : ScopeMap u c.world),
      (runtime b.world).reduct f.hom = (runtime c.world).reduct g.hom := by
  let L := Lem.Development.linked b pinned (fixed b₀)
  let R := Lem.Development.linked c pinned (fixed b₀)
  obtain ⟨_, f, g, _, _, eq⟩ := shared_models (S := L) (T := R) i j
    (fun _ _ _ _ h => Lem.Development.presents _ _ b h)
    (fun _ _ _ _ h => Lem.Development.presents _ _ c (perm.mem_iff.mp h)) chain
  have mem : runtime b₀ ∈ (fixed b₀).admitted := ⟨rfl, fun _ he => he.elim⟩
  let M : L.Model := ⟨runtime b.world, (Lem.Development.runtime_admitted b.files.extension _).mpr mem⟩
  let N : R.Model := ⟨runtime c.world, (Lem.Development.runtime_admitted c.files.extension _).mpr mem⟩
  exact ⟨f, g, (eq M N).mpr ((Lem.Development.runtime_reduct i).trans (Lem.Development.runtime_reduct j).symm)⟩

theorem compare_claims (f : ScopeMap u w) (g : ScopeMap u v) (x : Claim w) (y : Claim v)
    (jobs : x.job = y.job) (det : Determined u x.job) (p : Ordinary x) (q : Ordinary y)
    (M : Interpretation w.frag) (N : Interpretation v.frag) (eq : M.reduct f.hom = N.reduct g.hom) :
    @Term.value _ M.types _ _ M.terms x.term Fin.elim0 =
      @Term.value _ N.types _ _ N.terms y.term Fin.elim0 := by
  obtain ⟨_, scope, _, source⟩ := Job.claim.inj jobs
  obtain ⟨_, d, h, ok⟩ := det
  rw [f.claim_term x h ok p, g.claim_term y (by rw [← scope, ← source]; exact h) ok q]
  simp only [Term.value, Term.eval_map]
  exact congrArg (fun P : Interpretation u.frag =>
    @Term.value _ P.types _ _ P.terms d Fin.elim0) eq

private theorem runtime_at (f : ScopeMap u w) (g : ScopeMap u v)
    (eq : (runtime w).reduct f.hom = (runtime v).reduct g.hom) {D : TypeModel}
    (hd : w.types = D) (hd' : v.types = D) :
    @Model.reduct D _ _ f.hom (w.runtimeAt hd) = @Model.reduct D _ _ g.hom (v.runtimeAt hd') := by
  have repr {D : TypeModel} (a : World) (h : a.types = D) (i : ScopeMap u a) :
      (runtime a).reduct i.hom = ⟨D, @Model.reduct D _ _ i.hom (a.runtimeAt h)⟩ := by
    subst D; rfl
  rw [repr w hd, repr v hd'] at eq
  exact eq_of_heq (Interpretation.mk.inj eq).2

theorem compare_values (f : ScopeMap u b.world) (g : ScopeMap u c.world)
    (eq : (runtime b.world).reduct f.hom = (runtime c.world).reduct g.hom)
    {px py} (x : Shallow.Value b px s) (y : Shallow.Value c py s) (key : x.key = y.key)
    {sym : u.frag.Const s} (found : u.lookup x.key = some ⟨s, sym⟩) :
    x.apply = y.apply := by
  have hx := (f.names _ _ found).symm.trans x.found
  have hy := (g.names _ _ (key ▸ found)).symm.trans y.found
  have first : f.hom s sym = x.symbol := eq_of_heq (Sigma.mk.inj (Option.some.inj hx)).2
  have second : g.hom s sym = y.symbol := eq_of_heq (Sigma.mk.inj (Option.some.inj hy)).2
  have terms := runtime_at f g eq b.files.extension.types_eq c.files.extension.types_eq
  have app := congrFun (congrFun terms s) sym
  change b.world.runtimeAt _ s (f.hom s sym) = c.world.runtimeAt _ s (g.hom s sym) at app
  rw [first, second] at app
  exact app

variable {r : Rules} {D : Core.TypeModel} {hooks : Hooks (some r) D} {prev xs ys : List Surface.File}
    {a : DevelopmentWith r D prev} {l : DevelopmentWith r D (prev ++ xs)}
    {q : DevelopmentWith r D (prev ++ ys)} {px py : Key}

theorem after_shared_runtime (ind : Independent xs) (perm : xs.Perm ys)
    (left : linkAfter hooks a xs = .ok l) (right : linkAfter hooks a ys = .ok q)
    (chain : Shared a.world l.files.jobs l.world q.world u) :
    ∃ (f : ScopeMap u l.world) (g : ScopeMap u q.world),
      (runtime l.world).reduct f.hom = (runtime q.world).reduct g.hom := by
  have jobs := after_jobs_perm ind perm left right
  obtain ⟨b, rfl⟩ := Lem.Development.linkAfter_append left
  obtain ⟨c, rfl⟩ := Lem.Development.linkAfter_append right
  exact shared_runtime (b := a.append b) (c := a.append c) b.files.extension c.files.extension jobs chain

theorem after_value_eq (ind : Independent xs) (perm : xs.Perm ys)
    (left : linkAfter hooks a xs = .ok l) (right : linkAfter hooks a ys = .ok q)
    (chain : Shared a.world l.files.jobs l.world q.world u)
    (x : Shallow.Value l px s) (y : Shallow.Value q py s) (key : x.key = y.key)
    {sym : u.frag.Const s} (found : u.lookup x.key = some ⟨s, sym⟩) :
    x.apply = y.apply := by
  obtain ⟨f, g, eq⟩ := after_shared_runtime ind perm left right chain
  exact compare_values f g eq x y key found

theorem after_shared_run (ind : Independent xs) (perm : xs.Perm ys)
    (left : linkAfter hooks a xs = .ok l) (right : linkAfter hooks a ys = .ok q)
    (chain : Shared a.world l.files.jobs l.world q.world u)
    (un : UniqueJob l.files.jobs k) (x : Shallow.NamedClaim l k) (y : Shallow.NamedClaim q k)
    (det : Determined u x.claim.job) (p₁ : Ordinary x.claim) (p₂ : Ordinary y.claim) :
    x.claim.run = y.claim.run := by
  obtain ⟨f, g, eq⟩ := after_shared_runtime ind perm left right chain
  have jobs := named_job_eq (after_jobs_perm ind perm left right) un x y
  exact compare_claims f g _ _ jobs det p₁ p₂ (runtime l.world) (runtime q.world) eq

end Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation.Proofs
