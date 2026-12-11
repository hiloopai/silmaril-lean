module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Realization

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
open Core Elaboration Indreln.Source.Adapter
variable {g : Store} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {sp : Surface.Span} {ts : Surface.Targets} {D : TypeModel} {h : Relations g s ms rs} {m : Modes h}
  {xs : (h.plan (sp := sp) (ts := ts)).Terms g s} {I : Inputs D} {A : Valuation D g}
  {B : Valuation D m.publish} {u : (h.plan (sp := sp) (ts := ts)).Value (D := D)}

private theorem point {a : Assignment h D} {Y : Indreln.Relations D (h.sig a.width) a.types}
    (ok : m.Runs xs I A B u a Y) :
    IsLeast {Z | h.Closed u a.width a.types a.dictionaries Z} Y ∧ m.At xs I A B u a := by
  obtain ⟨w, hd, bs, b, e, prog, eq, order, rfl, saved⟩ := ok
  subst D
  refine ⟨eq.least, w, bs, b, e, w.runtime, prog.carriers e.generated, eq, order, fun p => ?_⟩
  obtain ⟨z, same, val⟩ := saved p
  exact ⟨z, same, _, val, prog.generated_value _ _ _⟩

theorem sound (ok : m.Realized xs I A B u) : m.Means xs I A B u := by
  constructor
  · intro v δ
    obtain ⟨table, publicKey, all⟩ := ok v δ
    exact ⟨table, publicKey, fun ds => (point (all ds)).1⟩
  · rintro ⟨v, δ, ds⟩
    obtain ⟨_, _, all⟩ := ok v δ
    exact (point (all ds)).2

private theorem checkPoint {c : Checkers h} {N : Valuation D c.publish}
    {a : Assignment h D} {Y : Indreln.Relations D (h.sig a.width) a.types}
    (ok : c.Runs xs I A N u a Y) :
    IsLeast {Z | h.Closed u a.width a.types a.dictionaries Z} Y ∧ c.At xs I A N u a := by
  obtain ⟨w, hd, bs, b, e, prog, eq, order, rfl, all⟩ := ok
  subst D
  exact ⟨eq.least, w, bs, b, e, w.runtime, _, _, eq, order, all, fun x => prog.generated_value _ x _⟩

theorem checkerSound {c : Checkers h} {N : Valuation D c.publish}
    (ok : c.Realized xs I A N u) : c.Means xs I A N u := by
  constructor
  · intro v δ
    obtain ⟨table, publicKey, all⟩ := ok v δ
    exact ⟨table, publicKey, fun ds => (checkPoint (all ds)).1⟩
  · rintro ⟨v, δ, ds⟩
    obtain ⟨_, _, all⟩ := ok v δ
    exact (checkPoint (all ds)).2

private abbrev Exact {k} (x : Context k) (δ : TyEnv x.params.length) (i : Fin x.count) (path : Key)
    (name : String) (r : Results D)
    (f : @Val _ D δ (.arr (named path name) (maybeTy (bundleTy (x.sig i).types))))
    (Y : x.Candidates D δ) : Prop :=
  ∀ ys, (∃ v, (r.maybeAt δ _).symm (f v) = some (bundle r δ (x.sig i).types ys)) ↔ ys ∈ Y i

private theorem move {k} {x y : Context k} (eq : x = y) (δ : TyEnv x.params.length)
    {i : Fin x.count} {j : Fin y.count} (ij : i.val = j.val) {path} {a b : String} (ab : a = b)
    {r : Results D} {f z Y} (ok : Exact y (Context.assign eq δ) j path b r z Y) (same : HEq f z) :
    Exact x δ i path a r f (Context.back eq δ Y) := by
  cases eq; cases Fin.ext ij; cases ab; cases eq_of_heq same; exact ok

theorem complete {c : Checkers h} {N : Valuation D c.publish} (law : c.Means xs I A N u) (a : Assignment h D) :
    ∃ (R : Results D) (table : _), c.maybe.Agrees A R ∧
      h.header.Public s (Indreln.Source.memberNames ms) N.plain N.qualified a.types a.width table ∧
      c.Complete N a R
        (Indreln.relations (h.predicates a.width a.types (h.header.apply a.width a.types table a.dictionaries))) := by
  obtain ⟨w, bs, b, e, M, C, vals, eq, _, agrees, ok⟩ := law.2 a
  obtain ⟨table, key, peer⟩ := eq.public_eq law.1
  refine ⟨C.results, table, agrees.results, key, ?_⟩
  rw [peer]
  intro i
  obtain ⟨j, hc, ij, _, _, val⟩ := agrees.checkers i
  have pair := e.roles_at j
  rw [show j.cast (congrArg Context.count e.layout.symm) = i from Fin.ext ij.symm] at pair
  have wit : witnessName ms i = witnessName bs j :=
    congrArg (fun t => (t.2.1.map (·.val)).getD "") pair.symm
  exact move e.layout a.types (i := i) (j := j) ij wit (path := s.path)
    (checker_exact b C M (types a e) j hc (ok _)) val

theorem observe {v : Store} {ps ls ws Γ ty} {store : Store} {f : Operation h store}
    {B : Valuation D store}
    (C : Valuation D v) (saved : f.Saved B C)
    (r : Qualified.RigidRef v ps ws ls Γ ty) (key : r.key = f.key)
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) :
    ∃ a, f.Reads r δ ρ a ∧ HEq (r.value C.qualified δ ρ) (f.observe B a) := by
  obtain ⟨k, mark, q, reg, ν, ds, site, args, bound⟩ := r
  change k = _ at key
  subst k
  have eq := Option.some.inj (reg.symm.trans saved.seen)
  subst q
  obtain ⟨n, rfl⟩ := f.index.surjective ν
  obtain ⟨rfl, rfl, e, e'⟩ := Qualified.RigidSite.mk.inj (site.symm.trans (f.site n))
  cases eq_of_heq e
  cases eq_of_heq e'
  refine ⟨⟨n, δ, args.pull ρ⟩, ⟨rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, heq_of_eq ?_⟩
  unfold Qualified.RigidRef.value Operation.observe
  erw [saved.agrees n]

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
