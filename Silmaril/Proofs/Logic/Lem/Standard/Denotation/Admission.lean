module

public import Silmaril.Logic.Lem.Standard.Denotation.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Sites
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import Silmaril.Logic.Lem.Development.Coverage.Thms
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Sites

namespace Silmaril.Logic.Lem.Standard.Denotation.Proofs
open Core Elaboration Development CrossTarget.Scheduled

variable {w u v z : World} {k : Key} {s : Scheme}

public theorem data_iff (e : Extension w z) (N : Interpretation z.frag) :
    HasData w (N.reduct e.hom) ↔ HasData z N := by
  have eq := (inclusion pinned e (Development.fixed w)).data
  rw [inclusion_hom] at eq
  unfold HasData
  rw [← eq]
  rfl

public theorem reduce (P : InstallPolicy) (e : Extension w z) (C : Contract w.frag)
    {N : Interpretation z.frag} (h : N ∈ (follow P e C).admitted) :
    N.reduct e.hom ∈ C.admitted := by
  rw [← inclusion_hom P e C]
  exact ((inclusion P e C).reduct ⟨N, h⟩).property

public theorem defined (P : InstallPolicy) (C : Contract w.frag)
    {e : Extension w z} {pre : Extension w u} {b : Body u.frag s} {fresh : u.lookup k = none}
    {g : Option (Shape.Scheme s)} {post : Extension (u.extend k s b g) z}
    (cut : Cut e pre ((Extension.add u k s b fresh g).comp post))
    {N : Interpretation z.frag} (h : N ∈ (follow P e C).admitted) :
    letI := N.types
    N.terms _ (post.hom s (.inr .fresh)) = b.value (N.terms.reduct (Hom.left.comp post.hom)) := by
  rw [cut.contract] at h
  have before := reduce P post ((follow P pre C).define (define b)) h
  exact (definition_iff (define b) (N.reduct post.hom) s .fresh).mp (before.2 _ (.inr ⟨s, .fresh, rfl⟩))

private theorem opaque_key (e : Extension u v) {x} (h : u.lookup k = some x)
    (empty : u.bodyAt k = none) : v.bodyAt k = none := by
  induction e with
  | id | note | replace => exact empty
  | add _ j _ _ fresh _ =>
    have ne : k ≠ j := by rintro rfl; cases fresh.symm.trans h
    simp [World.extend, World.extendAt, ne, empty]; rfl
  | install => simp [World.install, World.batch, World.batchAt, empty]; rfl
  | comp a b ia ib => exact ib (a.lookup h) (ia h empty)

private theorem unique_term {b b' : Body z.frag s} (h : Stored z k b) (j : Stored z k b') : b = b' := by
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨y, hy, je⟩ := j
  cases Option.some.inj (hy.symm.trans hx)
  exact eq_of_heq (Sigma.mk.inj (he.symm.trans je)).2

public theorem stored (P : InstallPolicy) (e : Extension w z) (C : Contract w.frag)
    {c : z.frag.Const s} {b : Body z.frag s} (old : w.lookup k = none)
    (key : z.lookup k = some ⟨s, c⟩) (saved : Stored z k b)
    {N : Interpretation z.frag} (h : N ∈ (follow P e C).admitted) :
    letI := N.types
    N.terms s c = b.value N.terms := by
  let _ := N.types
  cases introduction e old key with
  | @defined u pre rhs fresh g post cut eq =>
    have hb : Stored (u.extend k s rhs g) k (s := s) (rhs.map Hom.left) := World.saves _ k s rhs
    have matching := unique_term saved (hb.map post)
    have eqn := defined P C cut h
    rw [matching, eq]
    funext δ
    erw [Term.value, Term.eval_map, Term.eval_map]
    exact congrFun eqn δ
  | primitive pre p ok x post cut name _ =>
    have lookup : (World.install _ p).lookup k = some ⟨s, .inr x⟩ := by
      simp [World.install, World.batch, name, Entry.map]; rfl
    have none := opaque_key post lookup (by simp [World.install, World.batch, World.batchAt, name]; rfl)
    obtain ⟨_, hs, _⟩ := saved
    cases none.symm.trans hs

public theorem primitive_iff (P : InstallPolicy) (C : Contract w.frag)
    {e : Extension w z} {pre : Extension w u} {p : Primitives u} {ok : u.rules.isSome}
    {post : Extension (u.install p) z}
    (cut : Cut e pre ((Extension.install u p ok).comp post)) (R : PrimitiveRelation u.frag p.frag) :
    (∀ N ∈ (follow P e C).admitted,
      R (N.reduct (Hom.left.comp post.hom)) (N.reduct (Hom.right.comp post.hom)).terms) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P p).admitted →
      join M a ∈ canExtend P post Set.univ → R M a := by
  rw [cut.contract P C]
  let B := (follow P pre C).extend Hom.left (P p)
  have image := canExtend_image P post B Set.univ
  rw [Set.inter_univ] at image
  constructor
  · intro all M hm a ha live
    have hab : join M a ∈ B.admitted := by unfold B; erw [Contract.admitted_extend]; exact ⟨hm, ha⟩
    obtain ⟨N, hn, he⟩ := (Set.ext_iff.mp image _).mpr ⟨hab, live⟩
    have law := all N hn
    change R ((N.reduct post.hom).reduct Hom.left) ((N.reduct post.hom).reduct Hom.right).terms at law
    rw [he] at law
    exact law
  · intro localLaw N hn
    obtain ⟨h, live⟩ := (Set.ext_iff.mp image _).mp ⟨N, hn, rfl⟩
    unfold B at h
    erw [Contract.admitted_extend] at h
    have eq := join_reduct (N.reduct post.hom)
    exact localLaw _ h.1 _ (eq.symm ▸ h.2) (eq.symm ▸ live)

end Silmaril.Logic.Lem.Standard.Denotation.Proofs
