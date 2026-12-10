module

public import Silmaril.Logic.Lem.Development.Elimination.Defs
public import Silmaril.Logic.Lem.Development.Coverage.Thms

public section

namespace Silmaril.Logic.Lem.Development.Proofs

open Core
open Elaboration (World Extension)

open Recursion.Reify (old oldTerm)

variable {F G : Fragment} {n d : Nat}

private theorem old_map (l : Linked F n d) :
    old (l.map (Hom.left (G := G))) = some ⟨l, rfl⟩ := by
  induction l with
  | var | bool => rfl
  | global r => cases r; rfl
  | lam a t ih => simp only [Linked.map, old, ih]; rfl
  | app t s it is => simp only [Linked.map, old, it, is]; rfl

private theorem oldTerm_map {Γ : Ctx n d} {a : Ty n} (t : Term F Γ a) :
    oldTerm Γ a (t.map (Hom.left (G := G))).erase = some ⟨t, rfl⟩ := by
  have ok : t.erase.check Γ a = some t := (Linked.check_eq_some_iff t).mpr rfl
  have back (u : Linked (F.sum G) n d) (eq : t.erase.map Hom.left = u) :
      old u = some ⟨t.erase, eq⟩ := by subst u; exact old_map _
  simp only [oldTerm, back _ (Term.erase_map Hom.left t).symm, bind, Option.bind_some]
  split <;> simp_all

theorem eliminate?_install {w : World} (batch : Elaboration.Primitives w) (enabled : w.rules.isSome)
    (p : Sentence (w.install batch).frag) (r : Sentence w.frag) :
    eliminate? (.install w batch enabled) p = some r ↔ r.map Hom.left = p := by
  constructor
  · intro ok
    obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact congrArg Term.close (Term.erase_injective t.property)
  · rintro rfl
    change (oldTerm r.ctx .bool (r.body.map Hom.left).erase).map _ = _
    rw [oldTerm_map]; rfl

variable {u v : World} (P : InstallPolicy) (e : Extension u v) (C : Contract u.frag)
  (h : installs e = false)

theorem eliminate?_eq (p : Sentence v.frag) :
    eliminate? e p = some (eliminate e h p) := by
  induction e with
  | id | note | replace | add => rfl
  | install => cases h
  | comp a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp h
    change (eliminate? b p).bind (eliminate? a) = _
    rw [ib hb, Option.bind_some, ia ha]
    rfl

theorem eliminate?_iff (N : (Signature.mk v (follow P e C)).Model)
    {p : Sentence v.frag} {r : Sentence u.frag} (ok : eliminate? e p = some r) :
    r.holds ((inclusion P e C).reduct N).val ↔ p.holds N.val := by
  induction e with
  | id | note | replace =>
    cases Option.some.inj ok
    rfl
  | install w batch enabled =>
    have eq := (eliminate?_install batch enabled p r).mp ok
    exact (r.holds_map Hom.left N.val).symm.trans (iff_of_eq (congrArg (Sentence.holds N.val) eq))
  | add w k s t _ =>
    cases Option.some.inj ok
    exact (Directives.Inline.holds_eliminate (Elaboration.define t) _ p).trans
      (iff_of_eq (congrArg p.holds ((define_iff _ C _).mp N.property).2.symm))
  | comp a b ia ib =>
    obtain ⟨q, hb, ha⟩ := Option.bind_eq_some_iff.mp ok
    exact (ia C ((inclusion P b _).reduct N) ha).trans (ib _ N hb)

theorem eliminate?_append {t : Surface.Target} {fs gs : List Surface.File}
    {reg mid out : Elaboration.Registry} {z : World}
    (a : Elaboration.Files t reg u fs mid v) (b : Elaboration.Files t mid v gs out z)
    (p : Sentence z.frag) :
    eliminate? (a.append b).extension p = (eliminate? b.extension p).bind (eliminate? a.extension) := by
  induction a with
  | nil => exact (bind_pure (eliminate? b.extension p)).symm
  | cons f rest ih =>
    change (eliminate? (rest.append b).extension p).bind _ = _
    rw [ih, Option.bind_assoc]
    rfl

theorem entails_eliminate? {ps : Set (Sentence v.frag)} {rs : Set (Sentence u.frag)}
    {p : Sentence v.frag} {r : Sentence u.frag}
    (premises : eliminate? e '' ps = some '' rs) (ok : eliminate? e p = some r) :
    (plain.room ⟨v, follow P e C⟩).Entails ps p ↔
      (plain.room ⟨u, reachable P e C⟩).Entails rs r := by
  let f := inclusion P e C
  have range : (reachable P e C).admitted = Interpretation.reduct f.hom '' (follow P e C).admitted := by
    rw [admitted_reachable, inclusion_hom]
  constructor
  · rintro valid ⟨M, hm⟩ hr
    obtain ⟨N, hn, rfl⟩ := (Set.ext_iff.mp range M).mp hm
    refine (eliminate?_iff P e C ⟨N, hn⟩ ok).mpr (valid ⟨N, hn⟩ fun x hx => ?_)
    obtain ⟨y, hy, eq⟩ := premises.subset ⟨x, hx, rfl⟩
    exact (eliminate?_iff P e C ⟨N, hn⟩ eq.symm).mp (hr y hy)
  · intro valid N hp
    have mem := range.symm.subset (Set.mem_image_of_mem _ N.property)
    refine (eliminate?_iff P e C N ok).mp (valid ⟨_, mem⟩ fun y hy => ?_)
    obtain ⟨x, hx, eq⟩ := premises.symm.subset ⟨y, hy, rfl⟩
    exact (eliminate?_iff P e C N eq).mpr (hp x hx)

variable {t : Surface.Target} {fs : List Surface.File} {reg : Elaboration.Registry}
  {a : Elaboration.Build t reg u fs} {k : Elaboration.Key}

theorem native_eliminate? (n : Shallow.NamedClaim a k) {r : Sentence u.frag}
    (ok : eliminate? a.files.extension (assertion n.claim) = some r) :
    n.Holds ↔ r.holds (runtime u) := by
  let e := a.files.extension
  have valid := (runtime_admitted e (fixed u)).mpr ⟨rfl, fun _ h => h.elim⟩
  have eq := eliminate?_iff pinned e (fixed u) ⟨_, valid⟩ ok
  change r.holds ((runtime a.world).reduct (inclusion pinned e (fixed u)).hom) ↔ _ at eq
  rw [inclusion_hom, runtime_reduct] at eq
  exact (eq.trans (assertion_iff _ _)).symm

end Silmaril.Logic.Lem.Development.Proofs
