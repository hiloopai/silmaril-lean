module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Defs

public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
open Core Elaboration Library.Collections
variable {t : Surface.Target} {D : TypeModel} {r : Rules}

theorem ordered (p : Standard.Prepared .hol) (arb : Ordered.Arbitrary) :
    SpecPolicy p (Ordered.policy p arb) := by
  rintro s l x ascii ty pub w v ((ext | prior) | ⟨cs, no | prior⟩)
  · exact .inr ⟨_, fun _ => Ordered.unchanged p arb, ext⟩
  · exact SpecPolicy.standard p (.inl prior)
  · exact no.elim
  · exact SpecPolicy.standard p (.inr ⟨cs, prior⟩)

theorem unfoldr {p : Standard.Prepared t} (old : SpecPolicy p r)
    (e : (Library.Lists.Unfoldr.rules t).target = r.target) :
    SpecPolicy p ((Library.Lists.Unfoldr.rules t).union r e) := by
  rintro s l x ascii ty pub w v ((ext | prior) | ⟨cs, no | prior⟩)
  · have bad := ext.2.1
    simp [Library.Lists.Unfoldr.accepts, Library.Lists.Unfoldr.selected] at bad
  · exact old (.inl prior)
  · exact no.elim
  · exact old (.inr ⟨cs, prior⟩)

theorem realized {p : Standard.Prepared t} {ss} (d : Spine t ss) (gov : SpecPolicy p d.policy)
    {o : Op} (ne : o ≠ .ordered) (has : d.jobs.any (Client.installs o)) :
    ∃ f, p.collections o = some f ∧ Realized o f d.world.frame := by
  obtain ⟨j, atJob, found⟩ := List.any_eq_true.mp has
  unfold Client.installs at found
  split at found
  · obtain ⟨key, rfl⟩ := of_decide_eq_true found
    obtain ⟨w, i, tail, _⟩ := d.development.installed atJob
    have hr := (i.extension.comp tail).rules_eq.symm.trans d.development.files.extension.rules_eq
    obtain ⟨_, reg, h⟩ := i.justified
    cases Option.some.inj (reg.symm.trans hr)
    rcases gov (h.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩) with base | ⟨lib, eq, law⟩
    · obtain ⟨_, f, _, yes, ok⟩ := named (p.collectionSpec key base) key
      exact ⟨f, yes, ok.map tail⟩
    · obtain ⟨_, f, _, yes, ok⟩ := named law key
      exact ⟨f, (eq o ne).symm.trans yes, ok.map tail⟩
  · cases found

private theorem fullValue {w : World} {o : Op} {f : o.Value D} (h : Realized o f w.frame)
    {c : w.frag.Const o.profile.lower} (hc : w.lookup o.slot.key = some ⟨_, c⟩) :
    HEq (w.runtime _ c) (lift o f) := by
  obtain ⟨eq, b, found, holds⟩ := h
  cases eq
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (hc.symm.trans found))).2
  exact heq_of_eq (funext holds)

private theorem sameSupply {D E : TypeModel} (types : D = E) {o : Op} {f : o.Value D} {g : o.Value E}
    (e : HEq (some f) (some g)) : HEq (lift o f) (lift o g) := by
  cases types
  cases Option.some.inj (eq_of_heq e)
  rfl

variable {ss tt : Sources} (h : Spine .hol ss) (i : Spine .isabelle tt)
    (p : Standard.Prepared .hol) (q : Standard.Prepared .isabelle)

theorem paired
    (hg : SpecPolicy p h.policy) (ig : SpecPolicy q i.policy)
    (hp : p.collections? = some (Standard.fullCollections .hol))
    (hq : q.collections? = some (Standard.fullCollections .isabelle))
    (types : p.types = q.types) (codec : HEq p.results? q.results?)
    {o : Op} (un : o ≠ .mapUnion) (ord : o ≠ .ordered)
    (left : h.jobs.any (Client.installs o)) (right : i.jobs.any (Client.installs o))
    {x : h.world.frag.Const o.profile.lower} {y : i.world.frag.Const o.profile.lower}
    (a : h.world.lookup o.slot.key = some ⟨_,x⟩) (b : i.world.lookup o.slot.key = some ⟨_,y⟩) :
    HEq (h.world.runtime _ x) (i.world.runtime _ y) := by
  obtain ⟨f, hf, rf⟩ := realized h hg ord left
  obtain ⟨g, hi, ri⟩ := realized i ig ord right
  have eq := collections_same p q types codec hp hq o un ord
  rw [hf, hi] at eq
  exact (fullValue rf a).trans ((sameSupply types eq).trans (fullValue ri b).symm)

private theorem outside {lib : Supply D} {s l x ascii ty pub w v}
    (other : ∀ o : Op, s.key x.val ≠ o.slot.key)
    (h : Declaration lib t w s ⟨l, .spec x ascii ty⟩ pub v) : False := by
  cases h with
  | op _ _ _ _ _ _ src =>
    cases src with
    | spec _ _ key => exact other _ key

private theorem separate (o : Op) : o.slot.owner ≠ "Machine_word" ∧ o.slot.owner ≠ "Basic_classes" := by
  cases o <;> decide +kernel

open Library

theorem structural {p : Standard.Prepared t} {ss} (d : Spine t ss) (gov : SpecPolicy p d.policy)
    (has : d.jobs.any ToIsabelle.Basic.structuralJob) :
    Basic.Op.structural.Realized d.world.frame := by
  obtain ⟨s,l,x,a,ty,job,scope⟩ := ToIsabelle.Basic.structural_job has
  refine (Basic.installed d.development ?_ job).2.2
  intro w v site
  rcases gov site with base | ⟨lib, _, law⟩
  · rw [d.target_eq]
    exact p.governsStructural scope w v base
  · exfalso
    apply outside _ law
    intro op eq
    rw [Scope.key, scope] at eq
    exact (separate op).2 (Option.some.inj (congrArg List.head? eq.symm))

theorem sized {p : Standard.Prepared t} {ss} (d : Spine t ss) (gov : SpecPolicy p d.policy)
    (hd : d.types = p.types) {o : Word.SizeOp}
    (has : d.jobs.any (Word.Agreement.declares t (.sized o))) :
    (Word.Symbol.sized o).Realized p.backend (Standard.wordProfile p.size) p.types d.world.frame := by
  rcases d with ⟨pol, D, a, b, c, dev⟩
  change D = _ at hd
  subst D
  obtain ⟨j, atJob, found⟩ := List.any_eq_true.mp has
  unfold Word.Agreement.declares at found
  split at found
  · obtain ⟨rfl, key⟩ := of_decide_eq_true found
    refine (p.wordIn dev.development atJob key ?_).2
    intro w v site
    rcases gov site with base | ⟨lib, _, law⟩
    · exact base
    · exfalso
      apply outside _ law
      intro op eq
      unfold Word.find? at key
      have hit := List.find?_some key
      have kk := eq_of_beq (Bool.and_eq_true_iff.mp hit).2
      have owner := congrArg List.head? (eq.symm.trans kk.symm)
      exact (separate op).1 (Option.some.inj owner)
  · cases found

private theorem sizedValue {p : Standard.Prepared t} {w : World} {o : Word.SizeOp}
    (valid : (Word.Symbol.sized o).Realized p.backend (Standard.wordProfile p.size) p.types w.frame)
    {c : w.frag.Const o.qualified.lower} (lookup : w.lookup o.key = some ⟨_,c⟩) :
    HEq (w.runtime _ c) (o.meaning (Standard.wordProfile p.size) p.types) := by
  obtain ⟨hd,x,seen,law⟩ := valid
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (lookup.symm.trans seen))).2
  have same {D : TypeModel} (e : w.types = D) : HEq (w.runtime _ c) (w.runtimeAt e _ c) := by cases e; rfl
  exact (same hd).trans (heq_of_eq (funext law))

private theorem sizeMeaning {D E : TypeModel} {P Q : Word.Profile}
    (d : D = E) (s : P = Q) (o : Word.SizeOp) : HEq (o.meaning P D) (o.meaning Q E) := by
  cases d; cases s; rfl

theorem sizePair
    (hg : SpecPolicy p h.policy) (ig : SpecPolicy q i.policy)
    (ht : h.types = p.types) (it : i.types = q.types) (types : p.types = q.types) (size : p.size = q.size)
    {o : Word.SizeOp} (a : h.jobs.any (Word.Agreement.declares .hol (.sized o)))
    (b : i.jobs.any (Word.Agreement.declares .isabelle (.sized o)))
    {x : h.world.frag.Const o.qualified.lower} {y : i.world.frag.Const o.qualified.lower}
    (hx : h.world.lookup o.key = some ⟨_,x⟩) (hy : i.world.lookup o.key = some ⟨_,y⟩) :
    HEq (h.world.runtime _ x) (i.world.runtime _ y) :=
  (sizedValue (sized h hg ht a) hx).trans
    ((sizeMeaning types (congrArg Standard.wordProfile size) o).trans (sizedValue (sized i ig it b) hy).symm)

end Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
