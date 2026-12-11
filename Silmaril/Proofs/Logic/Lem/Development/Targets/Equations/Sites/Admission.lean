module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Sites.Defs
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Recursive

namespace Silmaril.Logic.Lem.Development.Target.Proofs
open Core
open Elaboration (World Primitives Extension Key)
open Standard.Denotation (Cut HasData RHS arguments atScheme)
open Standard.VerifiedTargets (includeImports)
open CrossTarget.Scheduled (Origin Original)
open Silmaril.Inst (Comorphism)

universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
  (E : EquationCompiler c) (cover : c.ModelExpansive)
  {w u z : World} (P : InstallPolicy) (C : Contract w.frag)
  {e : Extension w z} {pre : Extension w u} {p : Primitives u} {enabled : u.rules.isSome}
  {post : Extension (u.install p) z} (cut : Cut e pre ((Extension.install u p enabled).comp post))

include cover in
private theorem all_reducts (R : Interpretation z.frag → Prop) :
    (∀ X : B.Mod (c.sig z.frag), E.Solves e X →
      permitted P e C ((c.mod _ X).reduct (includeImports e)) → R (c.mod _ X)) ↔
    ∀ N ∈ (follow P e C).admitted, R N := by
  constructor
  · intro h N adm
    obtain ⟨X, rfl⟩ := cover _ N
    obtain ⟨hs, hi⟩ := (E.admitted_iff P e C X).mp adm
    exact h X hs hi
  · exact fun h X hs hi => h _ ((E.admitted_iff P e C X).mpr ⟨hs, hi⟩)

include cover in
public theorem site_iff {rest : Extension u z} (h : Cut e pre rest)
    (R : Interpretation u.frag → Prop) :
    (∀ X : B.Mod (c.sig z.frag), E.Solves e X →
      permitted P e C ((c.mod _ X).reduct (includeImports e)) → R ((c.mod _ X).reduct rest.hom)) ↔
      ∀ M ∈ (reachable P rest (follow P pre C)).admitted, R M := by
  refine (all_reducts E cover P C (fun N => R (N.reduct rest.hom))).trans ?_
  rw [admitted_reachable, ← h.contract P C]
  exact ⟨fun ok _ ⟨N, adm, eq⟩ => eq ▸ ok N adm, fun ok N adm => ok _ ⟨N, adm, rfl⟩⟩

include cover cut in
public theorem primitive_iff (R : PrimitiveRelation u.frag p.frag) :
    (∀ X : B.Mod (c.sig z.frag), E.Solves e X →
      permitted P e C ((c.mod _ X).reduct (includeImports e)) →
      R ((c.mod _ X).reduct (Hom.left.comp post.hom)) ((c.mod _ X).reduct (Hom.right.comp post.hom)).terms) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P p).admitted →
      join M a ∈ canExtend P post Set.univ → R M a :=
  (all_reducts E cover P C _).trans (cut.primitive_iff P C R)

include cover cut in
public theorem primitive_equation_iff {n l} {Γ : Ctx n l} {A} (x y : Term (u.install p).frag Γ A) :
    (∀ X : B.Mod (c.sig z.frag), E.Solves e X →
      permitted P e C ((c.mod _ X).reduct (includeImports e)) →
      (B.I.obj (c.sig z.frag)).Sat X (E.emit (x.map post.hom) (y.map post.hom))) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P p).admitted →
      join M a ∈ canExtend P post Set.univ →
      letI := M.types
      ∀ δ ρ, x.eval (join M a).terms δ ρ = y.eval (join M a).terms δ ρ := by
  let R : PrimitiveRelation u.frag p.frag := fun M a =>
    letI := M.types
    ∀ δ ρ, x.eval (join M a).terms δ ρ = y.eval (join M a).terms δ ρ
  refine Iff.trans ?_ (primitive_iff E cover P C cut R)
  refine forall_congr' fun X => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  let N := (c.mod z.frag X).reduct post.hom
  rw [E.sat, Lem.ToHOL.equation_map]
  refine (Lem.ToHOL.family.plain.sat_map post.hom _ _).trans ?_
  refine Iff.trans ?_ (Lem.ToHOL.equation_holds_iff (join (N.reduct Hom.left) (N.reduct Hom.right).terms) x y)
  exact iff_of_eq (congrArg (fun I => Lem.ToHOL.family.holds I (Lem.ToHOL.equation x y)) (join_reduct N).symm)

public theorem basis_iff (M : Interpretation w.frag) :
    letI := M.types
    (M.reduct (Compilation.basis w)).terms = Recursion.builtinModel ↔
      HasData w M ∧ M.terms.reduct w.lists = Lists.model := by
  let _ := M.types
  constructor
  · intro h; exact ⟨congrArg (Model.reduct Hom.left) h, congrArg (Model.reduct Hom.right) h⟩
  · rintro ⟨hd, hl⟩
    funext s c
    cases c with
    | inl x => exact congrFun (congrFun hd s) x
    | inr x => exact congrFun (congrFun hl s) x

public theorem clauses_iff {n k} {S : Recursion.Signature n k} {F G}
    (g : Recursion.Group F S) (f : Hom (F.sum S.fragment) G) (lib : Hom Recursion.builtins G)
    (X : B.Mod (c.sig G)) (std : ((c.mod G X).reduct lib).terms = @Recursion.builtinModel (c.mod G X).types) :
    (∀ row ∈ Compilation.clausesInto E.emit g f lib, (B.I.obj (c.sig G)).Sat X row.2) ↔
      g.Valid ((c.mod G X).reduct f).terms := by
  let M := c.mod G X
  let _ := M.types
  let j := Compilation.clauseMap f lib
  have red : M.reduct j = join (M.reduct f) Recursion.builtinModel :=
    (join_reduct (M.reduct j)).symm.trans (congrArg (join (M.reduct f)) std)
  refine Iff.trans ?_ (Lem.ToHOL.Recursive.equations_iff g (M.reduct f).terms)
  have one {l} {Γ : Ctx n l} {a} (x y : Term (Recursion.target F S) Γ a) :
      (B.I.obj (c.sig G)).Sat X (E.emit (x.map j) (y.map j)) ↔
        Lem.ToHOL.family.holds (join (M.reduct f) Recursion.builtinModel) (Lem.ToHOL.equation x y) := by
    rw [E.sat, Lem.ToHOL.equation_map, ← red]
    exact Lem.ToHOL.family.plain.sat_map j _ _
  constructor
  · rintro h _ ⟨i, r, mem, rfl⟩
    apply (one _ _).mp
    exact h _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem mem⟩)
  · intro h row mem
    obtain ⟨i, _, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact (one _ _).mpr (h _ ⟨i, r, hr, rfl⟩)

include cover in
public theorem recursive_iff {ns bs ps} (q : Recursion.Source.Accepted u ns bs ps)
    {post : Extension q.world z} (cut : Cut e pre ((Extension.install u q.primitives enabled).comp post))
    (basis : ∀ M ∈ C.admitted, HasData w M ∧ (M.reduct w.lists).terms = @Lists.model M.types) :
    (∀ X : B.Mod (c.sig z.frag), E.Solves e X →
      permitted P e C ((c.mod _ X).reduct (includeImports e)) →
      ∀ row ∈ Compilation.clausesInto E.emit q.group post.hom ((Compilation.basis w).comp e.hom),
        (B.I.obj (c.sig z.frag)).Sat X row.2) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P q.primitives).admitted →
      join M a ∈ canExtend P post Set.univ →
      (letI := M.types; a = q.header.sig.model (q.eval M.terms)) := by
  refine Iff.trans ?_ ((all_reducts E cover P C _).trans (cut.recursive_iff q P C))
  refine forall_congr' fun X => imp_congr_right fun hs => imp_congr_right fun hi => ?_
  have old : (c.mod _ X).reduct e.hom ∈ C.admitted := by
    rw [← inclusion_hom P e C]
    exact ((inclusion P e C).reduct ⟨_, (E.admitted_iff P e C X).mpr ⟨hs, hi⟩⟩).property
  exact clauses_iff E q.group post.hom _ X ((basis_iff ((c.mod z.frag X).reduct e.hom)).mpr (basis _ old))

public theorem runtime_clauses {t reg fs ns bs ps} (b : Elaboration.Build t reg w fs)
    (hw : w.rules.isSome) (q : Recursion.Source.Accepted u ns bs ps) (post : Extension q.world b.world)
    (X : B.Mod (c.sig b.world.frag)) (hs : E.Solves b.files.extension X)
    (hi : (c.mod _ X).reduct (includeImports b.files.extension) =
      (runtime b.world).reduct (includeImports b.files.extension)) :
    ∀ row ∈ Compilation.clausesInto E.emit q.group post.hom ((Compilation.basis w).comp b.files.extension.hom),
      (B.I.obj (c.sig b.world.frag)).Sat X row.2 := by
  have eq := (E.runtime_iff b X).mpr ⟨hs, hi⟩
  have std := (basis_iff (runtime w)).mpr ⟨w.dataLaw hw, w.listsLaw hw⟩
  rw [← runtime_reduct b.files.extension, ← eq] at std
  apply (clauses_iff E q.group post.hom _ X std).mpr
  erw [eq, runtime_reduct post]
  exact q.runtime_valid

variable {t : Surface.Target} {ss : Elaboration.Sources} {d : CrossTarget.Spine t ss}
  {k : Key} {a : Origin d k}

include cover in
public theorem qualified_expansion_iff (d : CrossTarget.Spine t ss)
    (C : Contract (World.start d.policy d.types).frag) (M : (Signature.mk _ C).Model)
    (data : HasData (World.start d.policy d.types) M.val) :
    let e := d.development.files.extension
    M.val ∈ canExtend P e Set.univ ↔
      ∃ X : B.Mod (c.sig d.world.frag), E.Solves e X ∧
        permitted P e C ((c.mod _ X).reduct (includeImports e)) ∧
        (c.mod _ X).reduct e.hom = M.val ∧
        ∀ k (a : Origin d k) (o : Original a), ∃ r : RHS o.source o.body.mixed, r.Agrees (c.mod _ X) := by
  intro e
  refine (Standard.Denotation.expand d P C M data).trans ?_
  constructor
  · rintro ⟨⟨N, adm⟩, old, calls⟩
    obtain ⟨X, rfl⟩ := cover _ N
    obtain ⟨hs, hi⟩ := (E.admitted_iff P e C X).mp adm
    exact ⟨X, hs, hi, old, calls⟩
  · rintro ⟨X, hs, hi, old, calls⟩
    exact ⟨⟨_, (E.admitted_iff P e C X).mpr ⟨hs, hi⟩⟩, old, calls⟩

public theorem qualified_equation_iff (o : Original a) :
    ∃ r : RHS o.source o.body.mixed,
    ∀ {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
      (E : EquationCompiler c) (P : InstallPolicy) C (X : B.Mod (c.sig d.world.frag)),
      let M := c.mod d.world.frag X
      let e := d.development.files.extension
      E.Solves e X → permitted P e C (M.reduct (includeImports e)) → HasData _ (M.reduct e.hom) →
      ∀ {n l} {Γ : Ctx n l} (σ : Fin a.q.plain.arity → Ty n)
        (ds : ∀ i, Term d.world.frag Γ (a.q.domains σ i)) (v : Term d.world.frag Γ (a.q.plain.body.subst σ)),
        letI := M.types
        (B.I.obj (c.sig d.world.frag)).Sat X (E.emit (a.q.apply a.final σ ds) v) ↔
          ∀ δ ρ, r.denotes (M.terms.reduct a.site.through.hom) (fun i => (σ i).denote δ)
            (arguments a.q σ δ (fun i => (ds i).eval M.terms δ ρ))
            (atScheme a.q.plain.body σ δ (v.eval M.terms δ ρ)) := by
  obtain ⟨r, h⟩ := Standard.Denotation.qualified o
  refine ⟨r, ?_⟩
  intro B c E P C X M e hs hi data n l Γ σ ds v
  have adm := (E.admitted_iff P e C X).mpr ⟨hs, hi⟩
  have agrees := h P C ⟨M, adm⟩ ((Standard.Denotation.data_iff e M).mp data)
  refine ((E.sat X _ v).trans (Lem.ToHOL.equation_holds_iff M _ v)).trans ?_
  exact forall_congr' fun δ => forall_congr' fun ρ => eq_comm.trans (agrees.apply σ ds δ ρ _).symm

include cover in
public theorem linked_runtime (d : CrossTarget.Spine t ss) :
    let b := d.development
    let e := b.files.extension
    let w := World.start d.policy d.types
    ∃ X : B.Mod (c.sig d.world.frag),
      E.Solves e X ∧
      (c.mod _ X).reduct (includeImports e) = (runtime d.world).reduct (includeImports e) ∧
      (∀ q ∈ b.obligations, (B.I.obj _).Sat X (c.sen _ q.sentence) ↔ q.body.sentence.holds (runtime q.origin)) ∧
      (∀ k (a : Origin d k) (o : Original a), ∃ r : RHS o.source o.body.mixed, r.Agrees (c.mod _ X)) ∧
      ∀ u ns bs {ps} (q : Recursion.Source.Accepted u ns bs ps) (post : Extension q.world d.world),
        ∀ row ∈ Compilation.clausesInto E.emit q.group post.hom ((Compilation.basis w).comp e.hom),
          (B.I.obj _).Sat X row.2 := by
  intro b e w
  obtain ⟨X, hs, hi⟩ := E.runtime_exists b cover
  have eq := (E.runtime_iff b X).mpr ⟨hs, hi⟩
  refine ⟨X, hs, hi, ?_, ?_, fun _ _ _ _ q post => runtime_clauses E b rfl q post X hs hi⟩
  · intro q _
    exact ((c.ρ.app _).sat X _).trans ((iff_of_eq (congrArg q.sentence.holds eq)).trans (obligation_origin q))
  · intro k a o
    obtain ⟨r, ok⟩ := Standard.Denotation.qualified o
    have data : HasData d.world (runtime d.world) := d.world.dataLaw (by rw [e.rules_eq]; rfl)
    exact ⟨r, (congrArg r.Agrees eq).mpr (ok pinned (fixed w) (adaptedModel b) data)⟩

end Silmaril.Logic.Lem.Development.Target.Proofs
