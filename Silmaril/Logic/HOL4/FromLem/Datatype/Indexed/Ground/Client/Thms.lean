module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Defs
public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Client
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client

/-! # From paired clients to independently interpreted HOL4 names -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client

open Lem Lem.Datatype.Indexed.Ground.Client
open Lem.Standard.VerifiedTargets.Emitted (Equation)

section Paired

variable {D J : Core.TypeModel} {G H : Core.Fragment} {M : @Core.Model D G} {N : @Core.Model J H}
  {m} {Γ : Context D J m} {a : Types D J}

theorem holds_iff (V W : Family.Supply) (p : Program M N Γ .bool) :
    Family.family.holds ⟨J, N⟩ (Family.sentence W p.target) ↔
      Family.family.holds ⟨D, M⟩ (Family.sentence V p.source) := by
  rw [Family.sat_iff, Family.sat_iff, p.holds_iff]

/-- This comparison includes function-valued results and open
contexts. Neither side needs an equality dictionary. -/
theorem equation_iff (V W : Family.Vocabulary 0) (x y : Program M N Γ a) :
    Family.family.holds ⟨J, N⟩ (Basic.comparison W x.dst y.dst) ↔
      Family.family.holds ⟨D, M⟩ (Basic.comparison V x.src y.src) := by
  rw [Basic.comparison_iff, Basic.comparison_iff]
  refine forall_congr' fun δ => ?_
  cases Subsingleton.elim δ Fin.elim0; exact Γ.env.forall_congr (x.equation y)

end Paired

/-- Replace a paired closed body by two actual linked globals, in any
larger context. This lemma also works for a specialized polymorphic
instance. The certificates can come from `matches?` on each side. -/
def rebind {w v : Elaboration.World} (r : Core.Ref w.frag 0) (s : Core.Ref v.frag 0)
    {e : @Core.Val _ v.types Fin.elim0 s.type ≃ @Core.Val _ w.types Fin.elim0 r.type}
    (p : Program w.runtime v.runtime .empty ⟨r.type, s.type, e⟩)
    (hr : Defines w r p.src) (hs : Defines v s p.dst)
    {m} (Γ : Context w.types v.types m) : Program w.runtime v.runtime Γ ⟨r.type, s.type, e⟩ :=
  ⟨.global r, .global s, fun _ => by
    have h := p.commutes (fun i => i.elim0)
    rw [show Context.empty.env (fun i => i.elim0) = (fun i => i.elim0) from funext fun i => i.elim0] at h
    exact (congrArg e hs.symm).trans (h.trans hr)⟩

variable {O : TypeOps} {B : Library O} {S : Signature O} {F : Core.Fragment}
  {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {L : Link B F S} {f : Core.Hom F d.development.world.frag}
  {K : KernelModel O} (std : @FromLem.Standard O d.development.world.types B K.families)

include std in
/-- Reuse the common ordered dependency checker, including its
backwards slicing and converse. Every row refers to the same model. -/
def Row.step (u : Row d L f) : Equation (Required d L f K) where
  lhs := u.ref
  uses := Lem.ToHOL.refs u.rhs
  holds := (kernelRoom O).Sat (.mk K) u.equation.lower
  local_iff := by exact Proofs.row_iff std u

section Branches

variable {r : Core.Ref F 0} {ps : List (Probe r)}

include std in
/-- In one independent sorted model, the branch equations hold exactly
when the declared instance agrees. Only the *tests* and their expected
results require earlier agreement. -/
theorem Probe.agrees_iff (ok : letI := d.development.world.types; Probe.Determines (d.development.world.runtime.reduct f) ps)
    (uses : ∀ z ∈ ps.flatMap Probe.uses, Required d L f K z) :
    (∀ p ∈ ps, (kernelRoom O).Sat (.mk K) (p.branch.hol4 L.globals).lower) ↔ Required d L f K r :=
  Proofs.probes_iff std ok uses

include std in
/-- A branch family and checked definitions can share one dependency
schedule. Uses of the client inside a test count as dependencies. -/
def Probe.step (ok : letI := d.development.world.types; Probe.Determines (d.development.world.runtime.reduct f) ps) :
    Equation (Required d L f K) where
  lhs := r
  uses := ps.flatMap Probe.uses
  holds := ∀ p ∈ ps, (kernelRoom O).Sat (.mk K) (p.branch.hol4 L.globals).lower
  local_iff := by exact Probe.agrees_iff std ok

end Branches

include std in
/-- Read a monomorphic name after discharging its instance. The two
lookups can come from a qualified binding and a saved-body
certificate. Its symbol need not have definitionally equal type
argument vectors to the reference in the dependency schedule. -/
theorem lookup_iff {a : Core.Ty 0} {c : d.development.world.frag.Const ⟨0, a⟩} {r : Core.Ref F 0}
    {k : Elaboration.Key} (name : d.development.world.lookup k = some ⟨r.scheme, f _ r.sym⟩)
    (saved : d.development.world.lookup k = some ⟨_, c⟩) :
    HEq ((L.globals [] r).closed (K.restrict S)) (d.development.world.runtime _ c Fin.elim0) ↔ Required d L f K r :=
  Proofs.lookup_iff std name saved

include std in
theorem lookup_value {a : Core.Ty 0} {c : d.development.world.frag.Const ⟨0, a⟩} {r : Core.Ref F 0}
    {k : Elaboration.Key} (name : d.development.world.lookup k = some ⟨r.scheme, f _ r.sym⟩)
    (saved : d.development.world.lookup k = some ⟨_, c⟩) (ok : Required d L f K r) :
    HEq ((L.globals [] r).closed (K.restrict S)) (d.development.world.runtime _ c Fin.elim0) :=
  (lookup_iff std name saved).mpr ok

section Declaration

variable {w : Elaboration.World} (u : Row d L f) (r : Core.Ref w.frag 0)
    {e : @Core.Val _ d.development.world.types Fin.elim0 u.ref.type ≃ @Core.Val _ w.types Fin.elim0 r.type}
    (body : Program w.runtime d.development.world.runtime .empty ⟨r.type, u.ref.type, e⟩)
    {k : Elaboration.Key} (src : (matches? w r k body.src).isSome) (dst : u.rhs.map f = body.dst)

/-- Build a composable pair of *calls* from a pair of bodies.
No equation about the implementations of these two names is an input. -/
def Row.rebound {m} (Γ : Context w.types d.development.world.types m) :
    Program w.runtime d.development.world.runtime Γ ⟨r.type, u.ref.type, e⟩ :=
  rebind r (u.ref.map f) body ((matches? w r k body.src).get src).down
    (dst ▸ ((matches? _ (u.ref.map f) u.key (u.rhs.map f)).get u.checked).down) Γ

include std body src dst in
/-- A checked defining equation characterizes the original instance
at the qualified name. Other type instances may be interpreted differently. -/
theorem Row.rebound_iff (uses : ∀ z ∈ Lem.ToHOL.refs u.rhs, Required d L f K z) :
    (kernelRoom O).Sat (.mk K) u.equation.lower ↔
      HEq ((L.globals [] u.ref).closed (K.restrict S)) (e.symm (@Core.Ref.eval _ w.types _ w.runtime Fin.elim0 r)) := by
  have h := heq_of_eq (e.eq_symm_apply.mpr ((u.rebound r body src dst .empty).commutes (fun i => i.elim0)))
  let _ := d.development.world.types
  exact ((Proofs.row_iff std u uses).trans
    (Lem.Standard.VerifiedTargets.Emitted.named_global_iff L _ _ std u.ref).symm).trans
    ⟨fun x => x.trans h, fun x => x.trans h.symm⟩

include std body src dst in
/-- The independently interpreted, qualified target constant itself
has the original value in the new coordinates. The RHS occurrences can
be discharged from earlier rows. -/
theorem Row.rebound_value (uses : ∀ z ∈ Lem.ToHOL.refs u.rhs, Required d L f K z)
    (law : (kernelRoom O).Sat (.mk K) u.equation.lower) :
    HEq ((L.globals [] u.ref).closed (K.restrict S)) (e.symm (@Core.Ref.eval _ w.types _ w.runtime Fin.elim0 r)) :=
  (Row.rebound_iff std u r body src dst uses).mp law

end Declaration

variable {initial goal : List (Core.Ref F 0)} {eq : F.SymbolEq} {rows : List (Row d L f)}

/-- For certified rows, the sorted equations are necessary and
sufficient for agreement on the declared and requested instances. -/
theorem equations_iff (h : Equation.check eq initial (rows.map (Row.step std)) goal)
    (base : ∀ r ∈ initial, Required d L f K r) :
    (∀ u ∈ rows, (kernelRoom O).Sat (.mk K) u.equation.lower) ↔
      (∀ u ∈ rows, Required d L f K u.ref) ∧ ∀ r ∈ goal, Required d L f K r := by
  simpa only [List.forall_mem_map, Row.step] using Equation.holds_iff h base

/-- When every checked declaration is requested, the equations
characterize agreement on exactly the requested instances. -/
theorem declarations_iff (h : Equation.check eq initial (rows.map (Row.step std)) goal)
    (base : ∀ r ∈ initial, Required d L f K r) (cover : rows.map Row.ref ⊆ goal) :
    (∀ u ∈ rows, (kernelRoom O).Sat (.mk K) u.equation.lower) ↔ ∀ r ∈ goal, Required d L f K r :=
  (equations_iff std h base).trans
    ⟨And.right, fun all => ⟨fun u hu => all _ (cover (List.mem_map.mpr ⟨u, hu, rfl⟩)), all⟩⟩

/-- A single interpretation satisfies the equations for every checked
row of an injective link. This witness imposes no imported theory. -/
theorem consistent (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ K : KernelModel O, @FromLem.Standard O d.development.world.types B K.families ∧
      (∀ r, Required d L f K r) ∧ ∀ u : Row d L f, (kernelRoom O).Sat (.mk K) u.equation.lower :=
  Proofs.consistent sep inj

variable {D : Core.TypeModel} {G : Core.Fragment} {M : @Core.Model D G}
  {m} {Γ : Context D d.development.world.types m} {a : Types D d.development.world.types}

include std in
/-- Value of a qualified open operand in the independent model.
Inputs travel to the original carriers and the output travels back.
The schedule need only cover this operand. -/
theorem value (p : Program M d.development.world.runtime Γ a)
    (u : Core.Term F Γ.dst a.dst) (mapped : u.map f = p.dst)
    (ok : ∀ r ∈ Lem.ToHOL.refs u, Required d L f K r) {Δ} (v : Slots B Γ.dst Δ)
    (ρ : @Core.Env _ _ d.development.world.types Fin.elim0 Γ.dst)
    (η : Env K.families (Δ.map (Fam.subst Fin.elim0)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst Fin.elim0)).denote (K.restrict S) η) (ρ i)) :
    HEq (((translate L u v).subst Fin.elim0).denote (K.restrict S) η)
      (a.back.symm (run M p.src (Γ.env ρ))) := by
  have h := Proofs.eval_map std u ok v ρ η vars
  rw [mapped] at h
  exact h.trans (heq_of_eq (a.back.eq_symm_apply.mpr (p.commutes ρ)))

include std in
/-- A qualified specialization compared with the original sorted
judgment. Agreement is needed only on the occurrences of the two
operands. The original component still uses its induced model. -/
theorem kernel_iff (V : Family.Vocabulary 0) (x y : Program M d.development.world.runtime Γ a)
    (u v : Core.Term F Γ.dst a.dst) (left : u.map f = x.dst) (right : v.map f = y.dst)
    (uses : ∀ r ∈ Lem.ToHOL.refs u ++ Lem.ToHOL.refs v, Required d L f K r) :
    (kernelRoom O).Sat (.mk K) (comparison L u v).lower ↔
      (kernelRoom V.ops).Sat (.mk (Basic.induced V x.src y.src M Fin.elim0).toKernel)
        (Basic.compareAt V x.src y.src).lower := by
  rw [Proofs.compare_iff std u v uses, left, right, Basic.kernel_compare_iff]
  exact Γ.env.forall_congr (x.equation y)

theorem checked_iff (V : Family.Vocabulary 0) (x y : Program M d.development.world.runtime Γ a)
    (u v : Core.Term F Γ.dst a.dst) (left : u.map f = x.dst) (right : v.map f = y.dst)
    (h : Equation.check eq initial (rows.map (Row.step std)) (Lem.ToHOL.refs u ++ Lem.ToHOL.refs v))
    (base : ∀ r ∈ initial, Required d L f K r)
    (laws : ∀ z ∈ rows, (kernelRoom O).Sat (.mk K) z.equation.lower) :
    (kernelRoom O).Sat (.mk K) (comparison L u v).lower ↔
      (kernelRoom V.ops).Sat (.mk (Basic.induced V x.src y.src M Fin.elim0).toKernel)
        (Basic.compareAt V x.src y.src).lower :=
  kernel_iff std V x y u v left right ((equations_iff std h base).mp laws).2

/-- Reuse the same kernel constants in a published constructor or
client room, even when its visible signature omits the RHS imports. -/
theorem agrees_iff {T : Signature O} {p : Mapping.Plan} {rs : List (Core.Ref F 0)}
    (tab : List.Forall₂ (Binds d L f T) rs p.val) :
    let w := d.development.world
    letI := w.types
    Agrees (Mapping.link p w B T) (w.runtime.reduct (Mapping.forget p w B T)) (K.restrict T) ↔
      ∀ r ∈ rs, Required d L f K r :=
  Proofs.agrees_iff tab

/-- One model of a published group, its visible ground clients, and
every checked equation in the larger signature. -/
theorem published {k thy old p T} (q : Generated.Published d k B thy old p T) (client : Mapping.Plan)
    (sep : B.Separated) (inj : Function.Injective L.name) {ctors obs : List (Core.Ref F 0)}
    (hc : List.Forall₂ (Binds d L f q.intro.target) ctors p.val)
    (ho : List.Forall₂ (Binds d L f T) obs client.val) :
    ∃ K : KernelModel O, q.Joint client (K.restrict q.intro.target) ∧
      (∀ r, Required d L f K r) ∧ ∀ u : Row d L f, (kernelRoom O).Sat (.mk K) u.equation.lower := by
  obtain ⟨K, st, all, laws⟩ := consistent (d := d) (f := f) sep inj
  have a := (agrees_iff (K := K) hc).mpr (fun r _ => all r)
  exact ⟨K, ⟨st, q.intro.implements q.exported q.lengthFree _ a, (agrees_iff ho).mpr (fun r _ => all r)⟩, all, laws⟩

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client
