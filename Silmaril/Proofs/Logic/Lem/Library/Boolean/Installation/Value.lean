module

public import Silmaril.Logic.Lem.Library.Boolean.Installation.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms

namespace Silmaril.Logic.Lem.Library.Boolean.Installation.Proofs
open Core Elaboration Development Standard.Denotation CrossTarget.Scheduled
open Adapter (Symbol)

variable {w v : World} {ns : Namespace} {x y : String} {o : Op} {e : Surface.ExprNode}

public theorem original (u : Operand w ns x y o e) (N : Interpretation w.frag)
    (h : u.Inputs N) : u.Correct N := by
  let _ := N.types
  intro δ l r
  cases u with
  | @table _ u _ _ i a =>
    obtain ⟨l₀, rhs⟩ := u
    cases i with
    | one =>
      change (run .neg a.clauses l false).getD false = _
      rw [a.hits]; rfl
    | two =>
      change (run _ a.clauses l r).getD false = _
      rw [a.hits]; rfl
  | xor f g _ _ =>
    change N.terms _ f.sym _ (N.terms _ g.sym _ l r) = _
    rw [h.1, h.2]
    cases l <;> cases r <;> rfl

private theorem savedValue (D : TypeModel) (o : Op) :
    letI := D
    (Symbol.booleanBody o).value Data.model = model _ (.op o) := by
  let _ := D
  cases o with
  | neg => exact funext (Symbol.booleanBody_eval .neg TypeModel.unit)
  | bin b => exact funext (Symbol.booleanBody_eval (.bin b) TypeModel.unit)

private theorem forCut {a z : World} {all : Extension a z} {pre : Extension a w}
    {post : Extension v z} {f : Extension w v}
    (defn : Numbers.Installation.Defines o.key ((Symbol.booleanBody o).map w.data) f)
    (cut : Cut all pre (f.comp post)) (P : InstallPolicy) (C : Contract a.frag)
    {N : Interpretation z.frag} (h : N ∈ (follow P all C).admitted) (data : HasData z N) :
    Exported z N o := by
  let _ := N.types
  cases defn with
  | add fresh =>
    refine ⟨post.hom _ (.inr .fresh), post.lookup (ite_eq_left rfl), ?_⟩
    have agree := (data_iff ((Extension.add w o.key _ ((Symbol.booleanBody o).map w.data) fresh).comp post) N).mpr data
    refine (cut.defined P C h).trans (Eq.trans ?_ (savedValue N.types o))
    funext δ
    exact (Term.eval_map _ _ δ (Symbol.booleanBody o) _).trans
      (congrArg (fun M => (Symbol.booleanBody o).value M δ) agree)

private theorem reference {p ls} (a : Reference w ns ls p o) (f : Extension w v)
    {N : Interpretation v.frag} (h : Exported v N o) :
    (N.reduct f.hom).terms _ a.sym = @model N.types _ (.op o) := by
  obtain ⟨c, hit, value⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (hit.symm.trans (f.lookup a.found)))).2
  exact value

private theorem dependencies (u : Operand w ns x y o e) (f : Extension w v)
    {N : Interpretation v.frag} (neg : Exported v N .neg) (equiv : Exported v N (.bin .equiv)) :
    u.Inputs (N.reduct f.hom) := by
  cases u with
  | table => trivial
  | xor a b _ _ => exact ⟨reference a f neg, reference b f equiv⟩

variable {t : Surface.Target} {reg : Registry} {fs : List Surface.File}
  (b : Build t reg w fs) {z : Site b.world}

public theorem linked (mem : z ∈ sites b.files) (a : Binding t z.install.extension z.scope z.decl z.pub)
    (P : InstallPolicy) (C : Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (follow P b.files.extension C).admitted) (data : HasData b.world N) :
    Exported b.world N a.op := by
  obtain ⟨_, cut⟩ := site_cut b mem
  exact forCut a.defines cut P C h data

public theorem joint (c : Complete t (sites b.files))
    (P : InstallPolicy) (C : Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (follow P b.files.extension C).admitted) (data : HasData b.world N) :
    Justified t (sites b.files) N := by
  have all (o : Op) : Exported b.world N o := by
    obtain ⟨z, mem, a, rfl⟩ := c o
    exact linked b mem a P C h data
  exact ⟨all, fun z _ a => original a.operand _ (dependencies a.operand z.through (all _) (all _))⟩

public theorem present {xs : List (Site v)} (h : o ∈ checked t xs) : Present t xs o := by
  obtain ⟨z, hz, ok⟩ := List.mem_filterMap.mp h
  obtain ⟨a, _, ho⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨z, hz, a, ho⟩

open Standard.VerifiedTargets in
public theorem restored {f : Extension w v} {s d p} (a : Binding t f s d p)
    (I : Interpretation (Imports f)) (data : HasData v (restore f I)) :
    Exported v (restore f I) a.op :=
  forCut a.defines (pre := .id _) (post := .id _) ⟨rfl, fun _ _ => rfl⟩ _ _ (restore_free f I).1 data

public theorem designated {r D} (b : DevelopmentWith r D fs) (c : Complete r.target (sites b.files)) :
    Justified r.target (sites b.files) (runtime b.world) := by
  refine joint b c pinned (fixed _) ((runtime_admitted _ _).mpr ⟨rfl, fun _ h => h.elim⟩) ?_
  apply (data_iff b.files.extension _).mp
  rw [runtime_reduct]; rfl

universe u v

open Development.Target Standard.VerifiedTargets in
public theorem target {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    {g : Silmaril.Inst.Comorphism Core.institution B} (E : EquationCompiler g)
    (c : Complete t (sites b.files)) (X : B.Mod (g.sig b.world.frag)) (eqs : E.Solves b.files.extension X)
    (data : HasData b.world (g.mod _ X)) :
    Justified t (sites b.files) (g.mod _ X) := by
  let ext := b.files.extension
  have h := (restore_free ext ((g.mod _ X).reduct (includeImports ext))).1
  rw [(E.solves_iff ext X).mp eqs] at h
  exact joint b c _ _ h data

public theorem allInputs (D : TypeModel) (δ : TyEnv 0) (ρ : @Env _ _ D δ (ctx (locals x y o))) :
    ∃ l r, inputs D δ x y l r o = ρ := by
  cases o with
  | neg =>
    change Fin 1 → Bool at ρ
    exact ⟨ρ 0, false, funext (Fin.cases rfl (fun i => i.elim0))⟩
  | bin _ =>
    change Fin 2 → Bool at ρ
    exact ⟨ρ 1, ρ 0, funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))⟩

end Silmaril.Logic.Lem.Library.Boolean.Installation.Proofs
