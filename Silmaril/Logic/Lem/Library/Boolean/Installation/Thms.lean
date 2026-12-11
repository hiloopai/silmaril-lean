module

public import Silmaril.Logic.Lem.Library.Boolean.Installation.Defs
public import Silmaril.Logic.Lem.Library.Boolean.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
import Silmaril.Proofs.Logic.Lem.Library.Boolean.Installation.Value

/-! # From original Boolean operands to one model of the linked definitions -/

public section
namespace Silmaril.Logic.Lem.Library.Boolean.Installation
open Core Elaboration Development Standard.Denotation CrossTarget.Scheduled

variable {w v : World} {ns : Namespace} {x y : String} {o : Op} {e : Surface.ExprNode}

section
attribute [local instance] TypeModel.unit

/-- A real first match gives exactly this result. Missing rows cannot
succeed by having the same result as the compiler's default. -/
theorem Table.first_iff {rows} (a : Table o rows) (u v z : Bool) :
    (∃ i, Pattern.First (l := []) Fin.elim0 (fun j => j.elim0)
      ((o.argument u v).value patternModel Fin.elim0) a.clauses i z) ↔ z = o.result u v :=
  (Pattern.compile_iff (l := []) resolver.data Fin.elim0 (fun j => j.elim0)
    (o.argument u v) (.bool false)).symm.trans
      ⟨fun h => Option.some.inj (h.symm.trans (a.hits u v)), fun h => h ▸ a.hits u v⟩

end

theorem allInputs (D : TypeModel) (δ : TyEnv 0) (ρ : @Env _ _ D δ (ctx (locals x y o))) :
    ∃ l r, inputs D δ x y l r o = ρ := Proofs.allInputs D δ ρ

theorem Operand.correct (u : Operand w ns x y o e) (N : Interpretation w.frag)
    (h : u.Inputs N) : u.Correct N := Proofs.original u N h

variable {t : Surface.Target} {xs : List (Site v)}

open Standard.VerifiedTargets in
/-- Local input law. The saved body uses data operations only. For the
written xor operand, use the lexical inputs or discharge them jointly. -/
theorem Binding.restored {f : Extension w v} {s d p} (a : Binding t f s d p)
    (I : Interpretation (Imports f)) (data : HasData v (restore f I)) :
    Exported v (restore f I) a.op ∧
      (a.operand.Inputs ((restore f I).reduct f.hom) → a.operand.Correct ((restore f I).reduct f.hom)) :=
  ⟨Proofs.restored a I data, a.operand.correct _⟩

/-- The same choice of plan and tree works in the candidate model. -/
@[expose] def meaning (t : Surface.Target) : Whole.Meaning (contract t) :=
  fun {_ v f s d p} i N => ∃ a : Binding t f s d p, a.installation = i ∧
    (HasData v N → Exported v N a.op) ∧ (a.operand.Inputs (N.reduct f.hom) → a.operand.Correct (N.reduct f.hom))

theorem inputLaw {f : Extension w v} {s d p} (P : InstallPolicy)
    {i : Reconstruction.Whole.Installation (contract t) f s d p} (h : law t i) :
    Whole.inputLaw P (meaning t) i := by
  obtain ⟨a, rfl⟩ := h
  exact fun I _ => ⟨a, rfl, fun hd => (a.restored I hd).1, a.operand.correct _⟩

/-- A sufficient check on the scheduled sites. Unrelated jobs are
outside this six-operation contract. -/
theorem complete (h : checked t xs = ops) : Complete t xs :=
  fun o => Proofs.present (h.symm ▸ o.mem_ops)

variable {reg : Registry} {fs : List Surface.File} (b : Build t reg w fs) {z : Site b.world}

/-- No requirement on the unnamed Boolean basis, or on the rest of the
installation policy. An actual definition determines its export. -/
theorem linked (mem : z ∈ sites b.files) (a : Binding t z.install.extension z.scope z.decl z.pub)
    (P : InstallPolicy) (C : Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (follow P b.files.extension C).admitted) (data : HasData b.world N) :
    Exported b.world N a.op := Proofs.linked b mem a P C h data

/-- The same model realizes every export and original operand. The
earlier negation and equivalence sites supply xor's lexical inputs. -/
theorem joint (c : Complete t (sites b.files))
    (P : InstallPolicy) (C : Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (follow P b.files.extension C).admitted) (data : HasData b.world N) :
    Justified t (sites b.files) N := Proofs.joint b c P C h data

theorem designated {r D} (b : DevelopmentWith r D fs) (c : Complete r.target (sites b.files)) :
    Justified r.target (sites b.files) (runtime b.world) := Proofs.designated b c

universe u v

open Development.Target in
/-- Compiled defining equations and the data law in the reduct suffice.
No target assertion, source claim or foreign printer law is assumed. -/
theorem target {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    {g : Silmaril.Inst.Comorphism Core.institution B} (E : EquationCompiler g)
    (c : Complete t (sites b.files)) (X : B.Mod (g.sig b.world.frag)) (eqs : E.Solves b.files.extension X)
    (data : HasData b.world (g.mod _ X)) :
    Justified t (sites b.files) (g.mod _ X) := Proofs.target b E c X eqs data

/-- Compare any actual original operand directly with the exported
function, through the site's own suffix. -/
theorem Justified.value {N : Interpretation v.frag} (h : Justified t xs N) {z : Site v} (mem : z ∈ xs)
    (a : Binding t z.install.extension z.scope z.decl z.pub) :
    letI := N.types
    ∃ c, v.lookup a.op.key = some ⟨⟨0, a.op.ty⟩, c⟩ ∧ ∀ (δ : TyEnv 0) l r,
      a.operand.tree.denote (ps := []) (N.reduct z.through.hom).terms δ (interpret N.types δ)
        (inputs N.types δ a.x a.y l r a.op) = atInputs N.types δ l r a.op (N.terms _ c δ) := by
  obtain ⟨c, hit, eq⟩ := h.1 a.op
  refine ⟨c, hit, fun δ l r => (h.2 z mem a δ l r).trans ?_⟩
  rw [eq]; cases a.op <;> rfl

end Silmaril.Logic.Lem.Library.Boolean.Installation
