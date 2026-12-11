module

public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Standard
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Sites
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

/-! # Checking the definitions behind Tuple's Isabelle printer sites -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Tuple

open Core Standard.VerifiedTargets Elaboration
open Library.Basic.Op (structural)

section
variable {w : Elaboration.World} {s : Scheme} {o : Op s} {x : w.frag.Const s}

/-- The predicate law at a resolved symbol, including function spaces. -/
theorem agrees_eq {c : w.frag.Const structural.scheme} (law : structural.Realized w.frame)
    (found : w.lookup structural.key = some ⟨_, c⟩) : Op.eq.Agrees w c := by
  classical
  refine ⟨found, fun δ => funext fun a => funext fun b => Bool.eq_iff_iff.mpr ?_⟩
  exact (Basic.atSymbol law found δ a b).trans decide_eq_true_iff.symm

theorem agrees_pair (rules : w.rules.isSome) : Op.pair.Agrees w (w.data _ .pair) :=
  ⟨rfl, fun δ => congrFun (congrFun (congrFun (w.dataLaw rules) _) Data.Sym.pair) δ⟩

/-- Instantiation commutes with the scheme equation even if the arguments
are nominal, repeated or function-valued. -/
theorem Op.Agrees.instance_eq (h : o.Agrees w x) {n} (σ : Fin s.arity → Ty n) (δ : TyEnv n) :
    letI := w.types
    (Ref.mk s x σ).eval w.runtime δ = (Ref.mk (F := fragment) s o σ).eval (operations w.types) δ :=
  congrArg _ (h.2 (fun i => @Ty.denote _ w.types δ (σ i)))

end

variable {s : Scheme} {n d : Nat} {Γ : Ctx n d}

/-- The pattern adapter tests each component, then selects a row.
In these irrefutable patterns both branches return the same value. -/
def row {a : Ty n} (t : Term Data.fragment Γ a) : Term Data.fragment Γ a :=
  let both (x y : Term Data.fragment Γ .bool) := (((Data.cond .bool).app x).app y).app (.bool false)
  let test := both (.bool true) (.bool true)
  (((Data.cond a).app (both test test)).app t).app t

/-- The reference implementation and its equation in the data model. -/
abbrev BodyFor (o : Op s) :=
  {t : Body Data.fragment s // ∀ D : TypeModel, @Term.value _ D _ _ Data.model t = operations D s o}

def first : BodyFor Op.fst :=
  ⟨.lam (row ((Data.fst (.param 0) (.param 1)).app (.var 0))), fun _ => rfl⟩

def second : BodyFor Op.snd :=
  ⟨.lam (row ((Data.snd (.param 0) (.param 1)).app (.var 0))), fun _ => rfl⟩

def curry : BodyFor Op.curry :=
  ⟨.lam (.lam (.lam (.app (.var 2) (((Data.pair (.param 0) (.param 1)).app (.var 1)).app (.var 0))))),
    fun _ => rfl⟩

def uncurry : BodyFor Op.uncurry :=
  ⟨.lam (.lam (row (.app (.app (.var 1) ((Data.fst (.param 0) (.param 1)).app (.var 0)))
    ((Data.snd (.param 0) (.param 1)).app (.var 0))))), fun _ => rfl⟩

variable {ss : Sources} (p : Standard.Linked .isabelle ss)

theorem hasRules : p.development.world.rules.isSome := by
  rw [p.development.files.extension.rules_eq]; rfl

abbrev Import (w : World) (o : Op s) := {x : w.frag.Const s // o.Agrees w x}

def unfolded (c : p.development.world.frag.Const s) : Body p.development.world.frag s :=
  unfoldTerm p.development.files.extension primitivesOnly (Indreln.Binders.global c)

theorem unfold_value (c : p.development.world.frag.Const s) (δ : TyEnv s.arity) :
    letI := p.development.world.types
    (unfolded p c).value p.development.world.runtime δ = p.development.world.runtime _ c δ :=
  letI := p.development.world.types
  (unfold_eval _ (Development.adaptedModel p.development).property _ _ δ _).trans
    (eq_of_heq ((Ref.mk s c Ty.param).eval_term s.body.subst_id p.development.world.runtime δ _))

/-- Consult the existing structural catalogue in the lexical scope of
the original job. The infix override belongs to the Basic catalogue. -/
def Op.prints (o : Op s) (job : Job) : Bool := Id.run do
  let some k := o.source | return false
  let .install scope decl _ := job | return false
  if termKey? job != some k then return false
  if k == Library.Basic.Op.structural.key then
    let .directive (.termRep .isabelle .function ⟨id, []⟩ [] (.operator .default token)) := decl.val
      | return false
    return scope.path == k.dropLast && id.val == Library.Basic.Op.structural.name &&
      Library.Basic.infixToken .isabelle id.val == some token
  let some (.term key site) := Library.Structural.identify .isabelle scope decl.val | return false
  return key == k && decide (site.scheme = s)

theorem agrees_of_body (o : Op s) (t : BodyFor o) {k} (x : Shallow.Value p.development k s)
    (found : o.source = some x.key)
    (eq : let w := p.development.world
      @Term.value _ w.types _ _ w.runtime (unfolded p x.symbol) =
        @Term.value _ w.types _ _ w.runtime (t.val.map w.data)) :
    o.Agrees p.development.world x.symbol := by
  let _ := p.development.world.types
  refine ⟨by unfold Op.Resolved; rw [found]; exact x.found, fun δ => ?_⟩
  rw [← unfold_value p x.symbol, eq, Term.value, Term.eval_map, p.development.world.dataLaw (hasRules p)]
  exact congrFun (t.property _) δ

/-- Verify the entire polymorphic body by the shared beta comparison.
The evidence uses the data basis law and the linked definition history. -/
def checkBody? (o : Op s) (t : BodyFor o) : Option (Import p.development.world o) := do
  let w := p.development.world
  let k ← o.source
  guard (p.foreignSites.any o.prints)
  let x ← Shallow.value? p.development k s
  if found : o.source = some x.key then
    let eq ← Directives.Linker.compareBodiesWith w.symbolEq (unfolded p x.symbol) (t.val.map w.data)
    return ⟨x.symbol, agrees_of_body p o t x found (eq.down _ _)⟩
  else none

/-- Resolve and justify one operation. No unrelated symbol need be
available. This procedure does not run a logical primitive. -/
def check? : (o : Op s) → Option (Import p.development.world o)
  | .eq => do
      guard (p.foreignSites.any Op.eq.prints)
      let c ← Basic.structural? p
      return ⟨c.val, agrees_eq c.property.1 c.property.2⟩
  | .pair => some ⟨p.development.world.data _ .pair, agrees_pair (hasRules p)⟩
  | .fst => checkBody? p .fst first
  | .snd => checkBody? p .snd second
  | .curry => checkBody? p .curry curry
  | .uncurry => checkBody? p .uncurry uncurry

abbrev Imports (w : World) := ∀ s (o : Op s), Import w o

/-- Convenience for clients using the entire interface. -/
def imports? : Option (Imports p.development.world) := do
  let eq ← check? p .eq
  let pair ← check? p .pair
  let fst ← check? p .fst
  let snd ← check? p .snd
  let cur ← check? p .curry
  let uncur ← check? p .uncurry
  return fun s o => match s, o with
    | _, .eq => eq
    | _, .pair => pair
    | _, .fst => fst
    | _, .snd => snd
    | _, .curry => cur
    | _, .uncurry => uncur

def Imports.link {w : World} (I : Imports w) : Hom fragment w.frag :=
  fun _ o => (I _ o).val

theorem Imports.reduct {w : World} (I : Imports w) :
    @Model.reduct w.types _ _ I.link w.runtime = operations w.types :=
  funext fun _ => funext fun o => funext (I _ o).property.2

/-- All later definitions may use the same imported constants, including
partial applications and references at different type instances. -/
theorem Imports.encodes {w : World} (I : Imports w) :
    (expand (Development.runtime w)).reduct I.link = ⟨w.types, native w.types⟩ := by
  change Target.mk w.types (encodeTable (@Model.reduct w.types _ _ I.link w.runtime)) = _
  rw [I.reduct, operations, encodeTable_decodeTable]

end Silmaril.Logic.Lem.ToIsabelle.Tuple
