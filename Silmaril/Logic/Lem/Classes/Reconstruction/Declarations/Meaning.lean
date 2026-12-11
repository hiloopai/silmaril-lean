module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Reconstruction.Declarations.Language

/-! # Source equations at a class installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Indreln.Binders Lem.Reconstruction.Expression
open Elaboration (World Namespace Extension Component Rules Scope Publication Key)

variable {w v : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {n l : Nat} {Γ : Ctx n l} {a : Ty n} {u : Term w.frag Γ a} {b : Binding}

theorem Language.licensed {t D r} (inc : Component (Adapter.rules t) r D) (on : w.rules = some r)
    (hs : ctx = (Adapter.inventory (inc.readNotes on) ns).context) (L : Language w) :
    Licensed w ns (X := L.forms ctx ns ps) L.emit L.valid :=
  Proofs.licensed inc on hs L

theorem Language.realizes (L : Language w) (M : Interpretation w.frag) (h : L.Basis ns M)
    (hd : Standard.Denotation.HasData w M) (δ : TyEnv ps.length) :
    letI := M.types
    Realizes (X := L.forms ctx ns ps) M.terms δ L.emit L.valid (L.interpret M h δ) :=
  Proofs.realizes L M h hd δ

theorem Language.runtime (L : Language w) : L.Basis ns (Development.runtime w) := Proofs.runtime L

/-- Data and list operations are fixed. Other symbols, including
earlier factories, may vary subject to the chosen language’s basis. -/
def Builtins (w : World) (M : Interpretation w.frag) : Prop :=
  letI := M.types
  M.terms.reduct w.data = Data.model ∧ M.terms.reduct w.lists = Lists.model

variable {L : Language w}

/-- Project the unwrapped source body at its lexical context. The
licensed rules belong to the component in the preceding world. -/
theorem Method.lowers {t D r} (inc : Component (Adapter.rules t) r D) (on : w.rules = some r)
    (hs : ctx = (Adapter.inventory (inc.readNotes on) ns).context)
    (h : Method w ns ps ls (X := L.forms ctx ns ps) L.emit L.valid b u) :
    Elaboration.Lowers w ns ps h.operand.locals h.operand.ctx b.body.val h.operand.type
      (h.operand.tree.emit L.emit).erase :=
  h.operand.tree.lowers (L.licensed inc on hs) h.meets

/-- Interpret the very tree from which the original operand was
projected, with its annotations, formals and selected evidence. -/
noncomputable def Method.denote (h : Method w ns ps ls (X := L.forms ctx ns ps) L.emit L.valid b u)
    (M : Interpretation w.frag) (basis : L.Basis ns M) :
    (δ : TyEnv n) → @Env _ _ M.types δ Γ → @Val _ M.types δ a :=
  match h with
  | .mk _ _ x => fun δ => letI := M.types; x.tree.denote M.terms δ (L.interpret M basis δ)

theorem Method.agrees (h : Method w ns ps ls (X := L.forms ctx ns ps) L.emit L.valid b u)
    (M : Interpretation w.frag) (basis : L.Basis ns M) (ops : Builtins w M)
    (δ : TyEnv n) : letI := M.types; u.eval M.terms δ = h.denote M basis δ := by
  cases h with | mk _ _ x => exact x.eval ops.1 ops.2 (L.realizes M basis ops.1 δ)

variable {t : Surface.Target} {D : TypeModel} {r : Rules} {inc : Component (Adapter.rules t) r D}
    {on : w.rules = some r} {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

abbrev Factory.profile (g : Factory inc on f s d p) := retained (prior inc on s).context g.original

/-- The new symbol must exist. Each retained slot is observed for
*all* type assignments and prerequisite values, in the preceding
model. In particular this does not redo search in the final table. -/
def Factory.Agrees (g : Factory inc on f s d p) (N : Interpretation v.frag) : Prop :=
  letI := N.types
  let q := g.profile
  ∃ (basis : g.language.Basis s.visible (N.reduct f.hom)) (c : v.frag.Const q.builder.lower), v.lookup (key s d) = some ⟨_, c⟩ ∧
    ∀ (i : Index d) (x : Active g.language (prior inc on s).context s.visible (g.rows i).written g.fields),
      (g.rows i).status = .inl x →
      ∀ (δ : TyEnv q.spec.plain.arity) (ds : Env δ (q.spec.domains Ty.param)),
        Dictionary.get δ (Curried.uncurry δ (q.spec.domains Ty.param) (q.cls.dict q.spec.plain.body)
          (N.terms _ c δ) ds) x.slot =
          x.method.denote (N.reduct f.hom) basis δ (extend (fun j => j.elim0) ds)

def Registration.Agrees (g : Registration inc on f s d p) (N : Interpretation v.frag) : Prop :=
  letI := N.types
  let c := Adapter.targetClass g.original (Adapter.activeFields t d.val g.original)
  ∀ i : c.Field, ∃ u : v.frag.Const (c.signature i).lower,
    v.lookup (Adapter.methodKey c i) = some ⟨_, u⟩ ∧
    ∀ (δ : TyEnv 1) (ds : Val δ (c.dict (.param 0))),
      N.terms _ u δ ds = (c.field_param i ▸ Dictionary.get δ ds i : Val δ (c.methods.get i).2)

/-- Equations for the stored definitions, even in models with
nonstandard data operations. The factory body uses preceding symbols. -/
def Evidence.Equations (g : Evidence inc on f s d p) (N : Interpretation v.frag) : Prop :=
  letI := N.types
  match g with
  | .inl a =>
    let c := Adapter.targetClass a.original (Adapter.activeFields t d.val a.original)
    ∀ j : c.Field, ∃ u : v.frag.Const (c.signature j).lower,
      v.lookup (Adapter.methodKey c j) = some ⟨_, u⟩ ∧ N.terms _ u = (c.selector j v.data).value N.terms
  | .inr b =>
    ∃ u : v.frag.Const b.profile.builder.lower, v.lookup (key s d) = some ⟨_, u⟩ ∧
      N.terms _ u = (packed w b.profile b.fields).value (N.terms.reduct f.hom)

def Evidence.Agrees (g : Evidence inc on f s d p) (N : Interpretation v.frag) : Prop :=
  match g with | .inl c => c.Agrees N | .inr b => b.Agrees N

def Evidence.language (g : Evidence inc on f s d p) : Language w :=
  match g with | .inl _ => .calls | .inr b => b.language

/-- Fix the particular operand trees. Stored equations are
unconditional. Their source reading additionally uses the declared
primitive interpretations on the reduct. -/
def interpretation (inc : Component (Adapter.rules t) r D) {w v : World}
    {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}
    (x : Lem.Reconstruction.Whole.Installation (contract inc) f s d p) (N : Interpretation v.frag) : Prop :=
  ∃ on, ∃ g : Evidence inc on f s d p, x = g.installation ∧ g.Equations N ∧
    (g.language.Basis s.visible (N.reduct f.hom) → Builtins w (N.reduct f.hom) → g.Agrees N)

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
