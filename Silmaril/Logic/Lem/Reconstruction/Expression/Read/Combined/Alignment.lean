module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Goals
public import Silmaril.Logic.Lem.CrossTarget.Compound.Check
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Read.Combined.Alignment

/-! # Open source agreement in two independently prepared Lem links -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
open Core Elaboration CrossTarget.Compound
variable {t s : Surface.Target}

namespace Under
variable {p : Standard.Prepared t} {q : Standard.Prepared s}
  {R S : Rules} {L : Component p.rules R p.types} {K : Component q.rules S q.types}
  {l : Mixed.WorldAt R p.types} {r : Mixed.WorldAt S q.types}
  {i j : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length} {a : Ty ps.length}
  {e f : Surface.ExprNode} {x : Term l.world.frag Γ a} {y : Term r.world.frag Γ a}

noncomputable def value (u : Result l.world i (code p L l ps i) (ready p L l ps i) ls Γ e x)
    (δ : TyEnv ps.length) : @Env _ _ p.types δ Γ → @Val _ p.types δ a :=
  letI := p.types
  u.tree.denote (runtime p l) δ (meaning p L l i δ)

private theorem value_eq (u : Result l.world i (code p L l ps i) (ready p L l ps i) ls Γ e x) :
    HEq (letI := l.world.types; x.eval l.world.runtime) (value u) :=
  let laws := constructors p l
  (Proofs.transport x l.types_eq).trans (heq_of_eq (funext fun δ => u.eval laws.1 laws.2 (realizes p L l i δ)))

/-- Compare functions of all type assignments and local values. The
two source expressions and their namespace lookups may differ. -/
theorem agree_iff (u : Result l.world i (code p L l ps i) (ready p L l ps i) ls Γ e x)
    (v : Result r.world j (code q K r ps j) (ready q K r ps j) ls Γ f y) (types : l.world.types = r.world.types) :
    Agree types x y ↔ HEq (value u) (value v) :=
  (Proofs.agree_iff x y types).trans
    ⟨fun h => (value_eq u).symm.trans (h.trans (value_eq v)),
      fun h => (value_eq u).trans (h.trans (value_eq v).symm)⟩
end Under

variable {ss tt : Sources} {d : Standard.Linked t ss} {f : Standard.Linked s tt}
  {p : Obligation d.development.world} {q : Obligation f.development.world}

/-- Alignment in the final worlds is equivalent to the same typed
binders and equal matrix functions at the two original declarations. -/
theorem Goal.aligned_iff (u : Goal d p) (v : Goal f q) (types : d.development.world.types = f.development.world.types) :
    Aligned types p.sentence q.sentence ↔
      telescope p.sentence = telescope q.sentence ∧ HEq (Goal.value u) (Goal.value v) :=
  Proofs.aligned_iff u v types

/-- An agreement certificate for the exports exists exactly when the
functions denoted by the two saved source trees agree at the whole scheme. -/
theorem registered_iff_denote {path path' : Key} {sig : Elaboration.Signature}
    (u : Certificate d path sig) (v : Certificate f path' sig) (key : u.value.key = v.value.key) :
    Nonempty (Registered d.development.world f.development.world u.value.key) ↔ HEq (denote u) (denote v) :=
  Proofs.registered_iff_denote u v key

/-- Read one saved body in the induced HOL4 family and the other
in the induced Isabelle/HOL frame of the independently selected link. -/
theorem registered_iff_targets {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle tt}
    {k : Key} {sig : Elaboration.Signature} (u : Certificate h k sig) (v : Certificate i k sig)
    (key : u.value.key = v.value.key) (V : HOL4.FromLem.Family.Vocabulary sig.params.length) (stem : String) :
    Nonempty (Registered h.development.world i.development.world u.value.key) ↔
      HEq (u.value.readHOL4 u.available V stem) (v.value.readIsabelle v.available) := by
  rw [funext (hol4 u V stem), funext (isabelle v)]
  exact registered_iff_denote u v key

/-- A typed symbol pair can be used to recover both original defining
expressions. No lookup through an unrelated alias is accepted. -/
def publicPair? (d : Standard.Linked t ss) (f : Standard.Linked s tt) {k : Key}
    (pair : Registered d.development.world f.development.world k)
    (sig : Elaboration.Signature) (fuel := 256) :
    Option {z : Certificate d k sig × Certificate f k sig //
      z.1.value.key = k ∧ z.2.value.key = k ∧ HEq (denote z.1) (denote z.2)} := do
  let u ← public? d k sig fuel
  let v ← public? f k sig fuel
  if ok : u.value.key = k ∧ v.value.key = k then
    let eq := registered_iff_denote u v (ok.1.trans ok.2.symm)
    return ⟨(u, v), ok.1, ok.2, eq.mp (ok.1.symm ▸ ⟨pair⟩)⟩
  else none

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
