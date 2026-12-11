module

public import Silmaril.Logic.Lem.Numeric.Link.Thms
public import Silmaril.Logic.Lem.Numeric.Link.Symbols
public import Silmaril.Logic.Lem.Elaboration.World.Thms

/-! # Interpretation of a whole family by one conservative extension -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Core (TypeModel Model Fragment Hom TyEnv)
open Elaboration (World Primitives)

variable {T : TypeModel} {F : Fragment} {n k : Nat}

def meaning (M : @Model (Vector.types T) F) (s : Scheme n k) (body : s.Body F) :
    @Model (Vector.types T) s.fragment
  | _, .mk ν ok, δ => body.eval M ν ok δ (fun i => i.elim0)

section
variable {M : @Model (Vector.types T) F}
    (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    (s : Scheme n k) (body : s.Body F)

def definitions : Core.Definitions F s.fragment :=
  letI := Vector.types T
  s.definitions D.hom V.hom body

theorem model_eq_meaning :
    @Core.Definitions.model (Vector.types T) _ _ (definitions D V s body) M = meaning M s body := by
  funext t c δ
  cases c with
  | mk ν ok => exact s.eval_instance D V body ν ok δ

end

/-- A realization of the body in any larger signature. Its symbols are
observationally specified without reference to the lowered definitions. -/
abbrev Realization (M : @Model (Vector.types T) F) (s : Scheme n k) (body : s.Body F)
    {G : Fragment} (N : @Model (Vector.types T) G) :=
  @Pattern.Includes (Vector.types T) _ _ N (meaning M s body)

namespace Realization

variable {G : Fragment} {M : @Model (Vector.types T) F} {N : @Model (Vector.types T) G}
  {s : Scheme n k} {body : s.Body F} (i : Realization M s body N)

def family : Family G :=
  letI := Vector.types T
  ⟨n, k, s, i.hom⟩

theorem eval (ν : Assignment k) (ok : Satisfies s.ranges ν) (δ : TyEnv n) :
    N _ (i.family.symbol ν ok) δ = body.eval M ν ok δ (fun j => j.elim0) := by
  letI := Vector.types T
  exact congrFun (congrFun (congrFun i.agrees _) (.mk ν ok)) δ

/-- A symbolic call into the realization evaluates the callee body at
the induced assignments. Carrier transport is the only heterogeneity. -/
theorem eval_call {m l d} {cs : List (Constraint l)} {Γ : Context m l d}
    (τ : Fin n → Ty m l) (σ : Fin k → Core.NumExpr l)
    (valid : ∀ ν, Satisfies cs ν → Satisfies s.ranges (fun j => (σ j).eval ν))
    (ν : Assignment l) (ok : Satisfies cs ν) (δ : TyEnv m)
    (ρ : @Core.Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    HEq ((i.family.global τ σ valid).expr.eval N ν ok δ ρ)
      (body.eval M _ (valid ν ok) (fun j => ((τ j).erase ν).denote δ) (fun j => j.elim0)) := by
  letI := Vector.types T
  exact (Family.eval_global i.family τ σ valid ν ok δ ρ).trans (heq_of_eq (i.eval _ _ _))

end Realization

variable {w : World} (hd : w.types = Vector.types T)
    (D : @Pattern.Includes (Vector.types T) _ _ (w.runtimeAt hd) (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ (w.runtimeAt hd) (Vector.model T))
    (s : Scheme n k) (body : s.Body w.frag)

/-- The implementation runs Core definitions. Its reference evaluates the
symbolic expressions with positional vector semantics. -/
def batch (key : Elaboration.Key) : Primitives w where
  frag := s.fragment
  symbolEq := s.symbolEq
  families := [(key, ⟨n, k, s, Hom.id _⟩)]
  names _ := none
  fresh _ _ h := nomatch h
  unique _ _ _ h := nomatch h
  reference := hd.symm ▸ meaning (w.runtimeAt hd) s body
  implementation := hd.symm ▸
    @Core.Definitions.model (Vector.types T) _ _ (definitions D V s body) (w.runtimeAt hd)
  correct := by rw [model_eq_meaning D V]
  abstractModel := fun [_] => (definitions D V s body).model w.model

/-- Account for transport along the designated carrier equality. -/
private theorem transported {G : Fragment} {A B : TypeModel} (h : A = B)
    (old : @Model A F) (new : @Model B G) :
    (h ▸ @Model.sum A _ _ old (h.symm ▸ new)) = @Model.sum B _ _ (h ▸ old) new := by
  cases h
  rfl

/-- The entire installed table on vector carriers, including its parent. -/
theorem batch_runtime (key : Elaboration.Key) :
    (w.install (batch hd D V s body key)).runtimeAt hd =
      @Model.sum (Vector.types T) _ _ (w.runtimeAt hd) (meaning (w.runtimeAt hd) s body) :=
  (transported hd w.runtime _).trans (congrArg (@Model.sum (Vector.types T) _ _ (w.runtimeAt hd))
    (model_eq_meaning D V s body))

theorem batch_correct (key : Elaboration.Key) :
    let v := w.install (batch hd D V s body key)
    @Model.reduct (Vector.types T) _ _ Hom.right (v.runtimeAt hd) = meaning (w.runtimeAt hd) s body :=
  congrArg (@Model.reduct (Vector.types T) _ _ Hom.right) (batch_runtime hd D V s body key)

/-- The same publication law applies with or without a dictionary prefix. -/
theorem realizes_batch (key : Elaboration.Key) (fresh : w.familyAt key = none) :
    let v := w.install (batch hd D V s body key)
    ∃ i : Realization (w.runtimeAt hd) s body (v.runtimeAt hd), v.familyAt key = some i.family := by
  letI := Vector.types T
  refine ⟨⟨Hom.right, batch_correct hd D V s body key⟩, ?_⟩
  exact World.install_family (batch hd D V s body key) fresh (a := ⟨_, _, s, Hom.id _⟩) (by simp [batch])

end Silmaril.Logic.Lem.Numeric.Adapter
