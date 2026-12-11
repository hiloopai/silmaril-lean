module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.HOL4
import all Init.Data.Repr
import Silmaril.Logic.Lem.Shallow.Notation

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 8192
private local instance : TypeModel := Native.D
variable {a b : Ty 0} {s : Shape a} {t : Shape b}

private theorem app (f : V (a.arr b)) (x : V a) :
    (s.arr t).encode f (s.encode x) = t.encode (f x) := by
  change t.encode (f (s.encode.symm (s.encode x))) = _
  rw [Equiv.symm_apply_apply]

variable {d : Nat} {Γ : Ctx 0 d} (ρ : Env Fin.elim0 Γ) (m : Meaning)
  {Δ : List (HOL4.Ty O 0)} (η : HOL4.Env H Δ)

private noncomputable def eqDec : (k : Option Arithmetic.Kind) → DecidableEq (V (operand k))
  | none => inferInstanceAs (DecidableEq ℝ)
  | some k => inferInstanceAs (DecidableEq k.carrier)

private theorem eq_val (k : Option Arithmetic.Kind) :
    (equal k).eval (model false) Fin.elim0 ρ = fun x y => @decide (x = y) (eqDec k x y) := by
  rcases k with _ | ⟨_|_|_|_|_⟩ | _ <;> lem_rfl

private theorem eq (k : Option Arithmetic.Kind) (s : Shape (operand k)) :
    (HOL4.FromLem.Basic.eqT s.ty).denote ((kernel m).restrict signature) η =
      (s.arr (s.arr .bool)).encode ((equal k).eval (model false) Fin.elim0 ρ) := by
  funext u v
  obtain ⟨x,rfl⟩ := s.encode.surjective u
  obtain ⟨y,rfl⟩ := s.encode.surjective v
  erw [app,app,eq_val]
  apply Bool.eq_iff_iff.mpr
  exact (HOL4.FromLem.Basic.eqT_true _ _ _ _ _).trans
    (s.encode.injective.eq_iff.trans (@decide_eq_true_iff (x = y) (eqDec k x y)).symm)

private theorem independent {r s} (x : Declaration r s) :
    (x.term Δ).denote ((kernel m).restrict signature) η = (x.term []).closed ((kernel m).restrict signature) := by
  have val {a} (e : x.const.type = a) :
      (e ▸ .const x.const x.visible : HOL4.Term signature Δ a).denote ((kernel m).restrict signature) η =
      (e ▸ .const x.const x.visible : HOL4.Term signature [] a).closed ((kernel m).restrict signature) := by
    cases e; rfl
  exact val x.type

private theorem eval {w : Context Γ} {u : Term F Γ a} (c : Code w u s) (v : Bindings w Δ)
    (ok : Aligned m (Lem.ToHOL.refs u))
    (vars : ∀ i, (HOL4.Term.var (v i)).denote ((kernel m).restrict signature) η = (w i).encode (ρ i)) :
    (c.lower v).denote ((kernel m).restrict signature) η = s.encode (u.eval (model false) Fin.elim0 ρ) := by
  induction c generalizing Δ with
  | var i => exact vars i
  | bool _ => rfl
  | eq k s => exact eq ρ m η k s
  | input x => exact (independent m η x).trans (ok _ (List.mem_singleton_self _) _ x)
  | app f x hf hx =>
    let N := (kernel m).restrict signature
    change (f.lower v).denote N η ((x.lower v).denote N η) = _
    erw [hf ρ η v (fun _ h => ok _ (List.mem_append_left _ h)) vars,
      hx ρ η v (fun _ h => ok _ (List.mem_append_right _ h)) vars, app]; rfl
  | @lam d Γ w a b u s t c ih =>
    funext y
    obtain ⟨x,rfl⟩ := s.encode.surjective y
    erw [app]
    apply ih (Δ := s.ty :: Δ) (ρ.push x) (@HOL.extendBoundEnv _ H.toHOL _ _ s.ty.lower (s.encode x) η) (v.push s) ok
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact vars j

public theorem value {p} (x : Resolved p s) (ok : Aligned m (Lem.ToHOL.refs x.term)) :
    x.lower.closed ((kernel m).restrict signature) =
      s.encode (letI := Native.D; x.term.value (model false) Fin.elim0) :=
  eval _ m _ x.code _ ok (fun i => i.elim0)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs
