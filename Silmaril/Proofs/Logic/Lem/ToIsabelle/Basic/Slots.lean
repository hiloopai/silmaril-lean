module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Extensionality
public import Silmaril.Logic.Lem.ToHOL.Representation.Defs
public import Silmaril.Logic.Lem.Library.Basic.Operations

namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Proofs

open Core
open HOLLight (Carrier)
universe u
variable {F : Fragment} {D : TypeModel} {M : Model F} {n : Nat} {l : Lem.ToHOL.Layout n}
  {b : Lem.ToHOL.Binding F l} {δ : TyEnv n} {N : HOLLight.Model.{u} l.sig} {a : Ty n}

/-- Build a representation from one instance without inspecting the symbols
of the source fragment. -/
public def one (e : Lem.ToHOL.AtomEquiv D l δ N) {r : Ref F n}
    (only : b.refs = [r])
    (hc : ∀ ρ, HOLLight.ConstEval N ρ (.user 0 []) (Lem.ToHOL.ty l.types r.type)
      (e.encode ρ _ (b.covers (by rw [only]; exact List.mem_singleton_self _)) (r.eval M δ))) :
    Lem.ToHOL.Representation b M δ N :=
  Lem.ToHOL.Representation.ofAtoms b M e (by
    rintro ρ (_ | i) s hs
    · have eq : r = s := by simpa [only] using hs
      cases eq; exact hc ρ
    · simp [only] at hs)

/-- Surjectivity matters because this is equality of the *whole* curried function. -/
public theorem encoded (R : Lem.ToHOL.Representation b M δ N) (ρ : HOLLight.TypeValuation.{u})
    (h : Lem.ToHOL.Covers l.types (Library.Basic.cmpTy a)) (cmp : Val δ a → Val δ a → Bool)
    (law : ∀ x y, cmp x y = true ↔ x = y) :
    R.encode ρ h cmp = Carrier.eq (HOLLight.Value N ρ (Lem.ToHOL.ty l.types a)) := by
  let e := R.encode ρ (Lem.ToHOL.covers_arr.mp h).1
  funext x y
  obtain ⟨v, rfl⟩ := e.surjective x
  obtain ⟨w, rfl⟩ := e.surjective y
  have h₁ := R.app ρ h cmp v
  have h₂ := R.app ρ (Lem.ToHOL.covers_arr.mp h).2 (cmp v) w
  exact ((congrFun h₁ (e w)).trans (h₂.trans (R.bool ρ (cmp v w)))).trans
    (Carrier.bool_ext ((law v w).trans (e.apply_eq_iff_eq.symm.trans (Carrier.truth_eq _ _).symm)))

section

open HOLLight (Eval Value ConstEval)

variable {S : Institution.Metatheory.HolSig} {A B : HOLLight.Ty} {k : Nat}
  {M' : HOLLight.Model.{u} S.sig} {ρ : HOLLight.TypeValuation.{u}} {ν : HOLLight.FreeEnv M' ρ}

private theorem applyExt {cmp : Value M' ρ (cmpTy (.arr A B))}
    (hc : ConstEval M' ρ (.user k []) (cmpTy (.arr A B)) cmp)
    (rule : Isabelle.Pure.Holds (Isabelle.HOL.expand (S := S) M') ρ ν (fun _ => False) .empty
      (extWith A B (.const (.user k []))))
    {f g : Value M' ρ (.arr A B)} (pw : ∀ x, f x = g x) : Carrier.Truth (cmp f g) := by
  have wf := (HOLLight.HasType.const (Γ := []) hc.typing).wf.1
  let η := ((HOLLight.BoundEnv.empty.extend f).extend g)
  have hf (x : Value M' ρ A) : Eval M' ρ ν (η.extend x) (.app (.bvar 2) (.bvar 0)) B (f x) :=
    (Eval.bvar (η.extend x) (i := 2) rfl wf).app (.bvar _ rfl wf.1)
  have hg (x : Value M' ρ A) : Eval M' ρ ν (η.extend x) (.app (.bvar 1) (.bvar 0)) B (g x) :=
    (Eval.bvar (η.extend x) (i := 1) rfl wf).app (.bvar _ rfl wf.1)
  obtain ⟨r, ev, yes⟩ := rule f g (fun x => ⟨_, (hf x).equal (hg x), (Carrier.truth_eq _ _).mpr (pw x)⟩)
  exact (ev.unique (((Eval.const η hc).app (.lam wf.1 hf)).app (.lam wf.1 hg))) ▸ yes

end

public theorem transferExt (R : Lem.ToHOL.Representation b M δ N)
    {k : Nat} {a z : Ty n} {c : F.Const Library.Basic.Op.structural.scheme}
    (hr : b.refs[k]? = some ⟨Library.Basic.Op.structural.scheme, c, fun _ => .arr a z⟩)
    (rule : ∀ ρ ν π, Isabelle.Pure.Holds (Isabelle.HOL.expand (S := l.sign) N) ρ ν π .empty
      (extWith (Lem.ToHOL.ty l.types a) (Lem.ToHOL.ty l.types z) (.const (.user k []))))
    {f g : Val δ (.arr a z)} (pw : ∀ x, f x = g x) :
    M _ c (fun _ => (Ty.arr a z).denote δ) f g = true := by
  let ρ : HOLLight.TypeValuation.{u} := fun _ => Carrier.unit
  let ν : HOLLight.FreeEnv N ρ := fun _ A => Classical.choice (HOLLight.Value N ρ A).property
  let h : Lem.ToHOL.Covers l.types (Library.Basic.cmpTy (.arr a z)) :=
    b.covers (List.mem_of_getElem? hr)
  let hg := (Lem.ToHOL.covers_arr.mp h).1
  let cmp := M _ c (fun _ => (Ty.arr a z).denote δ)
  have agree (y : HOLLight.Value N ρ (Lem.ToHOL.ty l.types a)) :
      R.encode ρ hg f y = R.encode ρ hg g y := by
    obtain ⟨x, rfl⟩ := (R.encode ρ (Lem.ToHOL.covers_arr.mp hg).1).surjective y
    rw [R.app, R.app, pw]
  have yes := applyExt (S := l.sign) (R.slot ρ hr) (rule ρ ν _) agree
  have h₁ := R.app ρ h cmp f
  have h₂ := R.app ρ (Lem.ToHOL.covers_arr.mp h).2 (cmp f) g
  exact (congrArg Carrier.Truth ((congrFun h₁ (R.encode ρ hg g)).trans
    (h₂.trans (R.bool ρ (cmp f g))))).mp yes

end Silmaril.Logic.Lem.ToIsabelle.Basic.Proofs
