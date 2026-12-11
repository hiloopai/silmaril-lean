module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Terms
import Silmaril.Logic.Lem.Core.Library.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
open Core Indreln.Binders Directives

variable {I : TypeModel} {F : Fragment} (M : Model F) (w : Elaboration.World)

private def subst {n m d : Nat} (σ : Fin n → Ty m) : Linked F n d → Linked F m d
  | .var i => .var i
  | .bool b => .bool b
  | .global r => .global (Inline.instRef σ r)
  | .lam a b => .lam (a.subst σ) (subst σ b)
  | .app f u => .app (subst σ f) (subst σ u)

private theorem erase_cast {n d} {Γ : Ctx n d} {a b : Ty n} (h : a = b) (u : Term F Γ a) :
    (h ▸ u).erase = u.erase := by cases h; rfl

private theorem erase_inst {n m d} {Γ : Ctx n d} {Δ : Ctx m d} {a : Ty n} (σ : Fin n → Ty m)
    (t : Term F Γ a) (h : Inline.InstCtx σ Γ Δ) :
    (Inline.instantiate σ h t).erase = subst σ t.erase := by
  induction t <;> simp only [Inline.instantiate, Term.erase, subst, erase_cast, *]
  case global => exact Ref.erase_term _ _
  case app _ _ ih _ => erw [ih]

private theorem rigid_subst {d} (t : Linked F 1 d) (h : rigid t) :
    subst Fin.elim0 (subst (fun _ => (.nat : Ty 0)) t) = t := by
  induction t with
  | var _ | bool _ => rfl
  | global r =>
    have all : ∀ i, rigidType (r.args i) := of_decide_eq_true h
    exact congrArg Linked.global (congrArg (Ref.mk r.scheme r.sym) (funext all))
  | lam a u ih =>
    obtain ⟨ha, hu⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ Linked.lam (of_decide_eq_true ha) (ih hu)
  | app f u ih it =>
    obtain ⟨hf, hu⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ Linked.app (ih hf) (it hu)

theorem lift_ground (t : Input F .nat) (h : rigid t.erase) : liftKey (ground t) = t := by
  apply Term.erase_injective
  unfold liftKey ground
  erw [erase_inst, erase_inst]
  exact rigid_subst _ h

theorem halves (t : Term w.frag (one (.nat : Ty 0)) .nat) (q : Ranked.Call t)
    (law : Ranked.Divides w q.op) (two : @Term.value _ w.types _ _ w.runtime q.den Fin.elim0 = (2 : Nat)) :
    @Halves w.frag w.types w.runtime (liftKey t) := by
  let _ := w.types
  intro δ j
  have h := Inline.eval_instantiate w.runtime δ Fin.elim0 t
    (Θ := one .nat) (Fin.cases rfl fun i => i.elim0)
    ((emptyEnv δ).push (a := .nat) j) ((emptyEnv _).push (a := .nat) j)
    (Fin.cases (HEq.refl _) fun i => i.elim0)
  rw [show (fun i => (Fin.elim0 i : Ty 1).denote δ) = Fin.elim0 from funext fun i => i.elim0] at h
  exact (eq_of_heq h).trans ((q.eval law j).trans (congrArg (Nat.div j) two))

theorem validateRepeat (e : Arms F .repeat) (l : Hom Lists.fragment F) (std : M.reduct l = Lists.model)
    (rules : Inline.Rules F) (agree : rules.Agrees M)
    (z : Inline.expand rules.templates (e.base ⟨0, by decide⟩) = empty l)
    (s : Inline.expand rules.templates e.step = extend l) :
    Program.repeat.Validates M e := by
  intro δ f
  constructor
  · unfold Arms.small
    rw [← Inline.eval_rules _ _ _ agree, z]
    simp only [empty, Term.eval, Term.eval_map, std, Lists.eval_nil]
    rfl
  · intro j
    unfold Arms.large
    rw [← Inline.eval_rules _ _ _ agree, s]
    simp only [extend, Term.eval, Term.eval_map, std, Lists.eval_cons]
    rfl

private theorem put_eval (put : Term F Fin.elim0 combine) (δ : TyEnv 1) (ρ : Env δ genCtx) :
    (rename closedPut put).eval M δ ρ = put.value M δ := by
  rw [eval_rename, Term.value]
  exact congrArg _ (funext fun i => i.elim0)

theorem validateGenerate (e : Arms F .generate) (l : Hom Lists.fragment F) (std : M.reduct l = Lists.model)
    (put : Term F Fin.elim0 combine) (z : Linker.beta (e.base ⟨0, by decide⟩) = zeroList l)
    (s : Linker.beta e.step = Linker.beta (nextList put)) : (Program.generate put).Validates M e := by
  intro δ f
  constructor
  · unfold Arms.small
    rw [← Linker.eval_beta, z]
    simp only [zeroList, Term.eval, Term.eval_map, std, Lists.eval_nil]
    rfl
  · intro j
    unfold Arms.large
    rw [← Linker.eval_beta, s, Linker.eval_beta]
    simp only [nextList, Term.eval, put_eval]
    rfl

private theorem exponent_eval {a : Ty 1} (t : Input F a) (δ : TyEnv 1) (ρ : Env δ inputs) :
    (rename exponent t).eval M δ ρ = t.eval M δ ((emptyEnv δ).push (a := .nat) (ρ 0)) := by
  rw [eval_rename]
  exact congrArg _ (funext (Fin.cases rfl fun i => i.elim0))

theorem validateSquare (e : Arms F .square) (d : Hom Data.fragment F)
    (std : M.reduct d = Data.model) (test : Input F .bool) (key : Input F .nat)
    (z : Linker.beta (e.base ⟨0, by decide⟩) = initial)
    (o : Linker.beta (e.base ⟨1, by decide⟩) = last)
    (s : Linker.beta e.step = advance d test key) (half : Halves M key) :
    (Program.square test).Validates M e := by
  intro δ f
  refine ⟨?_, ?_, ?_⟩
  · unfold Arms.small; rw [← Linker.eval_beta, z]; rfl
  · unfold Arms.small; rw [← Linker.eval_beta, o]; rfl
  · intro j
    unfold Arms.large
    rw [← Linker.eval_beta, s]
    simp only [advance, Term.eval, Term.eval_map, std, exponent_eval]
    simp only [Kind.pin, Kind.offset]
    funext m a b
    exact congrArg (f m (if predicate M δ test (j + 2) then a else m a b) (m b b)) (half δ (j + 2))

end Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
