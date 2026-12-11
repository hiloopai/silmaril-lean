module

public import Silmaril.Logic.HOL4.Notation
public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Defs

@[expose] public section

/-! # Native polymorphic option elimination and HOL4 equations -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Maybe

open Lem

variable {O : TypeOps} (B : Library O) (fresh : O head = none)

variable {B fresh} (M : Model (ctors B fresh)) (A : Ty (pin B fresh).ops 0)

def absent : Value M.families (optionTy B fresh A) :=
  M.value nothing.target (noneScheme B fresh) rfl (fun _ => A)

def present : Value M.families A → Value M.families (optionTy B fresh A) :=
  M.value just.target (someScheme B fresh) rfl (fun _ => A)

def Distinct : Prop :=
  Function.Injective (present M A) ∧ ∀ x, present M A x ≠ absent M A

open Classical in
noncomputable def eliminate {α β γ : Type} (j : α → β) (y : β) (d : γ) (f : α → γ) : γ :=
  if h : ∃ x, j x = y then f h.choose else d

noncomputable def caseValue : (caseScheme B fresh).Meaning M.families :=
  fun (σ : Fin 2 → _) => eliminate (present M (σ 1))

noncomputable def install : Model (sig B fresh) := (cName B fresh).assign _ M (caseValue M)

variable (B fresh) (A C : Ty (pin B fresh).ops 0)

def noneT {Γ} : Term (sig B fresh) Γ (optionTy B fresh A) :=
  .const ⟨nothing.target, noneScheme B fresh, fun _ => A⟩ rfl
def someT {Γ} : Term (sig B fresh) Γ (.arr A (optionTy B fresh A)) :=
  .const ⟨just.target, someScheme B fresh, fun _ => A⟩ rfl

def caseT {Γ} : Term (sig B fresh) Γ
    (.arr (optionTy B fresh A) (.arr C (.arr (.arr A C) C))) :=
  .const ⟨casesKey, caseScheme B fresh, fun i => if i.val = 0 then C else A⟩ rfl

def absentLaw : Sentence (sig B fresh) :=
  hol4%[∀ d f, [caseT B fresh A C] [noneT B fresh A] d f = d]

def presentLaw : Sentence (sig B fresh) :=
  hol4%[∀ d f x, [caseT B fresh A C] ([someT B fresh A] x) d f = f x]

/-- Source calling convention of Maybe.maybe, with the scrutinee last. -/
def maybeT {Γ} : Term (sig B fresh) Γ
    (.arr C (.arr (.arr A C) (.arr (optionTy B fresh A) C))) :=
  hol4%[fun d f mb => [caseT B fresh A C] mb d f]

/-- The two source arms using the linker's generated test and selector. -/
def pattern {T : Core.TypeModel} (h : group.Realizes T) (δ : Core.TyEnv 1) (R : Type)
    (d : R) (f : (δ 0).carrier → R) (x : Core.Val δ (decl.self Core.Ty.param)) : R :=
  if h.test Fin.elim0 δ root yes x then f (h.select Fin.elim0 δ root yes x (0 : Fin 1)) else d

theorem inclusion : ctors B fresh ≤ sig B fresh := (cName B fresh).inclusion _

def pick {Γ} : Term (sig B fresh) Γ (.arr (optionTy B fresh (.bool : Ty _ 0)) .bool) :=
  hol4%[[maybeT B fresh .bool .bool] [.bool false] (fun b => b)]

def missing : Sentence (sig B fresh) := hol4%[[pick B fresh] [noneT B fresh .bool] = [.bool false]]
def observed : Sentence (sig B fresh) := hol4%[∀ b, [pick B fresh] ([someT B fresh .bool] b) = b]

end Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
