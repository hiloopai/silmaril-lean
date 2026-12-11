module

public import Silmaril.Logic.HOL4.Notation

@[expose] public section

/-! # Lem's `Function.flip` and its qualified HOL4 target `combin$C` -/

namespace Silmaril.Logic.HOL4.Examples

open scoped Silmaril.Logic.HOL4

variable {O : TypeOps}

def flipScheme : Scheme O where
  params := 3
  type := .arr (.arr (.var 0) (.arr (.var 1) (.var 2)))
    (.arr (.var 1) (.arr (.var 0) (.var 2)))
  covers := by change ∀ i : Fin 3, i ∈ [0, 1, 2, 1, 0, 2]; decide

def cDef : Definition (Signature.empty O) :=
  hol4_def%["combin"$"C" : flipScheme := fun f x y => f y x]

hol4_native flip for (cDef (O := O)) := fun _ _ f x y => f y x with rfl

/-- Lambda closure of the resolved equation in the generated `switchScript.sml`. -/
def swap : Definition (cDef (O := O)).target :=
  hol4_def%["switch"$"swap_args" : flipScheme := fun f => [cDef.ref Fam.var] f]

/-- Both the imported combinator and the local definition need their
equations, at precisely the instance used. -/
theorem swap_agrees (N : Model (swap (O := O)).target) (σ : Fin 3 → Ty O 0)
    (hs : (swap.equation σ).closed N = true)
    (hc : (cDef.equation σ).closed (N.reduct swap.inclusion) = true) :
    (swap.ref σ).closed N = flip ((N.reduct swap.inclusion).reduct cDef.inclusion) σ := by
  have s := (swap.equation_iff N σ).1 hs
  have c := (cDef.equation_iff (N.reduct swap.inclusion) σ).1 hc
  exact s.trans c

def law (σ : Fin 3 → Ty O 0) : Sentence (swap (O := O)).target :=
  hol4%[∀ f x y, [swap.ref σ] f x y = f y x]

theorem law_true (N : Model (swap (O := O)).target) (σ : Fin 3 → Ty O 0)
    (hs : (swap.equation σ).closed N = true)
    (hc : (cDef.equation σ).closed (N.reduct swap.inclusion) = true) :
    (law σ).closed N = true := by
  unfold law Term.closed
  iterate 3 apply (Term.denote_all_iff _ _ _).2; intro
  rename_i f x y
  exact (Term.denote_eq_iff _ _ _ _).2 <| congrFun (congrFun (congrFun (swap_agrees N σ hs hc) f) x) y

def premises (σ : Fin 3 → Ty O 0) : Set (Sentence (swap (O := O)).target) :=
  {swap.equation σ, (cDef.equation σ).map swap.inclusion}

theorem law_entails (σ : Fin 3 → Ty O 0) : (room swap.target).Entails (premises σ) (law σ) := by
  intro N h
  exact law_true N.as σ (h _ (.inl rfl))
    (((corridor swap.inclusion).sat N (cDef.equation σ)).1 (h _ (.inr rfl)))

theorem kernel_law_entails (σ : Fin 3 → Ty O 0) :
    (kernelRoom O).Entails (Term.lower '' premises σ) (law σ).lower :=
  (entails_lower_iff _ _).1 (law_entails σ)

/-- A single model satisfies the two premises at every instance. -/
noncomputable def switchModel (F : Families O) : Model (swap (O := O)).target :=
  swap.expand (cDef.expand (Model.empty F))

theorem switch_models (F : Families O) (σ : Fin 3 → Ty O 0) :
    CategoryTheory.Discrete.mk (switchModel F) ∈ (room swap.target).modelsOf (premises σ) := by
  rintro _ (rfl | rfl)
  · exact swap.expand_models _ σ
  · apply ((corridor swap.inclusion).sat (.mk (switchModel F)) (cDef.equation σ)).2
    change (cDef.equation σ).closed ((switchModel F).reduct swap.inclusion) = true
    rw [switchModel, Definition.reduct_expand]; exact cDef.expand_models _ σ

def listOps : TypeOps := fun q => if q = ⟨"list", "list"⟩ then some 1 else none

def listFamilies : Families listOps where
  op _ k h _ := by
    have : k = 1 := by unfold listOps at h; split at h <;> simp_all
    subst k
    exact fun A => ⟨List A.carrier, []⟩

def listTy (A : Ty listOps 0) : Ty listOps 0 :=
  .arg (.op ⟨"list", "list"⟩ 1 rfl (by decide)) A

/-- Instantiate `'a` at a qualified type and identify `'b` with `'c`. -/
def listArgs (i : Fin 3) : Ty listOps 0 := if i = 0 then listTy .bool else .ind

example : (swap.ref listArgs).closed (switchModel listFamilies)
    (fun (xs : List Bool) (n : Nat) => xs.length + n) (10 : Nat) [true, false] = (12 : Nat) := by
  have h := switch_models listFamilies listArgs
  rw [swap_agrees _ _ (h _ (.inl rfl))
    (((corridor swap.inclusion).sat _ (cDef.equation listArgs)).1 (h _ (.inr rfl)))]
  rfl

/-- A second `C` is legal when it belongs to another theory. -/
def localC : Definition (cDef (O := O)).target :=
  hol4_def%["local"$"C" : flipScheme := fun f x y => f y x]

example (σ : Fin 3 → Ty O 0) :
    ((cDef.ref σ (Γ := [])).map localC.inclusion).lower.tm ≠
      (localC.ref σ (Γ := [])).lower.tm := by
  intro h
  have eq := Symbol.const.inj (HOL.Expr.primTm.inj h)
  exact (by decide : "combin" ≠ "local") (congrArg (fun c => c.key.thy) eq)

example : (cDef (O := O)).target.lookup ⟨"combin", "C"⟩ ≠ none := by
  rw [show (⟨"combin", "C"⟩ : QName) = (cDef (O := O)).key from rfl, Definition.declared]
  simp

example : listOps ⟨"list", "list"⟩ ≠ some 2 := by decide
example : ¬ (QName.mk "min" "=").external := by decide
example : ¬ (∀ i : Fin 2, i ∈ (Fam.var (O := O) (0 : Fin 2)).vars) := by
  intro h
  exact (by decide : (1 : Fin 2) ∉ [0]) (h 1)

variable {S : Signature O}

example : (hol4%[fun x x => x] : Term (n := 0) S [] (.arr .ind (.arr .bool .bool))) =
    .lam .ind (.lam .bool (.var .here)) := rfl

/-- Use the existing beta rule and kernel soundness, with no object assumptions. -/
def beta : Sentence S := hol4%[(fun x => x) [Term.bool true] = [Term.bool true]]

def betaCert : HOL.Proves HOL.emptyBound [] (beta (S := S)).lower.tm := by
  have e : HOL.openBound (.bv 0) (.bool true : HOL.Tm (Symbol O) 0) = .bool true := by
    simp [HOL.openBound, HOL.instantiate]
  apply HOL.Proves.eqOfEqTm (by simp [HOL.TypedHyps]) .boolTy
  change HOL.EqTm _ _ (.bool true) _
  exact e ▸ .beta (.bv 0) (.bool true) .boolTy (.bv .boolTy rfl) (.bool _) (e.symm ▸ .bool true)

example : (room S).Entails ∅ beta :=
  fun N _ => proves_sound (H := []) betaCert N (fun _ h => nomatch h)

end Silmaril.Logic.HOL4.Examples
