module

public import Silmaril.SSA.SSAParameters.Defs
public import Silmaril.SSA.Krishnaswami.Lab.Strengthen.Thms

/-! Partial renaming of value variables and labels in lexical SSA. -/

@[expose] public section

namespace SSA.Parameters

variable {S : Sig} {Γ Δ K L N : Ctx S} {A : S.Ty}

def unchanged (Γ : Ctx S) : PRen Γ Γ := fun _ x => some x

def underLabels : (N : Ctx S) → PRen K L → PRen (N ++ K) (N ++ L)
  | [], κ => κ
  | _ :: N, κ => (underLabels N κ).lift

/-- Sequence a finite family of optional bodies without comparing types. -/
def gather : (N : Ctx S) → (∀ ⦃A⦄, Var N A → Option (Rgn S (A :: Γ) K)) →
    Option (Rgn.LSubst S Γ N K)
  | [], _ => some (fun _ x => nomatch x)
  | _ :: N, f => (f .z).bind fun b =>
      (gather N fun _ x => f (.s x)).map fun bs => fun _ x => match x with
        | .z => b
        | .s y => bs y

/-- Fails on a reference with no image, including inside any local definition. -/
def pull {Γ Δ K L : Ctx S} : Rgn S Γ K → PRen Γ Δ → PRen K L → Option (Rgn S Δ L)
  | .br x a, ρ, κ => (κ x).bind fun y => (a.pren ρ).map (.br y)
  | .let_ a r, ρ, κ => (a.pren ρ).bind fun v => (pull r ρ.lift κ).map (.let_ v)
  | .letpair a r, ρ, κ => (a.pren ρ).bind fun v => (pull r ρ.lift.lift κ).map (.letpair v)
  | .case a r t, ρ, κ => (a.pren ρ).bind fun v =>
      (pull r ρ.lift κ).bind fun r' => (pull t ρ.lift κ).map (.case v r')
  | .wh N r W, ρ, κ => (pull r ρ (underLabels N κ)).bind fun r' =>
      (gather N fun _ x => pull (W x) ρ.lift (underLabels N κ)).map (.wh N r')

def drop? (b : Rgn S (A :: Γ) K) : Option (Rgn S Γ K) :=
  pull b PRen.str (unchanged K)

/-- Choose the drop row exactly when the newest variable is syntactically absent. -/
def select (b : Rgn S (A :: Γ) K) : Σ B, Row S Γ K A B :=
  match drop? b with
  | none => ⟨A, .keep b⟩
  | some r => ⟨.unit, .drop r⟩

def detect : (N : Ctx S) → Rgn.LSubst S Γ N K → Σ M, Plan S Γ K N M
  | [], _ => ⟨[], .nil⟩
  | _ :: N, W =>
      let head := select (W .z)
      let tail := detect N (fun _ x => W (.s x))
      ⟨head.1 :: tail.1, .cons head.2 tail.2⟩

/-- One pass over a mutually recursive group. The exits do not change. -/
def eliminate (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) : Rgn S Γ L :=
  (detect N W).2.apply r

end SSA.Parameters
