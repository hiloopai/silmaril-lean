module

public import Silmaril.Logic.HOL4.Thms

@[expose] public section

/-! # Derived connectives in the equality and selection fragment -/

namespace Silmaril.Logic.HOL4.Term

variable {O : TypeOps} {S : Signature O} {n : Nat} {Γ : List (Ty O n)}

/-- HOL4's EXISTS_DEF, with the binder shared by both occurrences. -/
def ex (A : Ty O n) (p : Term S (A :: Γ) .bool) : Term S Γ .bool :=
  let test := Term.lam A p
  .app test (.choice test)

def boolPair (p q : Term S Γ .bool) :
    Term S Γ (.arr (.arr .bool (.arr .bool .bool)) .bool) :=
  let pair : Term S Γ (.arr .bool (.arr .bool (.arr (.arr .bool (.arr .bool .bool)) .bool))) :=
    .lam .bool (.lam .bool (.lam _ (.app (.app (.var .here) (.var (.there (.there .here))))
      (.var (.there .here)))))
  (pair.app p).app q

/-- The two projections distinguish any pair from (true, true). -/
def conj (p q : Term S Γ .bool) : Term S Γ .bool :=
  .eq (boolPair p q) (boolPair (.bool true) (.bool true))

def implies (p q : Term S Γ .bool) : Term S Γ .bool :=
  .eq (conj p q) p

variable {Δ : List (Ty O 0)} {A : Ty O 0} (p q : Term S Δ .bool) (M : Model S) (ρ : Env M.families Δ)

theorem denote_ex_iff (t : Term S (A :: Δ) .bool) :
    (ex A t).denote M ρ = true ↔
      ∃ x, t.denote M (@HOL.extendBoundEnv _ M.families.toHOL _ _ A.lower x ρ) = true := by
  let _ := M.families.toHOL
  exact ⟨fun ok => ⟨HOL.chooseValue A.lower ((Term.lam A t).denote M ρ), ok⟩,
    fun ⟨x, ok⟩ => HOL.chooseValue_spec ((Term.lam A t).denote M ρ) x ok⟩

private theorem both (a b : Bool) :
    (fun f : Bool → Bool → Bool => f a b) = (fun f => f true true) ↔ a = true ∧ b = true :=
  ⟨fun h => ⟨congrFun h (fun x _ => x), congrFun h (fun _ y => y)⟩, fun ⟨h, k⟩ => by rw [h, k]⟩

theorem denote_conj_iff :
    (conj p q).denote M ρ = true ↔ p.denote M ρ = true ∧ q.denote M ρ = true :=
  (denote_eq_iff _ _ _ _).trans (both _ _)

theorem denote_implies_iff :
    (implies p q).denote M ρ = true ↔ (p.denote M ρ = true → q.denote M ρ = true) := by
  erw [implies, denote_eq_iff, Bool.eq_iff_iff, denote_conj_iff]
  exact ⟨fun e a => (e.mpr a).2, fun e => ⟨And.left, fun a => ⟨a, e a⟩⟩⟩

end Silmaril.Logic.HOL4.Term
