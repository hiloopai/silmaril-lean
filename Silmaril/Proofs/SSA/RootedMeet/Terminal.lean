module

public import Silmaril.SSA.RootedMeet.Defs
import Silmaril.Proofs.SSA.RootedMeet.Walk
import Silmaril.Proofs.SSA.RootedMeet.Prefix
import Silmaril.Proofs.SSA.RootedMeet.Separate

/-! Separate heap assertions with distinct terminal numbers. -/

public noncomputable section
namespace SSA.RootedMeet.Proofs

open Nom Ref SepAlg SSA.Std RecordBasis RecordObstruction BasePreservation.Visibility
open Relation (ReflTransGen)

variable {N : Type} {x : N} {p q : Heap N} {m n : ℕ}

theorem below_numeral (h : Below x p q) (t : Numeral x p n) : Numeral x q n :=
  let ⟨a, u, v⟩ := t
  ⟨a, reachable h u, h a u _ v⟩

theorem numeral_unique (u : Numeral x p m) (v : Numeral x p n) : m = n := by
  obtain ⟨a, t, k⟩ := u
  rw [reach_iff] at t
  induction t using ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨b, path, l⟩ := v
    rcases (reach_iff.mp path).cases_head with rfl | ⟨i, e, _⟩
    · exact Val.num.inj (Option.some.inj (k.symm.trans l))
    · simp [k] at e
  | @head i j e rest ih =>
    obtain ⟨b, path, l⟩ := v
    rcases (reach_iff.mp path).cases_head with rfl | ⟨z, hop, tail⟩
    · simp [l] at e
    · have eq : j = z := Val.name.inj (Option.some.inj (e.symm.trans hop))
      subst z
      exact ih ⟨b, reach_iff.mpr tail, l⟩

variable [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {A : sig.Ty} {l : sig.LTy} {P Q : Assn (model N) (A :: Γ)}
    {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}

/-- No uniform length, common terminal address, or bound on names in
the inputs. The root and the two numbers may depend on the input. -/
theorem meet_of_numerals (d : EqAt L t u P) (e : EqAt L t u Q)
    (h : ∀ δ, ∃ x m n, m ≠ n ∧ (∀ p ∈ P.sat δ, Numeral x p m) ∧
      ∀ q ∈ Q.sat δ, Numeral x q n) :
    EqAt L t u (P.or Q) := by
  apply meet_of_separates d e
  intro δ p _ a q _ b
  obtain ⟨x, m, n, ne, l, r⟩ := h δ
  refine ⟨x, ?_⟩
  rintro ⟨v, hv, vp, vq⟩
  rcases hv.1.1 with i | j
  · exact ne (numeral_unique (below_numeral vq (l _ i)) (r _ b.1))
  · exact ne (numeral_unique (l _ a.1) (below_numeral vp (r _ j)))

theorem meet_terminal {H : LTyR (model N) [] l} {f g : RTm (model N) [] l (.lab (.arr (.base .loc)))}
    {m n : ℕ} (d : EqAt H f g (terminal N m)) (e : EqAt H f g (terminal N n)) :
    EqAt H f g ((terminal N m).or (terminal N n)) := by
  by_cases ne : m = n
  · subst n
    exact d.subEq (.arr (fun _ _ h => h.elim id id) (Fx.le_none _))
  exact meet_of_numerals d e fun δ => ⟨δ.2, m, n, ne, fun _ h => h, fun _ h => h⟩

end SSA.RootedMeet.Proofs
