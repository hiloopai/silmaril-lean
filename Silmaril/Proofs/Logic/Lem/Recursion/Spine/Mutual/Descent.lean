module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Defs
import Silmaril.Logic.Lem.Directives.Inline.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Proofs
open Core
open HigherOrder.Mutual (ctx)
variable {n k d : Nat} {F : Fragment} {a b t : Ty n} {Γ : Ctx n d} {g : Guard F a Γ}

theorem lam {u : Term F (Γ.push t) b} (h : (g.push t).Stable u none) :
    g.Stable (.lam u) none := by
  intro T M δ ρ η xs eq ok
  let _ := T
  funext x
  apply h T M δ (ρ.push x) (η.push x) xs
  · unfold Guard.push
    rw [Indreln.Binders.eval_rename]
    exact eq
  · intro i
    exact Fin.cases rfl ok i

theorem smaller {f : Term F Γ (.arr (.list a) b)} (h : g.Stable f (some (.here b)))
    (e : g.Stable g.tail none) : g.Stable (.app f g.tail) none := by
  intro T M δ ρ η xs eq ok
  let _ := T
  have same := e T M δ ρ η xs eq ok
  change f.eval M δ ρ (g.tail.eval M δ ρ) = f.eval M δ η (g.tail.eval M δ η)
  rw [← same, eq]
  exact h T M δ ρ η xs eq ok

variable {T : TypeModel} {M : Model F} {δ : TyEnv n} {S : Signature n k} {p : Positions S a}

theorem at_symm (q : Focus a t) {xs : List (Val δ a)} {f g : Val δ t} (h : q.At xs f g) :
    q.At xs g f := by
  induction q with
  | here => exact h.symm
  | next _ _ ih => exact fun x => ih (h x)

theorem at_trans (q : Focus a t) {xs : List (Val δ a)} {f g j : Val δ t}
    (h : q.At xs f g) (e : q.At xs g j) : q.At xs f j := by
  induction q with
  | here => exact h.trans e
  | next _ _ ih => exact fun x => ih (h x) (e x)

variable (u : Branches F p) (ok : u.Decreases)

include ok in
theorem smaller_eq {f g : Env δ (ctx S)} (x : Val δ a) (xs : List (Val δ a))
    (h : ∀ i, (p i).At xs (f i) (g i)) (i) : u.row M δ f i (x :: xs) = u.row M δ g i (x :: xs) := by
  apply ok i T M δ _ _ xs rfl
  intro j
  refine Fin.cases rfl (fun z => ?_) j
  exact Fin.cases rfl h z

include ok in
theorem equations_iff (f : Env δ (ctx S)) : u.Equations M δ f ↔ f = u.eval M δ := by
  have diag (xs) (i) : (p i).At xs (u.eval M δ i) (u.layer M δ xs i) :=
    (p i).at_diagonal _ xs
  constructor
  · intro eq
    have layers (xs) : ∀ i, (p i).At xs (f i) (u.layer M δ xs i) := by
      induction xs with
      | nil => exact fun i => eq i []
      | cons x xs ih =>
        intro i
        simp only [Branches.layer, ← smaller_eq (M := M) u ok x xs ih i]
        exact eq i (x :: xs)
    funext i
    exact (p i).at_ext fun xs => at_trans _ (layers xs i) (at_symm _ (diag xs i))
  · rintro rfl i (_|⟨x,xs⟩)
    · exact diag [] i
    · rw [smaller_eq u ok x xs (diag xs) i]
      exact diag (x :: xs) i

include ok in
theorem valid_iff (Y : Model S.fragment) : u.Valid M Y ↔ Y = u.model M := by
  refine ⟨fun h => ?_, fun eq => eq.symm ▸ fun _ => (equations_iff u ok _).mpr rfl⟩
  funext sc c
  cases c with
  | fn i => exact funext fun η => congrFun ((equations_iff u ok _).mp (h η)) i

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Proofs
