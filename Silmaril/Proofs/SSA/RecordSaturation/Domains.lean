module

public import Silmaril.Proofs.SSA.RecordSaturation.Exits

public section

namespace SSA.RecordSaturation.Proofs

open Ref

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l k : S.LTy} {Sg : Specs I} {E : EffAlg I}
    {L K : LTyR I Γ l} {M : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

open SepAlg
open Silmaril.SSA.AssertionCompleteness.Pointers (unrestricted)

variable {Y : LTyR I Γ k} {A : S.Ty} {B : LTyR I (A :: Γ) k}

theorem admitted (γ : I.env Γ) (y : I.lab l) (w : W) : w ∈ (unrestricted I Γ l).at γ y := by
  induction l with
  | top => exact y.elim
  | arr => trivial
  | prod _ _ a b => cases y <;> first | apply a | apply b

theorem exits_wk : (exits I Γ l).wk (A := A) = exits I (A :: Γ) l := by
  induction l with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem ex_set (B : LTyR I (A :: Γ) k) : (B.set .none).ex = B.ex.set .none := by
  induction B <;> simp only [LTyR.set, LTyR.ex, *]

theorem contains (M : LTyR I Γ k) (γ : I.env Γ) (x : I.lab k) :
    M.at γ x ⊆ (close M).at γ x := by
  rw [close, LTyR.at_star]
  exact fun w hw => ⟨w, emp, hw, trivial, join_emp w⟩

theorem upward (M : LTyR I Γ k) : Upward (close M) := by
  intro γ x a b w ha hj
  rw [close, LTyR.at_star] at ha ⊢
  obtain ⟨p, f, hp, _, j⟩ := ha
  obtain ⟨g, _, e⟩ := join_assoc j hj
  exact ⟨p, g, hp, trivial, e⟩

theorem close_meet (M Y : LTyR I Γ k) (γ : I.env Γ) (x : I.lab k) :
    (close (M.meet Y)).at γ x = ((close M).meet (close Y)).at γ x := by
  simp only [close, LTyR.at_star, LTyR.at_meet]
  ext w
  constructor
  · rintro ⟨p, f, h | h, hf, j⟩
    · exact .inl ⟨p, f, h, hf, j⟩
    · exact .inr ⟨p, f, h, hf, j⟩
  · rintro (⟨p, f, h, hf, j⟩ | ⟨p, f, h, hf, j⟩)
    · exact ⟨p, f, .inl h, hf, j⟩
    · exact ⟨p, f, .inr h, hf, j⟩

theorem close_ex (B : LTyR I (A :: Γ) k) (γ : I.env Γ) (x : I.lab k) :
    (close B.ex).at γ x = (close B).ex.at γ x := by
  simp only [close, LTyR.at_star, LTyR.at_ex]
  ext w
  constructor
  · rintro ⟨p, f, ⟨y, h⟩, _, j⟩
    exact ⟨y, p, f, h, trivial, j⟩
  · rintro ⟨y, p, f, h, _, j⟩
    exact ⟨p, f, ⟨y, h⟩, trivial, j⟩

theorem restrict (h : ∀ γ x, Y.at γ x ⊆ M.at γ x) : SubD M (Y.set .none) := by
  induction M with
  | top => cases Y; exact .top
  | arr => cases Y; exact .arr (fun δ => h δ.1 δ.2) (Fx.le_none _)
  | prod _ _ a b =>
    cases Y
    exact .prod (a (fun γ x => h γ (.inl x))) (b (fun γ x => h γ (.inr x)))

theorem on_subset (h : ∀ γ x, Y.at γ x ⊆ M.at γ x) (d : Der Sg E (.eqLab L t u M)) :
    Der Sg E (.eqLab L t u Y) :=
  (d.subEq (restrict h)).effEqLab rfl (LTyR.set_set ..)

theorem on_same (h : ∀ γ x, M.at γ x = Y.at γ x) :
    Der Sg E (.eqLab L t u M) ↔ Der Sg E (.eqLab L t u Y) :=
  ⟨on_subset (fun γ x => (h γ x).ge), on_subset (fun γ x => (h γ x).le)⟩

theorem saturated_iff (dt : Der Sg E (.lab .part L t (M.set .none)))
    (du : Der Sg E (.lab .part L u (M.set .none))) :
    Der Sg E (.eqLab L t u M) ↔ Der Sg E (.eqLab (exits I Γ l) t u (close M)) :=
  ⟨fun d => (d.frameEqLab .top).narrowEqLab (exits_sub _),
    fun d => change_exits dt du (on_subset (contains M) d)⟩

end SSA.RecordSaturation.Proofs
