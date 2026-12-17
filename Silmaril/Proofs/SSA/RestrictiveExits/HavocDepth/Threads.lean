module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Prefix
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Children
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Access

/-! Token transfers preserve the meter. When the test runs a child it
hands the child's final meter to the parent, even if the child was nonlocal. -/

@[expose] public section
noncomputable section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {eager : Bool} {γ : (model 𝔸).env Γ} {z : Frame 𝔸 (.live eager)} {s : State 𝔸} {n : Meter 𝔸}
  {L : LTyR (thr 𝔸).parts Γ l} {P Q : FmlIn (thr 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
  {μ : Mode} {φ ε δ : Fx}
local notation "T" => thr 𝔸

variable {f : Cmd 𝔸 Unit} {t t' : CTm (thr 𝔸) Γ l .reg}

theorem change_type (h : Locks.Change F γ z s f) (i : Holds (.live eager) (.reg μ L t F ε)) :
    Valid L γ z n (total μ) (False ∧ ε.ro) s (seq f fun _ => test (.live eager) t γ n) :=
  Good.seq (Good.mono h (fun _ => trivial) And.left (fun _ _ => id) (fun _ k _ => k.2))
    (fun _ u p => i γ z n u p)

theorem change_eq (h : Locks.Change F γ z s f) (i : Holds (.live eager) (.eqReg false L t t' F)) :
    Equal L γ z s (seq f fun _ => test (.live eager) t γ n) (seq f fun _ => test (.live eager) t' γ n) :=
  ⟨h.safe.seq (fun _ u a => (i rfl γ z n u a).1), h.safe.cong (fun _ u a => (i rfl γ z n u a).2)⟩

variable {c c' : CTm (thr 𝔸) Γ (.arr .unit) .reg} {r r' : CTm (thr 𝔸) (.base .tid :: Γ) l .reg}
  {H : CAssn (thr 𝔸) (.unit :: Γ)}

theorem fork_type (h : Locks.At γ z ((P.assn.star F).sat γ) s)
    (hc : Holds (.live eager) (.reg μ (.arr .unit (H.star Q.wk.assn) φ) c
      ((Ref.obsA T Γ Q.lv ∅).star P.assn) ε))
    (hr : Holds (.live eager) (.reg μ L.wk r ((Ref.handle (.var .z) Q.wk).star F.wk) δ))
    (e : ∀ u ∈ H.sat (γ, ()), u.1 = emp) :
    Valid L γ z n (total μ) False s (test (.live eager) (.fork P Q c r) γ n) := by
  cases eager
  · exact stopped
  · obtain ⟨u, i, j⟩ := h.unframe
    have k := hc γ _ n s (Locks.child j Q.lv)
    simp only [test, Schedule.spawn, Valid]
    apply Good.seq (Good.mono k id False.elim (fun _ _ => id) (fun _ b _ => b))
    rintro ⟨⟨⟩, y⟩ t p
    have l := i.returned (Locks.parent (Q := Q) e p.2)
    have a := prefix_type (σ := .live true) (n := y) (δ := fun _ => y) (π := id) (Locks.completed l) False.elim hr
    exact (a.rebase n).down False.elim

theorem fork_cong (h : Locks.At γ z ((P.assn.star F).sat γ) s)
    (hc : Holds (.live eager) (.eqReg false (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c c' ((Ref.obsA T Γ Q.lv ∅).star P.assn)))
    (hr : Holds (.live eager) (.eqReg false L.wk r r' ((Ref.handle (.var .z) Q.wk).star F.wk))) :
    Equal L γ z s (test (.live eager) (.fork P Q c r) γ n) (test (.live eager) (.fork P Q c' r') γ n) := by
  cases eager
  · exact ⟨fun _ _ _ => False.elim, rfl⟩
  · obtain ⟨u, i, j⟩ := h.unframe
    have k := hc rfl γ _ n s (Locks.child j Q.lv)
    have cont (x : Exit 𝔸 (.arr .unit)) (t : State 𝔸)
        (p : Locks.arrive (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
          γ (u.1, .none) x.1 t) :=
      prefix_eq (σ := .live true) (π := id) (δ := fun _ => x.2) (Locks.completed (a := False)
        (i.returned (Locks.parent (Q := Q) (H := (obsAny T (.unit :: Γ)).sat (γ, x.1))
          (fun _ m => m.1) p.2))) hr
    refine ⟨k.1.seq (fun x t p => (cont x t p).1), ?_⟩
    simp only [test, Schedule.spawn]
    exact (k.1.cong (fun x t p => (cont x t p).2)).trans (by simp only [seq, id_eq, k.2])

end SSA.HeapTest.Depth
