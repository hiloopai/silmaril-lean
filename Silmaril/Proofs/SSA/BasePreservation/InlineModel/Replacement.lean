module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Typing

/-! # Compare total producers separately at each fixed record value

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

namespace Proofs

variable {m : Mode} {ε δ : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {K : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

theorem Keys.fixed (a : Keys Γ) (n : ℕ) : HeapTypicality.Exact (a.cells (N := N) (some n)) := by
  rintro γ w ⟨x, h, j⟩ w' ⟨y, k, l⟩
  obtain rfl := Option.some.inj (h.resolve_left (by simp))
  obtain rfl := Option.some.inj (k.resolve_left (by simp))
  exact join_func j l

theorem fixed_pair (p : HeapTypicality.Exact P) (q : HeapTypicality.Exact Q) :
    HeapTypicality.Exact (P.star Q) := by
  rintro γ _ ⟨_, _, h, k, j⟩ _ ⟨_, _, h', k', j'⟩
  obtain rfl := p γ h h'
  obtain rfl := q γ k k'
  exact join_func j j'

variable {U : Assn (model N) (A :: Addr :: Γ)}

theorem fixed_choice (p : NoChoice U) (q : HeapTypicality.Exact Q) :
    NoChoice (U.star Q.wk.wk) := by
  constructor
  · rintro δ x y _ _ ⟨_, _, h, k, j⟩ ⟨_, _, h', k', j'⟩
    obtain rfl := p.heap δ x y _ _ h h'
    obtain rfl := q δ.1 k k'
    exact join_func j j'
  · rintro δ _ _ _ _ _ x y _ _ ⟨h, _, e, _, _⟩ ⟨h', _, e', _, _⟩
    have t := p.heap δ x y h h' e e'
    subst h'
    exact p.val δ (join_comm (join_emp h)) (join_comm (join_emp h)) e e'

theorem fixed_exit : (freshExit U).star Q.wk = freshExit (U.star Q.wk.wk) := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext h
  rw [freshExit_iff]
  constructor
  · rintro ⟨p, q, u, v, j⟩
    obtain ⟨y, hy, g⟩ := (freshExit_iff γ x p).mp u
    exact ⟨y, hy, p, q, g, v, j⟩
  · rintro ⟨y, hy, p, q, u, v, j⟩
    exact ⟨p, q, (freshExit_iff γ x p).mpr ⟨y, hy, u⟩, v, j⟩

theorem same_producers {b c : RTm Md Γ (.arr A) .reg}
    (h : ValidReg .tot (.arr A (freshExit U) .one) b P ε) (hε : ε.nb)
    (k : ValidReg .tot (.arr A (freshExit U) .one) c P δ) (hδ : δ.nb)
    (p : HeapTypicality.Exact P) (q : NoChoice U) (r : RTm Md (A :: Γ) l .reg) :
    AgreeReg (.slet (.lam r) b) (.slet (.lam r) c) P := by
  have hs : Function.Surjective (Md).ofName := fun x => ⟨x, rfl⟩
  have g := AgreeReg.replace Std.equivariant Std.noInvent Heap.w1 hs h hε p q r (F := .emp)
  have f := AgreeReg.replace Std.equivariant Std.noInvent Heap.w1 hs k hδ p q r (F := .emp)
  rw [Std.star_emp] at g f
  exact g.trans f.symm

theorem agrees_fixed {c : RTm Md Γ (.arr A) .reg}
    (h : Proven (.reg .tot (.arr A (freshExit U) .one) c P ε))
    (g : Interpreted (.reg .tot (.arr A (freshExit U) .one) c P ε))
    (hε : ε.nb) (p : HeapTypicality.Exact P) (q : NoChoice U)
    (a : Keys Γ) (n : ℕ) (r : RTm Md (A :: Γ) l .reg) :
    AgreeReg (.slet (.lam r) (instrument a c)) (.slet (.lam r) c) (P.star (a.cells (some n))) := by
  have e := g a (some n) (fun _ => ⟨rfl, a.clear_replace q⟩)
  have v := ValidReg.frame Heap.w1 (valid h) (a.cells (some n))
  rw [LTyR.star, fixed_exit] at e v
  exact same_producers e hε v hε (fixed_pair p (Keys.fixed a n)) (fixed_choice q (Keys.fixed a n)) r

theorem agrees_replace {F : Assn Md Γ} {c : RTm Md Γ (.arr A) .reg}
    (h : Proven (.reg .tot (.arr A (freshExit U) .one) c P ε))
    (g : Interpreted (.reg .tot (.arr A (freshExit U) .one) c P ε))
    (hε : ε.nb) (p : HeapTypicality.Exact P) (q : NoChoice U)
    (a : Keys Γ) (r : RTm Md (A :: Γ) l .reg) :
    AgreeReg (.slet (.lam r) (instrument a c)) (statement P U r) ((P.star F).star (a.cells none)) := by
  have e : AgreeReg (.slet (.lam r) (instrument a c)) (.slet (.lam r) c) (P.star (a.cells none)) := by
    rintro γ w ⟨b, v, hb, ⟨n, _, j⟩, f⟩
    exact agrees_fixed h g hε p q a n r γ w ⟨b, v, hb, ⟨n, Or.inr rfl, j⟩, f⟩
  have k := e.frame F
  rw [Std.star_assoc, Std.star_comm (a.cells none), ← Std.star_assoc] at k
  have hs : Function.Surjective (Md).ofName := fun x => ⟨x, rfl⟩
  exact k.trans ((AgreeReg.replace Std.equivariant Std.noInvent Heap.w1 hs (valid h) hε p q r).frame _)

end Proofs

end SSA.BasePreservation.InlineModel
