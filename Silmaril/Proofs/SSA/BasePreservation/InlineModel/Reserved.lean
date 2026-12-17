module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Transport

/-! # Propagating noncrossing exits and recovering effect bounds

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

namespace Keys

variable (a : Keys Γ) (i : Option ℕ) (γ : (model N).env Γ) {h : Heap N}

theorem mem_cells : h ∈ (a.cells i).sat γ ↔
    ∃ n : ℕ, (i = none ∨ i = some n) ∧
      Join (Heap.single (a.read γ).2.2 (.num n)) (Heap.single (a.read γ).2.1 (.num 1)) h :=
  Iff.rfl

theorem cells_wk : (a.wk (A := A)).cells i = (a.cells (N := N) i).wk := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  apply Set.ext
  intro h
  change _ ↔ h ∈ (a.cells i).sat γ
  rw [mem_cells, mem_cells, read_wk]

theorem loose : (a.cells (N := N) i).Entails (a.cells none) := by
  intro δ w hw
  obtain ⟨v, _, j⟩ := (a.mem_cells _ _).mp hw
  exact (a.mem_cells _ _).mpr ⟨v, Or.inl rfl, j⟩

theorem reserved {h b w : Heap N} (hb : b ∈ (a.cells i).sat γ) (j : Join h b w) :
    (a.read γ).2.1 ∉ h.dom ∧ (a.read γ).2.2 ∉ h.dom := by
  obtain ⟨_, _, p⟩ := (a.mem_cells _ _).mp hb
  constructor <;> apply Heap.not_mem_right (join_comm j) <;> rw [Heap.join_dom p] <;> simp

variable {a i} {m : Mode} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}

theorem permit : a.Permit none m L := fun e => (e rfl).elim

theorem Permit.wk (h : a.Permit i m L) : (a.wk (A := A)).Permit i m L.wk := by
  intro hn
  obtain ⟨t, h⟩ := h hn
  refine ⟨t, ?_⟩
  rintro ⟨δ, x⟩
  rw [read_wk, LTyR.post_wk]
  exact h δ

theorem Permit.follow {t : RTm Md Γ l (.lab k)} (h : a.Permit i m L)
    (g : ValidLab m L t K) : a.Permit i m K := by
  intro hn
  obtain ⟨hm, hc⟩ := h hn
  subst m
  refine ⟨rfl, fun γ u => hc γ ?_⟩
  exact u.bind (t := t.den γ) (fun x => ⟨_, (t.funSupports_den γ).apply x⟩)
    (L.supports_post γ) (L.supports_post γ) (fun x => (g γ x).1) (fun x => (g γ x).triple)

theorem Permit.sub {M : LTyR Md Γ l} (h : a.Permit i m L)
    (f : ∀ γ, M.post γ ⊆ L.post γ) : a.Permit i m M := fun hn =>
  ⟨(h hn).1, fun γ c => (h hn).2 γ (c.mono (f γ) (f γ))⟩

theorem Permit.prod (h : a.Permit i m L) (h' : a.Permit i m K) :
    a.Permit i m (.prod L K) := by
  intro hn
  refine ⟨(h hn).1, fun γ c => ?_⟩
  obtain ⟨x, u, v, f, g, w, p, q, e⟩ := c
  cases x with
  | inl x => exact (h hn).2 γ ⟨x, u, v, f, g, w, p, q, e⟩
  | inr x => exact (h' hn).2 γ ⟨x, u, v, f, g, w, p, q, e⟩

theorem Permit.lower {M : LTyR Md (A :: Γ) k} (h : a.Permit i m M.ex)
    (ρ : (Md).ty A → (Md).ty A → Prop) (u) :
    a.wk.Permit i m (M.lower ρ u) := by
  apply h.wk.sub
  rintro ⟨γ, y⟩
  rw [LTyR.post_lower, LTyR.post_wk, LTyR.post_ex]
  exact fun _ ⟨x, _, p⟩ => ⟨x, p⟩

theorem visible (v : Tm sig .pure Γ Addr) : (Md).val v γ ∈ supp (𝔸 := N) γ :=
  supp_val v γ (by rw [supp_name]; exact Finset.mem_singleton_self _)

theorem clear_replace (a : Keys Γ) {Q : Assn Md (A :: Addr :: Γ)} (hq : NoChoice Q) :
    a.Clear (.arr A (freshExit Q) .one) :=
  fun δ => no_cross _ hq (visible δ a.z)

end Keys

variable {m : Mode} {ε δ : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {K : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

theorem Keys.Permit.narrow {L' : LTyR Md Γ l} (p : a.Permit i m L') (v : SubD L' L) :
    a.Permit i m L := p.sub (fun γ b u => v.sound.1 γ b.1 u)

theorem Keys.Permit.seq (p : a.Permit i m (L.seq δ)) : a.Permit i m L :=
  p.sub fun γ => by rw [LTyR.post_seq]

theorem Keys.Permit.part (p : a.Permit i .part L) : i = none := by
  by_contra h
  cases (p h).1

namespace Proofs

/-- Combine a mode and postcondition with effect bounds at the same exit grades. -/
theorem grades {D : Finset N} {X : Type} [Nominal N X] {e : X → Fx}
    {c : (Md).T X} {P : Set (Heap N)} {Q R : Set (X × Heap N)} {U : Finset N}
    (hq : Supports (↑U : Set N) Q) (hr : Supports (↑U : Set N) R)
    (he : ∀ (π : FinPerm N) x, e (π • x) = e x)
    (b : (Md).M.HoldsL m ε D c P Q e) (v : (Md).M.HoldsL m δ D c P R e) :
    (Md).M.HoldsL m δ D c P Q e := by
  refine ⟨b.1, fun p hp => ⟨(v.2 p hp).1, fun h hh g w j => ⟨(b.triple h hh g w j).1, ?_⟩⟩⟩
  intro B x w' run
  obtain ⟨B', x', w'', f, k, hf⟩ :=
    run.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant) (supp g ∪ U)
  obtain ⟨y, l, hy⟩ := b.triple.exits hq hh j f hf
  obtain ⟨_, _, _, e'⟩ := (v.2 p hp).2.exits (Fx.supports_restr hr he) hh j f hf
  rw [Finset.disjoint_union_right] at hf
  exact ⟨B', x', y, w'', k, hf.1, ⟨U, Fx.supports_restr hq he, hf.2⟩, l, hy, e'⟩

theorem reg_grades (b : ValidReg m (L.star (a.cells i)) r (P.star (a.cells i)) ε)
    (v : ValidReg m (L.star (a.cells none)) r (P.star (a.cells none)) δ) :
    ValidReg m (L.star (a.cells i)) r (P.star (a.cells i)) δ := by
  intro γ
  have w := v γ
  have eq : (L.star (a.cells none)).fx = (L.star (a.cells i)).fx := by rw [LTyR.fx_star, LTyR.fx_star]
  rw [eq] at w
  apply grades ((L.star (a.cells i)).supports_post γ) ((L.star (a.cells none)).supports_post γ)
    (L.star (a.cells i)).fx_inv (b γ)
  exact w.mono fun _ ⟨h, f, p, q, j⟩ => ⟨h, f, p, a.loose i γ q, j⟩

theorem lab_grades {K' : LTyR Md Γ k} (e : K.set .none = K'.set .none)
    (b : ValidLab m (L.star (a.cells i)) t (K.star (a.cells i)))
    (v : ValidLab m (L.star (a.cells none)) t (K'.star (a.cells none))) :
    ValidLab m (L.star (a.cells i)) t (K'.star (a.cells i)) := by
  intro γ x
  have w := v γ x
  have b' := b γ x
  rw [LTyR.fx_star, LTyR.at_star] at w ⊢
  rw [LTyR.at_star, LTyR.at_eq_of_set_eq e] at b'
  have eq : (L.star (a.cells none)).fx = (L.star (a.cells i)).fx := by rw [LTyR.fx_star, LTyR.fx_star]
  rw [eq] at w
  apply grades ((L.star (a.cells i)).supports_post γ) ((L.star (a.cells none)).supports_post γ)
    (L.star (a.cells i)).fx_inv b'
  exact w.mono fun _ ⟨h, f, p, q, j⟩ => ⟨h, f, p, a.loose i γ q, j⟩

theorem Keys.unique {γ : (Md).env Γ} {h f g b w : Heap N}
    (p : f ∈ (a.cells none).sat γ) (q : b ∈ (a.cells i).sat γ) (u : Join h f w) (v : Join g b w) :
    f = b := by
  obtain ⟨x, _, k⟩ := p
  obtain ⟨y, _, j⟩ := q
  have e := Heap.join_val (join_comm u) (Heap.join_val k (Std.single_val_self _ _))
  have e' := Heap.join_val (join_comm v) (Heap.join_val j (Std.single_val_self _ _))
  have : x = y := Val.num.inj (Option.some.inj (e.symm.trans e'))
  subst y
  exact join_func k j

theorem split_and (a : Keys Γ) (i : Option ℕ) (γ : (Md).env Γ) (A B : Set (Heap N)) :
    star A ((a.cells none).sat γ) ∩ star B ((a.cells i).sat γ) = star (A ∩ B) ((a.cells i).sat γ) := by
  ext w
  constructor
  · rintro ⟨⟨h, f, ph, p, j⟩, ⟨k, g, pk, q, l⟩⟩
    obtain rfl := Keys.unique p q j l
    obtain rfl := join_cancel j l
    exact ⟨_, _, ⟨ph, pk⟩, q, j⟩
  · rintro ⟨h, f, ⟨ph, pk⟩, q, j⟩
    exact ⟨⟨_, _, ph, a.loose i γ q, j⟩, ⟨_, _, pk, q, j⟩⟩

theorem lock_ro (v : ValidReg m (L.star (a.cells none)) r (P.star (a.cells none)) ε) (e : ε.ro)
    (F' F : Assn Md Γ) (δ : Fx) (i : Option ℕ) :
    ValidReg m ((((L.and F').star F).seq δ).star (a.cells i)) r
      (((P.and F').star F).star (a.cells i)) (ε.both δ) := by
  have u := ValidReg.roInv Std.equivariant Heap.w1 v e (F'.star (a.cells i)) F δ
  have pre : (P.star (a.cells none)).and (F'.star (a.cells i)) = (P.and F').star (a.cells i) :=
    Assn.ext fun γ => split_and a i γ _ _
  rw [pre, Std.star_assoc, Std.star_comm (a.cells i), ← Std.star_assoc] at u
  apply ValidReg.narrow Std.equivariant u
  constructor
  · intro γ x
    rw [LTyR.seq_star, LTyR.star_assoc, Std.star_comm F, ← LTyR.star_assoc,
      LTyR.at_seq, LTyR.at_seq, LTyR.at_star, LTyR.at_star, LTyR.at_and, LTyR.at_star,
      LTyR.at_star, LTyR.at_and]
    change star (star _ _ ∩ star _ _) _ ⊆ star (star (_ ∩ _) _) _
    rw [split_and]
  · intro x
    simp only [LTyR.fx_star, LTyR.fx_seq_apply, LTyR.fx_and]
    exact Fx.le_refl _

end Proofs

end SSA.BasePreservation.InlineModel
