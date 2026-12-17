module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Reserved
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Defs

/-! # Typing and comparing the observation and write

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

section

variable {m : Mode} {ε : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {t : RTm (model N) (Addr :: Γ) k .reg}

theorem weaken (v : ValidReg m L r P ε) : ValidReg m (L.wk (A := A)) r.wk P.wk ε :=
  Weakening.valid_wk (heapSubst N) (j := .reg m L r P ε) v A

def rest (Q : Assn Md Γ) : Assn Md (Addr :: Γ) where
  sat δ := {h | ∃ w, Join (Heap.single δ.2 (.num 1)) h w ∧ w ∈ Q.sat δ.1}
  smul_mem := by
    rintro π ⟨γ, x⟩ h ⟨w, j, p⟩
    refine ⟨_, ?_, Q.smul_mem π γ w p⟩
    have e := NomSepAlg.join_smul π j
    rw [Heap.smul_single] at e
    exact e

def wr (Γ : Ctx sig) : Tm sig .pure (Addr :: Γ) (sig.esrc .write) :=
  .pair (.var .z) (numT 1)

theorem wr_val (γ : (Md).env Γ) (x : N) :
    (Md).val (wr Γ) (γ, x) = (x, Val.num 1) := by
  rw [wr, val_pair, Model.val_var, val_numT]; rfl

theorem write_tail (u : ValidReg m L r Q ε) :
    ValidReg m L.wk (.op .write (wr Γ) r.wk.wk)
      ((ptAny (.var .z)).star (rest Q)) (Fx.detNb.both ε) := by
  have post : ((((specs N).sp .write).postAt (wr Γ) .unit).star (rest Q).wk).Entails Q.wk.wk := by
    rintro ⟨⟨γ, x⟩, y⟩ w ⟨c, h, p, ⟨w', j, k⟩, f⟩
    change c = Heap.single ((Md).val (wr Γ) (γ, x)).1 ((Md).val (wr Γ) (γ, x)).2 at p
    rw [wr_val] at p
    subst c
    rw [join_func f j]
    exact k
  have g := ValidReg.op Std.equivariant Std.noInvent Heap.w1 ((specs N).sp .write)
    (Std.specs_valid .write) (ro := False) (det := True) False.elim (fun _ => deterministic_write)
    (wr Γ) .unit ((weaken (weaken u)).conseq post)
  apply g.conseq
  apply Assn.star_mono_left
  rintro ⟨γ, x⟩ w ⟨v, p⟩
  refine ⟨v, ?_⟩
  change w = Heap.single ((Md).val (wr Γ) (γ, x)).1 v
  rw [wr_val]
  change w = Heap.single ((Md).val (.var .z) (γ, x)) v at p
  rwa [Model.val_var] at p

theorem functional : ∀ γ, ((a.pick t).fam γ).Functional :=
  fun _ _ _ _ _ _ _ _ _ _ u v => u.2.trans v.2.symm

theorem log_valid (u : ValidReg m L r Q ε)
    (s : ∀ γ w, w ∈ P.sat γ → ∀ x : N, emp ∈ ((a.pick t).fam γ).sat x →
      ∃ v h f, Join (Heap.single x v) h w ∧ Join (Heap.single x (.num 1)) h f ∧ f ∈ Q.sat γ) :
    ValidReg m L (logKey (a.pick t) r) P (Fx.detNb.both ε) := by
  have go (e : Tm sig .pure Γ Addr) :
      ValidReg m L (logKey (a.pick t) r) (((a.pick t).subst e).star P) (Fx.detNb.both ε) := by
    have h : ((((a.pick t).subst e).star P).wk.and (Assn.eqTop e)).Entails
        ((ptAny (.var .z)).star (rest Q)) := by
      rintro ⟨γ, x⟩ w ⟨⟨_, b, ⟨rfl, y⟩, v, j⟩, eq⟩
      change x = (Md).val e γ at eq
      subst x
      obtain ⟨v', h, f, i, j', q⟩ := s γ b v _ ⟨rfl, y⟩
      rw [join_func (join_comm j) (join_emp _)]
      refine ⟨_, _, ⟨v', ?_⟩, ⟨f, j', q⟩, i⟩
      rw [Model.val_var]; rfl
    have g := ValidReg.observe Std.equivariant Std.noInvent Heap.w1 e functional
      ((write_tail u).conseq h)
    exact g.subEffect ⟨fun p => ⟨trivial, p⟩, fun p => ⟨trivial, p⟩, fun p => ⟨trivial, p⟩⟩
  apply (ValidReg.or (go a.d) (go a.z)).conseq
  intro γ w v
  classical
  by_cases ht : a.Hit t γ
  · exact Or.inl ⟨emp, _, ⟨rfl, (ite_eq_left ht).symm⟩, v, join_comm (join_emp w)⟩
  · exact Or.inr ⟨emp, _, ⟨rfl, (ite_eq_right ht).symm⟩, v, join_comm (join_emp w)⟩

open Classical in
theorem log_update (u : ValidReg m L r Q ε)
    (pre : ∀ γ h b w n, h ∈ P.sat γ → (i = none ∨ i = some n) →
      b ∈ (a.cells (some n)).sat γ → Join h b w →
      ∀ c f, c ∈ (a.cells (some (if a.Hit t γ then 1 else n))).sat γ →
      Join h c f → f ∈ Q.sat γ) :
    ValidReg m L (logKey (a.pick t) r) (P.star (a.cells i)) (Fx.detNb.both ε) := by
  apply log_valid u
  rintro γ w ⟨h, b, hp, ⟨n, hi, j⟩, k⟩ x ⟨_, hx⟩
  have go := pre γ h b w n hp hi ⟨n, Or.inr rfl, j⟩ k
  change x = if a.Hit t γ then (a.read γ).2.2 else (a.read γ).2.1 at hx
  by_cases hit : a.Hit t γ
  · rw [ite_eq_left hit] at hx go
    subst x
    obtain ⟨v, m, s⟩ := join_assoc j (join_comm k)
    have hn := Heap.not_mem_right s (show (a.read γ).2.2 ∈ (Heap.single _ _).dom by simp)
    have s' := join_comm (Heap.join_single hn (.num 1))
    obtain ⟨c, m', k'⟩ := join_assoc (join_comm m) (join_comm s')
    exact ⟨_, v, _, s, s', go c _ ⟨1, Or.inr rfl, join_comm m'⟩ k'⟩
  · rw [ite_eq_right hit] at hx go
    subst x
    obtain ⟨v, _, s⟩ := join_assoc (join_comm j) (join_comm k)
    exact ⟨_, v, w, s, s, go b _ ⟨n, Or.inr rfl, j⟩ k⟩

theorem record (u : ValidReg m L r (P.star (a.cells i)) ε)
    (pre : ∀ γ h, h ∈ P.sat γ → (a.read γ).2.1 ∉ h.dom → a.Hit t γ → i = none) :
    ValidReg m L (logKey (a.pick t) r) (P.star (a.cells i)) (Fx.detNb.both ε) := by
  classical
  apply log_update u
  intro γ h b w n hp hi hb j c f hc k
  refine ⟨_, _, hp, ?_, k⟩
  by_cases ht : a.Hit t γ
  · rw [pre γ h hp (a.reserved _ _ hb j).1 ht]
    exact a.loose _ _ hc
  · rw [ite_eq_right ht] at hc
    cases hi with
    | inl e => rw [e]; exact a.loose _ _ hc
    | inr e => rwa [e]

theorem typed_record {v : Tm sig .pure Γ (sig.esrc .alloc)} {t : RTm Md (Addr :: Γ) l .reg}
    (d : Proven (.reg m L (.op .alloc v t) P ε)) (p : a.Permit i m L) :
    ∀ γ h, h ∈ P.sat γ → (a.read γ).2.1 ∉ h.dom → a.Hit t γ → i = none := by
  intro γ h hp hz ht
  by_contra hn
  obtain ⟨hm, hc⟩ := p hn
  subst m
  exact hc γ ((Mark.exposes ht v).force d hp (join_emp _) hz).2

end

variable {m : Mode} {ε δ : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {K : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

variable {U V : Assn (model N) (Addr :: Γ)}

theorem den_log (U : Assn Md (Addr :: Γ)) (r : RTm Md Γ l .reg) (γ : (Md).env Γ) :
    (logKey U r).den γ = Tree.bind ((Md).observe Addr (U.fam γ))
      (fun x => Tree.bind ((Md).act SEOp.write (x, Val.num 1)) (fun _ => r.den γ)) := by
  unfold logKey
  rw [RTm.den]
  congr 1
  funext x
  rw [RTm.den]
  change Tree.bind ((Md).act .write ((Md).val (wr Γ) (γ, x))) _ = _
  rw [wr_val]
  congr 1
  funext y
  rw [RTm.den_wk, RTm.den_wk]

def skip (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) :
    RTm (model N) Γ (.arr .unit) .reg := .app .stoup .unit

theorem skip_valid (Q : Assn Md Γ) : ValidReg .tot (.arr .unit Q.wk .one) (skip N Γ) Q .one :=
  ValidReg.app (ValidLab.stoup _ _) .unit

theorem log_bind (U : Assn Md (Addr :: Γ)) (r : RTm Md Γ l .reg) (γ : (Md).env Γ) :
    (logKey U r).den γ = Tree.bind ((logKey U (skip N Γ)).den γ) (fun _ => r.den γ) := by
  rw [den_log, den_log, Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.bind_assoc]
  congr 1
  funext y
  rw [skip, RTm.den, RTm.den, Tree.ret_bind]

theorem log_agree {t : RTm Md (Addr :: Γ) k .reg}
    (g : AgreeReg r s (P.star (a.cells none))) :
    AgreeReg (logKey (a.pick t) r) (logKey (a.pick t) s) (P.star (a.cells none)) := by
  intro γ
  rw [log_bind (a.pick t) r, log_bind (a.pick t) s]
  let c := logKey (a.pick t) (skip N Γ)
  let K := LTyR.arr .unit (P.star (a.cells none)).wk Fx.one
  have hc : ValidReg .tot K c (P.star (a.cells none)) (Fx.detNb.both .one) :=
    record (skip_valid _) (fun _ _ _ _ _ => rfl)
  exact Machine.Agree.bind (Machine.withGhost_equivariant Std.equivariant)
    (Machine.withGhost_noInvent Std.noInvent Heap.w1) (c.supports_den γ) (c.supports_den γ)
    (fun π h _ => r.supports_den γ π h) (fun π h _ => s.supports_den γ π h)
    (K.supports_post γ) (hc γ).triple (fun _ _ _ _ _ => rfl) (fun _ => g γ)

theorem Keys.same_pick {b c : RTm Md (Addr :: Γ) l .reg} {γ : (Md).env Γ}
    (e : a.Hit b γ ↔ a.Hit c γ) : (a.pick b).fam γ = (a.pick c).fam γ := by
  apply Fam.ext
  funext x
  change (a.pick b).sat (γ, x) = (a.pick c).sat (γ, x)
  simp only [Keys.pick, Keys.destination]
  rw [e]

theorem log_cong {b c : RTm Md (Addr :: Γ) k .reg} (g : AgreeReg r s (P.star (a.cells none)))
    (e : ∀ γ, ((P.star (a.cells none)).sat γ).Nonempty → (a.Hit b γ ↔ a.Hit c γ)) :
    AgreeReg (logKey (a.pick b) r) (logKey (a.pick c) s) (P.star (a.cells none)) := by
  apply (log_agree (t := b) g).trans
  intro γ w h
  rw [den_log, den_log, Keys.same_pick (e γ ⟨w, h⟩)]
  exact fun _ _ _ => rfl

end Proofs

end SSA.BasePreservation.InlineModel
