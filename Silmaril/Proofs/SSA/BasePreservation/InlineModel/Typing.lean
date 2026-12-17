module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Recording

/-! # Total and partial interpretations of the typing rules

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

abbrev Next (c : Rule) (j : Site.J N) :=
  Step (specs N) (HeapTypicality.effects N) (fun j => Proven j ∧ Interpreted j) c j
abbrev Unframed := Rule.NoFrame (fun _ => True)

theorem valid {j : Site.J N} (d : Proven j) : j.Valid :=
  d.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim)

variable {c : Rule}
theorem labels (n : Unframed c) (v : Next c (.lab m L t K)) : Interpreted (.lab m L t K) := by
  intro a i p
  cases v with
  | stoup => exact ValidLab.stoup _ _
  | fst h => exact ValidLab.fst (h.2 a i p)
  | snd h => exact ValidLab.snd (h.2 a i p)
  | pair h g => exact ValidLab.pair (h.2 a i p) (g.2 a i p)
  | top => exact ValidLab.top
  | lam h =>
    have b := h.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star] at b
    exact ValidLab.lam b
  | fix h g =>
    obtain rfl := p.part
    exact ValidLab.fix Std.equivariant Std.noInvent Heap.w1 (h.2 a _ p) (g.2 a _ Keys.permit)
  | sletLab h g =>
    exact ValidLab.slet Std.equivariant Std.noInvent Heap.w1 (h.2 a i p) (g.2 a i (p.follow (valid h.1)))
  | subLab h sub => exact (h.2 a i p).sub (sub.star _).sound
  | narrowLab h sub => exact ValidLab.narrow Std.equivariant (h.2 a i (p.narrow sub)) (sub.star _).sound
  | meet h g =>
    rw [LTyR.meet_star]
    exact ValidLab.meet (h.2 a i p) (g.2 a i p)
  | exLab h =>
    have b := h.2 a.wk i p.wk
    rw [instrument_wk, Keys.cells_wk, ← LTyR.wk_star] at b
    rw [LTyR.ex_star]
    exact ValidLab.ex Std.noInvent Heap.w1 b
  | frameLab => exact (n.2.2.1 rfl).elim
  | eqEffectLab h e g b =>
    apply lab_grades e (h.2 a i p)
    exact ValidLab.eqEffect Std.equivariant Heap.w1 (h.2 a _ Keys.permit)
      (LTyR.star_set_eq e _) (g.2 a).2.2 (b.2 a _ Keys.permit)
  | thenLab h δ =>
    rw [LTyR.seq_star, LTyR.seq_star]
    exact (h.2 a i p.seq).seq δ
  | forgetLab h =>
    obtain rfl := p.part
    exact (h.2 a none Keys.permit).forget
  | fixTotal ρ u wf h g =>
    have q := p.follow (valid h.1)
    have e := p.follow (valid (.fixTotal ρ u wf h.1 g.1))
    have b := g.2 a.wk i (q.wk.prod (e.lower ρ u))
    rw [instrument_wk, Keys.cells_wk, LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at b
    rw [LTyR.ex_star]
    exact ValidLab.fixTotal Std.equivariant Std.noInvent Heap.w1 ρ u wf (h.2 a i p) b

theorem instrumentOp_valid (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (t : RTm Md (sig.etrg f :: Γ) l .reg)
    (h : Proven (.reg m L (.op f v t) P ((actFx f).both ε))) (p : a.Permit i m L)
    (x : ValidReg m (L.star (a.cells i)) (.op f v (instrument a.wk t))
      (P.star (a.cells i)) ((actFx f).both ε)) :
    ValidReg m (L.star (a.cells i)) (instrument a (.op f v t))
      (P.star (a.cells i)) ((actFx f).both ε) := by
  cases f <;> try exact x
  exact (record x (typed_record h p)).subEffect
    ⟨fun u => ⟨u.1, u⟩, fun u => ⟨u.1, u⟩, fun u => ⟨u.1, u⟩⟩

theorem action (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs N).sp f).G)
    {F : Assn Md Γ} {t : RTm Md (sig.etrg f :: Γ) l .reg}
    (u : ValidReg m L.wk t ((((specs N).sp f).postAt v e).star F.wk) ε) :
    ValidReg m L (.op f v t) ((((specs N).sp f).preAt v e).star F) ((actFx f).both ε) := by
  have r := ValidReg.op Std.equivariant Std.noInvent Heap.w1 ((specs N).sp f)
    (Std.specs_valid f) ((HeapTypicality.effects N).ro_act f v) ((HeapTypicality.effects N).det_act f v) v e u
  exact r.subEffect ⟨id, id, fun x => ⟨trivial, x.2⟩⟩

theorem regions {c : Rule} (n : Unframed c) (v : Next c (.reg m L r P ε)) : Interpreted (.reg m L r P ε) := by
  intro a i p
  cases v with
  | app h v e => exact (ValidReg.app (h.2 a i p) v).subEffect e
  | let_ h =>
    have b := h.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at b
    exact ValidReg.let_ b
  | letpair h =>
    have b := h.2 a.wk.wk i p.wk.wk
    rw [Keys.cells_wk, Keys.cells_wk, ← LTyR.wk_star, ← LTyR.wk_star,
      ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at b
    exact ValidReg.letpair b
  | op v e h =>
    apply instrumentOp_valid _ _ _ (.op v e h.1) p
    have b := h.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at b
    rw [Std.star_assoc]
    exact action _ v e b
  | @opFresh _ _ _ _ f v e _ _ _ hf h =>
    apply instrumentOp_valid _ _ _ (.opFresh v e hf h.1) p
    have b := h.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_assoc_wk_eq Assn.isPure_fresh] at b
    rw [Std.star_assoc]
    have sp : ((specs N).sp f).Valid True := by simpa only [hf] using (Std.specs_valid (𝔸 := N) f)
    have x := ValidReg.opFresh Std.equivariant Std.noInvent Heap.w1 _ sp
      ((HeapTypicality.effects N).ro_act f v) ((HeapTypicality.effects N).det_act f v) v e b
    exact x.subEffect ⟨id, id, fun y => ⟨trivial, y.2⟩⟩
  | case h h' =>
    have b := h.2 a.wk i p.wk
    have b' := h'.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at b
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at b'
    exact ValidReg.case b b'
  | abort v => exact ValidReg.abort v
  | sletReg h g =>
    exact ValidReg.slet Std.equivariant Std.noInvent Heap.w1 (h.2 a i p) (g.2 a i (p.follow (valid h.1)))
  | conseq h sub => exact (h.2 a i p).conseq (Assn.star_mono_left sub _)
  | narrowReg h sub => exact ValidReg.narrow Std.equivariant (h.2 a i (p.narrow sub)) (sub.star _).sound
  | or h g => rw [Assn.or_star_eq]; exact ValidReg.or (h.2 a i p) (g.2 a i p)
  | exReg h =>
    have b := h.2 a.wk i p.wk
    rw [instrument_wk, Keys.cells_wk, ← LTyR.wk_star] at b
    rw [Std.ex_star]
    exact ValidReg.ex Std.noInvent Heap.w1 b
  | bot => rw [Assn.bot_star_eq]; exact ValidReg.bot fun _ => holdsL_empty _ _ _ _
  | frameReg => exact (n.2.1 rfl).elim
  | inhale h =>
    have b := h.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at b
    exact ValidReg.inhale Std.equivariant Std.noInvent Heap.w1 b
  | exhale e hd h =>
    have b := h.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at b
    rw [Std.star_assoc]
    exact ValidReg.exhale Std.equivariant Std.noInvent Heap.w1 e hd b
  | observe e hf h =>
    have b := h.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _)] at b
    rw [Std.star_assoc]
    exact ValidReg.observe Std.equivariant Std.noInvent Heap.w1 e hf b
  | new h =>
    have b := h.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq Assn.isPure_fresh] at b
    exact ValidReg.new Std.equivariant Std.noInvent Heap.w1 b
  | par h g ht gt u =>
    have b := u.2 a.wk.wk i p.wk.wk
    rw [Keys.cells_wk, Keys.cells_wk, ← LTyR.wk_star, ← LTyR.wk_star, Std.star_assoc] at b
    rw [Std.star_assoc]
    exact (ValidReg.par Std.equivariant Heap.w1 (valid h.1) (valid g.1) ht gt b).subEffect
      ⟨And.left, And.left, And.left⟩
  | subEffectReg h sub => exact (h.2 a i p).subEffect sub
  | eqEffectReg h g b =>
    apply reg_grades (h.2 a i p)
    exact ValidReg.eqEffect Std.equivariant Heap.w1 (h.2 a _ Keys.permit)
      (g.2 a).2.2 (b.2 a _ Keys.permit)
  | thenReg h δ => rw [LTyR.seq_star]; exact (h.2 a i p.seq).seq δ
  | roInv h e F' F δ => exact lock_ro (h.2 a _ Keys.permit) e F' F δ i
  | forgetReg h =>
    obtain rfl := p.part
    exact (h.2 a none Keys.permit).forget
  | inhaleTotal hav h =>
    have b := h.2 a.wk i p.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at b
    exact ValidReg.inhaleTotal Std.equivariant Std.noInvent Heap.w1 Std.w2 hav b
  | refillTotal e hd ha h =>
    have b := h.2 a.wk.wk i p.wk.wk
    rw [Keys.cells_wk, Keys.cells_wk, ← LTyR.wk_star, ← LTyR.wk_star,
      ← Assn.and_pure_star_eq (fun _ _ _ hp => hp), Std.star_assoc] at b
    rw [Std.star_assoc]
    exact ValidReg.refillTotal Std.equivariant Std.noInvent Heap.w1 Std.w2 e hd ha b
  | newInhaleTotal ha h =>
    have b := h.2 a.wk.wk i p.wk.wk
    rw [Keys.cells_wk, Keys.cells_wk, ← LTyR.wk_star, ← LTyR.wk_star,
      ← Assn.and_pure_star_eq (fun _ _ _ hp => hp), Std.star_assoc] at b
    exact ValidReg.newInhaleTotal Std.equivariant Std.noInvent Heap.w1 Std.w2 ha b

end Proofs

end SSA.BasePreservation.InlineModel
