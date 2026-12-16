module

public import Silmaril.SSA.RefinedConcurrent.Defs

/-!
# Counting reads in the pinned derivation rules

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem weakRead_valid (f : Std.SEOp) : ((weakRead 𝔸).sp f).Valid ((weakRead 𝔸).fresh f) := by
  cases f <;> try exact Std.specs_valid _
  intro a b h hh g w j
  obtain ⟨O, he, hn, hs⟩ := Std.specs_valid (𝔸 := 𝔸) .read a b h hh g w j
  refine ⟨O, he, hn, fun o ho => ?_⟩
  obtain ⟨B, x, h', w', e, d, j', _, s, t⟩ := hs o ho
  exact ⟨B, x, h', w', e, d, j', trivial, s, t⟩

variable {Γ Δ : Ctx Std.sig} {l k : Std.sig.LTy} {P : Std.sig.CTy}
variable {𝓔 : CEffAlg (Std.thr 𝔸)} {Ax : CAx (Std.thr 𝔸)}

private theorem reads_ren (t : CTm (Std.thr 𝔸) Γ l P) (ρ : Ren Γ Δ) : reads (t.ren ρ) = reads t := by
  induction t generalizing Δ <;> try rfl
  case op f _ _ h => cases f <;> simp [reads, CTm.ren, h]
  all_goals rename_i h; exact h _

private theorem grows {a b c : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} (h : Join a b c) :
    a.1.1.dom.card ≤ c.1.1.dom.card := by
  rw [Heap.join_dom h.1.1]
  exact Finset.card_le_card Finset.subset_union_left

private def RegBound (r : CTm (Std.thr 𝔸) Γ l .reg) (Q : CAssn (Std.thr 𝔸) Γ) :=
  ∀ γ w, w ∈ Q.sat γ → reads r ≤ w.1.1.dom.card

private def LabBound (t : CTm (Std.thr 𝔸) Γ l (.lab k)) (M : LTyR (Std.thr 𝔸).parts Γ k) :=
  ∀ γ a w, w ∈ M.at γ a → reads t ≤ w.1.1.dom.card

private def Budget : CJudg (Std.thr 𝔸) 𝓔 → Prop
  | .reg _ _ r Q _ => RegBound r Q
  | .lab _ _ t M => LabBound t M
  | .eqReg _ _ r s Q => RegBound r Q ∧ RegBound s Q
  | .eqLab _ _ t u M => LabBound t M ∧ LabBound u M

private theorem op_bound {f : Std.SEOp} {v : Tm Std.sig .pure Γ (Std.sig.esrc f)}
    {e : Tm Std.sig .pure Γ ((weakRead 𝔸).sp f).G} {F : CAssn (Std.thr 𝔸) Γ}
    {r : CTm (Std.thr 𝔸) (Std.sig.etrg f :: Γ) l .reg}
    (ih : RegBound r ((liftA (Std.thr 𝔸) (((weakRead 𝔸).sp f).postAt v e)).star F.wk)) :
    RegBound (.op f v r) ((liftA (Std.thr 𝔸) (((weakRead 𝔸).sp f).preAt v e)).star F) := by
  cases f <;> try exact fun _ _ _ => Nat.zero_le _
  rintro γ w ⟨p, q, hp, hq, j⟩
  have b := ih (γ, Val.num 0) q ⟨emp, q, ⟨trivial, rfl, rfl⟩, hq, join_comm (join_emp _)⟩
  have hp' : p.1.1 = Heap.single ((Std.model 𝔸).val v γ) ((Std.model 𝔸).val e γ) := hp.1
  show reads r + 1 ≤ w.1.1.dom.card
  have hs : p.1.1.dom.card = 1 := by rw [hp']; exact Finset.card_singleton _
  rw [Heap.join_dom j.1.1, Finset.card_union_of_disjoint j.1.1.1, hs, Nat.add_comm 1]
  exact Nat.add_le_add_right b 1

private theorem frame_r {r : CTm (Std.thr 𝔸) Γ l .reg} {Q F : CAssn (Std.thr 𝔸) Γ}
    (h : RegBound r Q) : RegBound r (Q.star F) := by
  rintro γ w ⟨p, _, hp, _, j⟩
  exact (h γ p hp).trans (grows j)

private theorem frame_l {t : CTm (Std.thr 𝔸) Γ l (.lab k)} {M : LTyR (Std.thr 𝔸).parts Γ k}
    {F : CAssn (Std.thr 𝔸) Γ} (h : LabBound t M) : LabBound t (M.star F) := by
  intro γ a w hw
  rw [LTyR.at_star] at hw
  obtain ⟨p, _, hp, _, j⟩ := hw
  exact (h γ a p hp).trans (grows j)

private theorem exists_r {r : CTm (Std.thr 𝔸) Γ l .reg} {A : Std.sig.Ty}
    {Q : CAssn (Std.thr 𝔸) (A :: Γ)} (h : RegBound r.wk Q) : RegBound r Q.ex := by
  rintro γ w ⟨b, hb⟩
  simpa only [reads_ren] using h (γ, b) w hb

private theorem change_fx {t : CTm (Std.thr 𝔸) Γ l (.lab k)} {M N : LTyR (Std.thr 𝔸).parts Γ k}
    (he : M.set Fx.none = N.set Fx.none) (h : LabBound t M) : LabBound t N := by
  intro γ a w hw
  rw [← LTyR.at_eq_of_set_eq he] at hw
  exact h γ a w hw

set_option maxHeartbeats 1200000 in
private theorem budget {j : CJudg (Std.thr 𝔸) 𝓔} (d : CDer (weakRead 𝔸) 𝓔 Ax j) : Budget j := by
  induction d
  all_goals try assumption
  case app v _ ih => exact fun γ w hw => ih γ _ w hw
  case lam ih => exact fun γ a w hw => ih (γ, a) w hw
  case subLab h ih => exact fun γ a w hw => ih γ a w (h.sound.1 γ a hw)
  case meet h g =>
    intro γ a w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ a w) (g γ a w)
  case frameLab h => exact frame_l h
  case exLab h =>
    intro γ a w hw
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    simpa only [reads_ren] using h (γ, b) a w hb
  case thenLab h =>
    intro γ a w hw
    rw [LTyR.at_seq] at hw
    exact h γ a w hw
  case eqEffectLab _ he _ _ h _ _ => exact change_fx he h
  case bot => exact fun _ _ h => h.elim
  case conseq hp h => exact fun γ w hw => h γ w (hp γ hw)
  case or h g => exact fun γ w hw => hw.elim (h γ w) (g γ w)
  case frameReg h => exact frame_r h
  case roInv h =>
    rintro γ w ⟨p, _, hp, _, j⟩
    exact (h γ p hp.1).trans (grows j)
  case exReg h => exact exists_r h
  case opFresh f v e F r ε hf _ ih =>
    cases f <;> try exact fun _ _ _ => Nat.zero_le _
    cases hf
  case op ih => exact op_bound ih
  case congOp ih => exact ⟨op_bound ih.1, op_bound ih.2⟩
  case congOpFresh f v e F r s hf _ ih =>
    cases f <;> try exact ⟨fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
    cases hf
  case congLam h => exact ⟨fun γ a w hw => h.1 (γ, a) w hw, fun γ a w hw => h.2 (γ, a) w hw⟩
  case congApp h => exact ⟨fun γ w hw => h.1 γ _ w hw, fun γ w hw => h.2 γ _ w hw⟩
  case symmReg h => exact ⟨h.2, h.1⟩
  case symmLab h => exact ⟨h.2, h.1⟩
  case transReg h g => exact ⟨h.1, g.2⟩
  case transLab h g => exact ⟨h.1, g.2⟩
  case eqConseq he h => exact ⟨fun γ w hw => h.1 γ w (he γ hw), fun γ w hw => h.2 γ w (he γ hw)⟩
  case eqOr h g => exact ⟨fun γ w hw => hw.elim (h.1 γ w) (g.1 γ w), fun γ w hw => hw.elim (h.2 γ w) (g.2 γ w)⟩
  case eqEx h => exact ⟨exists_r h.1, exists_r h.2⟩
  case eqBot => exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  case eqFrameReg h => exact ⟨frame_r h.1, frame_r h.2⟩
  case eqFrameLab h => exact ⟨frame_l h.1, frame_l h.2⟩
  case eqSubLab he h =>
    exact ⟨fun γ a w hw => h.1 γ a w (he.sound.1 γ a hw), fun γ a w hw => h.2 γ a w (he.sound.1 γ a hw)⟩
  case effLab he h => exact ⟨change_fx he h.1, change_fx he h.2⟩
  case fixUnique h => exact ⟨h.1, fun _ _ _ _ => Nat.zero_le _⟩
  all_goals try apply And.intro
  all_goals first | assumption | exact fun _ _ _ => Nat.zero_le _ | exact fun _ _ _ _ => Nat.zero_le _

/-- A typing at a state requires enough cells for each consecutive read. -/
theorem read_bound {r : CTm (Std.thr 𝔸) Γ l .reg} {μ : Mode} {Q : CAssn (Std.thr 𝔸) Γ}
    {L : LTyR (Std.thr 𝔸).parts Γ l} {ε : 𝓔.E Γ}
    (h : CDer (weakRead 𝔸) 𝓔 Ax (.reg μ L r Q ε))
    {γ : (Std.model 𝔸).env Γ} {z : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} (hz : z ∈ Q.sat γ) :
    reads r ≤ z.1.1.dom.card :=
  budget h γ z hz

private theorem jump_type (μ : Mode) (v : Tm Std.sig .pure Γ (.base .loc)) :
    CDer (weakRead 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr .unit .top Fx.one)
      (readJump v) (owned v) Fx.one) := by
  have h : CDer (weakRead 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr .unit .top Fx.one)
      (readJump v) ((owned v).star .emp) (Fx.one.both Fx.one)) := by
    refine .op (𝓔 := Std.eff 𝔸) (Sg := weakRead 𝔸) μ (f := Std.SEOp.read) (ε := Fx.one) v (Std.numT 0) ?_
    exact .conseq _ (.app _ (.stoup _) .unit (Fx.one_le _)) (fun _ _ _ => trivial)
  rw [Std.star_emp] at h
  exact .subEffectReg _ h (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))

private theorem singleton_owned :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let Q := owned (𝔸 := 𝔸) v
    ∃ γ z, z ∈ Q.sat γ ∧ z.1.1.dom.card = 1 := by
  intro v Q
  obtain ⟨a⟩ := (inferInstance : Nonempty 𝔸)
  let z : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸) := ((Heap.single a (.num 0), emp), emp)
  have hz : z ∈ Q.sat (PUnit.unit, a) := by
    refine ⟨?_, rfl, rfl⟩
    simp [z, v, Std.pt, Std.numT, Ref.Model.val, Ref.Model.var, Std.pop]
  exact ⟨_, z, hz, Finset.card_singleton a⟩

/-- With valid triples and no custom equations, unrestricted (S4) fails
    even from two total typings. The result cannot be typed at any effect. -/
theorem stoup_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := weakRead 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    ∃ M ε, CDer Sg 𝓔 Ax (.reg .tot M r Q ε) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ δ, ¬ CDer Sg 𝓔 Ax (.reg μ L (r.ssubst t) Q δ)) ∧
      (∀ b s, ¬ CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) s Q)) := by
  intro v T Sg 𝓔 Ax L r t Q
  have hr := jump_type (Ax := Ax) .tot v
  have hr' := CDer.roInv .tot hr trivial Q .emp Fx.one
  refine ⟨_, _, .conseq _ hr' ?_, ?_, ?_⟩
  · exact fun _ p hp => ⟨p, emp, ⟨hp, hp⟩, rfl, join_emp p⟩
  · have ht := jump_type (Ax := Ax) .tot (v.wk (B := .unit))
    refine .subLab .tot (.lam .tot ht) (.arr ?_ (Fx.one_le _))
    rintro ⟨γ, a⟩ z ⟨p, b, ⟨_, hp⟩, rfl, j⟩
    obtain rfl := join_func j (join_emp p)
    change z ∈ (liftA (Std.thr 𝔸) (Std.pt (.var (.s .z)) (Std.numT 0))).sat (γ, a)
    rw [← Std.pt_wk_num]
    exact hp
  · obtain ⟨γ, z, hz, hc⟩ := singleton_owned (𝔸 := 𝔸)
    have bad : ¬ RegBound (r.ssubst t) Q := by
      intro hb
      have b := hb _ z hz
      rw [hc] at b
      exact (by decide : ¬ 2 ≤ 1) b
    exact ⟨fun _ _ h => bad (budget h), fun _ _ h => bad (budget h).1⟩

/-- Abstracting the first read refutes the label version as well. -/
theorem label_stoup_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := weakRead 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    let u := CTm.lam (A := .unit) r.wk
    ∃ M φ, CDer Sg 𝓔 Ax (.lab .tot M u (.arr .unit Q.wk φ)) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ ψ, ¬ CDer Sg 𝓔 Ax (.lab μ L (u.ssubst t) (.arr .unit Q.wk ψ))) ∧
      (∀ b s ψ, ¬ CDer Sg 𝓔 Ax (.eqLab b L (u.ssubst t) s (.arr .unit Q.wk ψ))) := by
  intro v T Sg 𝓔 Ax L r t Q u
  obtain ⟨M, ε, hr, ht, _⟩ := stoup_fails 𝔸
  have hA : CAx.SubstClosed Ax := by intro _ _ _ _ _ _ _ _ h; exact h.elim
  have ha' : CLaw.SubstClosed 𝓔 Ax := CLaw.substClosed @hA
  have hw := CDer.wk_reg (Sg := Sg) (𝓔 := 𝓔) (Ax := Ax) @ha' hr .unit
  refine ⟨M, _, .lam .tot hw, ht, ?_⟩
  obtain ⟨γ, z, hz, hc⟩ := singleton_owned (𝔸 := 𝔸)
  have bad (φ : Fx) : ¬ LabBound (u.ssubst t) (.arr .unit Q.wk φ) := by
    intro hb
    have b := hb γ PUnit.unit z hz
    rw [hc] at b
    exact (by decide : ¬ 2 ≤ 1) b
  exact ⟨fun _ φ h => bad φ (budget h), fun _ _ φ h => bad φ (budget h).1⟩

end SSA.RefinedConcurrent.Proofs
