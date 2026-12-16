module

public import Silmaril.SSA.BaseS7.Defs
import Silmaril.Proofs.SSA.BaseS7.Observe
import Silmaril.Proofs.SSA.BaseS7.Ghost

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseS7.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard RuleCorrespondence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => baseSpecs N
local macro "ok" : term => `(by unfold Regular; decide)

variable (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
  {u t : RTm (model N) Γ l .reg} {μ : Mode} {c : Rule}

private theorem any_wk (B : sig.Ty) : (ptAny (𝔸 := N) a).wk (A := B) = ptAny a.wk := by
  ext ⟨γ, x⟩ w
  change (∃ y, w = Heap.single ((model N).val a γ) y) ↔ ∃ y, w = Heap.single ((model N).val a.wk (γ, x)) y
  rw [Model.val_wk']

private theorem val_wk (B : sig.Ty) : (pt (𝔸 := N) a v).wk (A := B) = pt a.wk v.wk := by
  ext ⟨γ, x⟩ w
  change w ∈ (pt a v).sat γ ↔ _
  rw [mem_pt, mem_pt, Model.val_wk', Model.val_wk']

private theorem drop_wk (r : RTm (model N) (.unit :: Γ) l .reg) (B : sig.Ty) :
    (RTm.exhale .unit (ptAny a).wk r).wk (A := B) = .exhale .unit (ptAny a.wk).wk (r.ren Ren.wk.lift) := by
  change RTm.exhale _ ((ptAny a).wk.ren Ren.wk.lift) _ = _
  rw [skip_pred, ← Assn.wk_eq_ren, any_wk a B]

private theorem put_wk (r : RTm (model N) Γ l .reg) (B : sig.Ty) :
    (RTm.op SEOp.write (.pair a v) r.wk).wk (A := B) = .op SEOp.write (.pair a.wk v.wk) r.wk.wk := by
  change RTm.op _ _ (r.wk.ren Ren.wk.lift) = _
  rw [skip_term]
  rfl

private theorem alloc_wk (r : RTm (model N) (.base .loc :: Γ) l .reg) (B : sig.Ty) :
    (RTm.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)).wk (A := B) =
      .new (.inhale .unit (pt (.var .z) v.wk.wk).wk (r.ren Ren.wk.lift).wk) := by
  change RTm.new (.inhale .unit ((pt (.var .z) v.wk).wk.ren Ren.wk.lift.lift)
    (r.wk.ren Ren.wk.lift.lift)) = _
  rw [skip_term, skip_pred]
  congr 3
  ext ⟨⟨γ, x⟩, y⟩ w
  simp only [Assn.ren, Assn.map, mem_pt]
  rw [Model.renEnv_lift, Model.renEnv_wk, Model.val_wk', Model.val_wk', Model.val_wk',
    Ref.val_var_z, Ref.val_var_z]

private theorem move_wk (z : Move m u t) (B : sig.Ty) : Move m (u.wk (A := B)) t.wk := by
  cases z with
  | readObserve => rw [wk_observe]; exact .readObserve _ _
  | observeRead => rw [wk_observe]; exact .observeRead _ _
  | freeExhale => rw [drop_wk]; exact .freeExhale _ _
  | exhaleFree a r hr =>
    rw [drop_wk]
    refine .exhaleFree _ _ ?_
    cases r <;> exact hr
  | writeRefill a v r => rw [put_wk, exchange_wk, any_wk a B, val_wk a v B]; exact .writeRefill _ _ _
  | refillWrite a v r => rw [put_wk, exchange_wk, any_wk a B, val_wk a v B]; exact .refillWrite _ _ _
  | allocNew => rw [alloc_wk]; exact .allocNew _ _
  | newAlloc => rw [alloc_wk]; exact .newAlloc _ _

private theorem det (γ : (model N).env Γ) : ((ptAny a).wk (A := .unit) |>.fam γ).Determinate := by
  rw [fam_ptAny_wk]
  exact ptAnyF_determinate _

private theorem free_intro (r : RTm (model N) (.unit :: Γ) l .reg) {F : Assn (model N) Γ}
    (h : Der G E (.reg m L.wk r F.wk ε)) :
    Der G E (.reg m L (.op SEOp.free a r) ((ptAny a).star F) Fx.none) := by
  refine loose (Der.op (𝓔 := E) (Sg := G) (f := SEOp.free) (ε := ε) (F := F) a .unit (.conseq h ?_))
  rintro γ w ⟨_, f, rfl, hf, hj⟩
  rwa [join_func (join_comm hj) (join_emp f)]

private theorem free_rev (r : RTm (model N) (.unit :: Γ) l .reg)
    (guard : μ = .tot → ¬ BasePreservation.Expansion.startsInhale r) (hm : Mode.Below μ m)
    (hc : c.isStr = false) (h : Step G E (On G E Regular) c (.reg m L (.exhale .unit (ptAny a).wk r) P ε)) :
    Der G E (.reg μ L (.op SEOp.free a r) P Fx.none) := by
  cases h with
  | exhale e _ d =>
    exact free_intro a _ (toMode_reg (.conseq (toDer d) (fun _ _ x => ⟨x, rfl⟩)) hm)
  | refillTotal e _ _ d =>
    cases μ with
    | tot => exact (guard rfl trivial).elim
    | part =>
      exact free_intro a _ (.inhale (𝓔 := E) (ε := Fx.none)
        (.conseq (.forgetReg (loose (toDer d))) (fun _ _ x => ⟨x, rfl⟩)))
  | _ => exact absurd hc (by decide)

private theorem write_pre (e : Tm sig .pure Γ .unit) :
    ((G).sp SEOp.write).preAt (.pair a v) e = ptAny a := by
  ext γ w
  change (∃ x, w = Heap.single ((model N).val (.pair a v) γ).1 x) ↔ _
  rw [Model.val]
  rfl

private theorem write_post (e : Tm sig .pure Γ .unit) :
    ((G).sp SEOp.write).postAt (.pair a v) e = (pt a v).wk := by
  ext ⟨γ, x⟩ w
  change w = Heap.single ((model N).val (.pair a v) γ).1 ((model N).val (.pair a v) γ).2 ↔ _
  rw [Model.val]
  rfl

private theorem refill (s : Structural E) {F : Assn (model N) Γ}
    (d : Der G E (.reg m L t ((pt a v).star F) ε)) :
    Der G E (.reg m L (.exhale .unit (ptAny a).wk (.inhale .unit (pt a v).wk.wk t.wk.wk))
      ((ptAny a).star F) Fx.none) := by
  cases m with
  | tot => exact loose (ResourceLaws.derive_refill a v G d)
  | part =>
    refine loose (.exhale (𝓔 := E) (ε := Fx.none.both ε) .unit (det a)
      (.inhale (𝓔 := E) (ε := ε) (.conseq (unit_wk s (unit_wk s d)) ?_)))
    exact fun _ _ ⟨p, f, hp, hf, hj⟩ => ⟨p, f, hp, hf.1, hj⟩

private theorem alloc_post (e : Tm sig .pure Γ .unit) :
    ((G).sp SEOp.alloc).postAt v e = pt (.var .z) v.wk := by
  ext ⟨γ, x⟩ w
  rw [mem_pt, Ref.val_var_z, Model.val_wk']
  rfl

private theorem alloc_intro (r : RTm (model N) (.base .loc :: Γ) l .reg)
    (h : Der G E (.reg m L.wk r (((pt (.var .z) v.wk).star P.wk).and .fresh) ε)) :
    Der G E (.reg m L (.op SEOp.alloc v r) P Fx.none) := by
  rw [← alloc_post v .unit] at h
  refine .conseq (loose (Der.opFresh (𝓔 := E) (Sg := G) (f := SEOp.alloc) (ε := ε) v .unit rfl h)) ?_
  exact fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩

private theorem alloc_rev (s : Structural E) (r : RTm (model N) (.base .loc :: Γ) l .reg)
    (hc : c.isStr = false) (h : Step G E (On G E Regular) c
      (.reg m L (.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)) P ε)) :
    Der G E (.reg m L (.op SEOp.alloc v r) P Fx.none) := by
  cases h with
  | new d =>
    have x := take_unit (regular_gen s d) (pt (.var .z) v.wk) rfl
    refine alloc_intro v r (.conseq x ?_)
    exact fun _ _ ⟨⟨p, f, hp, hf, hj⟩, ha⟩ => ⟨p, f, hp, ⟨hf, ha⟩, hj⟩
  | newInhaleTotal _ d => exact alloc_intro v r (unbind (loose (toDer d)))
  | _ => exact absurd hc (by decide)

private theorem new_intro (s : Structural E) (r : RTm (model N) (.base .loc :: Γ) l .reg)
    (h : Der G E (.reg m L.wk r (((pt (.var .z) v.wk).star P.wk).and .fresh) ε)) :
    Der G E (.reg m L (.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)) P Fx.none) := by
  have d := unit_wk s h
  cases m with
  | tot => exact loose (.newInhaleTotal (𝓔 := E) (ε := ε) (ResourceLaws.fresh_room v) d)
  | part =>
    refine loose (.new (𝓔 := E) (ε := Fx.none.both ε) (.inhale (𝓔 := E) (ε := ε) (.conseq d ?_)))
    exact fun _ _ ⟨p, f, hp, ⟨hf, ha⟩, hj⟩ => ⟨⟨p, f, hp, hf, hj⟩, ha⟩

private def Action : RTm (model N) Γ l .reg → Prop
  | .op .. => True
  | _ => False

/-- The forward constructions only inspect the final action rule.
Its continuation may use every rule, including active invariance. -/
private theorem action_step (s : Structural E) (hc : c.isStr = false)
    (h : Step G E (Der G E) c (.reg m L u P ε)) (z : Move μ u t) (hu : Action u) :
    Der G E (.reg m L t P Fx.none) := by
  cases z with
  | observeRead | exhaleFree | refillWrite | newAlloc => exact hu.elim
  | readObserve a b =>
    obtain ⟨v, F, δ, rfl, _, hd | ⟨hf, _⟩⟩ := op_inv hc h
    · change Tm sig .pure Γ (.base .val) at v
      rw [read_post a v F] at hd
      have d := Der.observe (Sg := G) (L := L) (r := b) (m := m) (𝓔 := E) (P := pt a.wk (.var .z))
        (F := F) (ε := δ) v (functional a) (by rwa [content])
      rw [content] at d
      exact loose d
    · cases hf
  | freeExhale a r =>
    obtain ⟨e, F, δ, rfl, _, hd | ⟨hf, _⟩⟩ := op_inv hc h
    · refine loose (.exhale (𝓔 := E) (ε := δ) .unit (det a) (.conseq hd ?_))
      exact fun _ w x => ⟨emp, w, rfl, x.1, join_comm (join_emp w)⟩
    · cases hf
  | writeRefill a v r =>
    obtain ⟨e, F, δ, rfl, _, hd | ⟨hf, _⟩⟩ := op_inv hc h
    · change Tm sig .pure Γ .unit at e
      rw [write_post a v e] at hd
      rw [write_pre a v e]
      exact refill a v s (unbind hd)
    · cases hf
  | allocNew v r =>
    obtain ⟨e, F, δ, rfl, _, hd⟩ := op_inv hc h
    change Tm sig .pure Γ .unit at e
    rw [alloc_post v e] at hd
    have body : Der G E (.reg m L.wk r (((pt (.var .z) v.wk).star F.wk).and .fresh) δ) := by
      rcases hd with h | ⟨_, h⟩
      · exact .conseq h (fun _ _ x => x.1)
      · exact h
    refine .conseq (new_intro v s r body) ?_
    rintro γ w ⟨_, f, rfl, hf, hj⟩
    rwa [join_func (join_comm hj) (join_emp f)]

private theorem move_step (s : Structural E) (hr : Regular c) (hc : c.isStr = false)
    (h : Step G E (On G E Regular) c (.reg m L u P ε)) (z : Move μ u t) (hm : Mode.Below μ m) :
    Der G E (.reg μ L t P Fx.none) := by
  by_cases hu : Action u
  · exact toMode_reg (action_step s hc (step_mono (fun _ d => toDer d) h) z hu) hm
  cases z with
  | readObserve | freeExhale | writeRefill | allocNew => exact (hu trivial).elim
  | observeRead a b => exact loose (toMode_reg (toDer ((read_observe a b).mpr (stepOn hr h))) hm)
  | exhaleFree a r guard => exact free_rev a r guard hm hc h
  | refillWrite a v r =>
    obtain ⟨F, rfl, hd⟩ := exchange_inv s (ptAny a) (pt a v) hc h
    rw [← write_pre a v .unit]
    refine loose (Der.op (Sg := G) (𝓔 := E) (f := SEOp.write) (ε := Fx.none) (.pair a v) .unit ?_)
    rw [write_post a v .unit]
    exact unit_wk s (toMode_reg hd hm)
  | newAlloc v r => exact toMode_reg (alloc_rev v s r hc h) hm

private theorem move_gen {ε : (HeapTypicality.effects N).E Γ} (s : Structural E)
    (h : GenReg G Regular (On G E Regular) m L u P ε) (z : Move m u t) :
    Der G E (.reg m L t P Fx.none) := by
  induction h with
  | rule _ hr hc hs hm hl hp _ => exact .conseq (.narrowReg (move_step s hr hc hs z hm) hl) hp
  | or _ _ hp ih ik => exact .conseq (.or (ih z) (ik z)) hp
  | ex _ hp ih => exact .conseq (.exReg (𝓔 := E) (ε := Fx.none) (ih (move_wk z _))) hp
  | bot hp => exact .conseq (loose .bot) hp

private theorem move_eq (z : Move μ u t) {δ : Fx}
    (a : Der G E (.reg m L u P ε)) (b : Der G E (.reg m L t P δ)) :
    Der G E (.eqReg L u t P) := by
  cases z with
  | readObserve => exact derive (.readObserve _ _) a b
  | observeRead => exact .symmReg (derive (.readObserve _ _) b a)
  | freeExhale => exact derive (.freeExhale _ _) a b
  | exhaleFree => exact .symmReg (derive (.freeExhale _ _) b a)
  | writeRefill => exact derive (.writeRefill _ _ _) a b
  | refillWrite => exact .symmReg (derive (.writeRefill _ _ _) b a)
  | allocNew => exact derive (.allocNew _ _) a b
  | newAlloc => exact .symmReg (derive (.allocNew _ _) b a)

private def Forward : Judg (model N) E → Prop
  | .reg m L u P ε => ∀ {ν t}, Move ν u t → Action u → Der G E (.reg m L t P ε)
  | _ => True

private theorem recover (z : Move μ u t) (d : Der G E (.reg m L u P ε))
    (b : Der G E (.reg m L t P Fx.none)) : Der G E (.reg m L t P ε) :=
  .eqEffectReg b (.symmReg (move_eq z d b)) (toMode_reg d (Mode.Below.part _))

/-- Restore the grade at the instruction, before traversing roInv.
At eqEffectReg retain the old witness via transitivity. -/
private theorem forward (s : Structural E) {j : Judg (model N) E} (d : Der G E j) : Forward j := by
  induction d with
  | op v e d _ =>
    intro ν t z hu
    exact recover z (.op v e d) (action_step s rfl (.op v e d) z hu)
  | opFresh v e hf d _ =>
    intro ν t z hu
    exact recover z (.opFresh v e hf d) (action_step s rfl (.opFresh v e hf d) z hu)
  | eqEffectReg d e w ih _ _ =>
    intro ν t z hu
    have b := ih z hu
    exact .eqEffectReg b (.transReg (.symmReg (move_eq z d b)) e) w
  | conseq _ hp ih => exact fun z hu => .conseq (ih z hu) hp
  | narrowReg _ hl ih => exact fun z hu => .narrowReg (ih z hu) hl
  | or _ _ ih ik => exact fun z hu => .or (ih z hu) (ik z hu)
  | exReg _ ih =>
    intro ν t z hu
    refine .exReg (ih (move_wk z _) ?_)
    cases z <;> exact hu
  | bot => exact fun _ _ => .bot
  | frameReg _ F ih => exact fun z hu => .frameReg (ih z hu) F
  | subEffectReg _ he ih => exact fun z hu => .subEffectReg (ih z hu) he
  | thenReg _ δ ih => exact fun z hu => .thenReg (ih z hu) δ
  | roInv _ hr U F δ ih => exact fun z hu => .roInv (ih z hu) hr U F δ
  | forgetReg _ ih => exact fun z hu => .forgetReg (ih z hu)
  | _ => first | exact trivial | exact fun _ hu => hu.elim

theorem action {f : sig.EOp} {w : Tm sig .pure Γ (sig.esrc f)} {r : RTm (model N) (sig.etrg f :: Γ) l .reg}
    (z : Move m (.op f w r) t) (h : Der G E (.reg m L (.op f w r) P ε)) :
    Der G E (.reg m L t P ε) ∧ Der G E (.eqReg L (.op f w r) t P) := by
  obtain ⟨s⟩ := heap_structural N
  have b := forward s h z trivial
  exact ⟨b, move_eq z h b⟩

theorem move (z : Move m u t) (h : On G E NoInv (.reg m L u P ε)) :
    Der G E (.reg m L t P ε) ∧ Der G E (.eqReg L u t P) := by
  obtain ⟨s⟩ := heap_structural N
  have d := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  have b := move_gen s (regular_gen s d) z
  have a := toDer h
  have eq := move_eq z a b
  exact ⟨.eqEffectReg b (.symmReg eq) (toMode_reg a (Mode.Below.part _)), eq⟩

private theorem same_gen {ε : (HeapTypicality.effects N).E Γ}
    (h : GenReg G Regular (On G E Regular) m L u P ε) (ht : u = .op SEOp.write (.pair a v) t.wk) :
    Der G E (.reg m L t (P.and ((pt a v).star .top)) Fx.none) := by
  induction h with
  | rule _ _ hc hs hm hl hp _ =>
    subst_vars
    obtain ⟨e, F, _, rfl, _, hd | ⟨hf, _⟩⟩ := op_inv hc hs
    · rw [write_pre a v e] at hp
      rw [write_post a v e] at hd
      have d := unbind (P := (pt a v).star F) (loose (toDer hd))
      refine .conseq (.narrowReg (toMode_reg d hm) hl) ?_
      rintro γ w ⟨hw, p, f, hv, _, hj⟩
      obtain ⟨q, g, hq, hg, hk⟩ := hp γ hw
      have eq := det a γ (a₁ := PUnit.unit) (a₂ := PUnit.unit)
        (join_comm hj) (join_comm hk) ⟨_, hv⟩ hq
      exact ⟨p, f, hv, eq.2.symm ▸ hg, hj⟩
    · cases hf
  | or _ _ hp ih ik =>
    refine .conseq (.or (ih a v ht) (ik a v ht)) ?_
    exact fun γ _ h => (hp γ h.1).imp (fun x => ⟨x, h.2⟩) (fun x => ⟨x, h.2⟩)
  | ex _ hp ih =>
    subst_vars
    have d := ih a.wk v.wk (put_wk a v t _)
    rw [← val_wk] at d
    refine .conseq (.exReg (𝓔 := E) (ε := Fx.none) d) ?_
    intro γ w h
    obtain ⟨x, hx⟩ := hp γ h.1
    exact ⟨x, hx, h.2⟩
  | bot hp => exact .conseq (loose .bot) (fun γ _ h => hp γ h.1)

theorem write_same (hp : P.Entails ((pt a v).star .top))
    (h : On G E NoInv (.reg m L (.op SEOp.write (.pair a v) t.wk) P ε)) :
    Der G E (.reg m L t P ε) ∧ Der G E (.eqReg L (.op SEOp.write (.pair a v) t.wk) t P) := by
  obtain ⟨s⟩ := heap_structural N
  have d := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  have x := same_gen a v (regular_gen s d) rfl
  have y := Der.conseq (P' := P) x (fun γ _ z => ⟨z, hp γ z⟩)
  have e := derive (.writeSame a v t hp) (toDer h) y
  exact ⟨.eqEffectReg y (.symmReg e) (toMode_reg (toDer h) (Mode.Below.part _)), e⟩

theorem insert_write (hp : P.Entails ((pt a v).star .top)) (h : Der G E (.reg m L t P ε)) :
    Der G E (.reg m L (.op SEOp.write (.pair a v) t.wk) P ε) ∧
    Der G E (.eqReg L (.op SEOp.write (.pair a v) t.wk) t P) := by
  obtain ⟨s⟩ := heap_structural N
  let F := rest (pt a v) P
  have post : ((pt a v).star F).Entails P := by
    rintro γ w ⟨p, f, hp, ⟨q, z, hq, hz, hj⟩, hk⟩
    have eq : p = q := hp.trans hq.symm
    rw [← eq] at hj
    rwa [join_func hk (join_comm hj)]
  have y := unit_wk s (.conseq h post)
  have x : Der G E (.reg m L (.op SEOp.write (.pair a v) t.wk) P Fx.none) := by
    refine .conseq (loose (Der.op (𝓔 := E) (Sg := G) (f := SEOp.write) (F := F) (ε := ε)
      (.pair a v) .unit ?_)) ?_
    · rw [write_post a v .unit]; exact y
    · rw [write_pre a v .unit]
      intro γ w hw
      obtain ⟨p, f, hq, _, hj⟩ := hp γ hw
      exact ⟨p, f, ⟨_, hq⟩, ⟨p, w, hq, hw, join_comm hj⟩, hj⟩
  have e := derive (.writeSame a v t hp) x h
  exact ⟨.eqEffectReg x e (toMode_reg h (Mode.Below.part _)), e⟩

end SSA.BaseS7.Proofs
