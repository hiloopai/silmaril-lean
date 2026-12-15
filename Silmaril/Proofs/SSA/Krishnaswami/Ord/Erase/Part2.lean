module

public import Silmaril.SSA.Krishnaswami.Ord.Erase.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Erase.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

private theorem Val.ren_id' {Γ : Ctx S} {A : S.Ty} : (v : Val S Γ A) → v.ren (Ren.id Γ) = v
  | .var _ => rfl
  | .unit => rfl
  | .pair v w => by simp only [Val.ren, Val.ren_id' v, Val.ren_id' w]
  | .inl v => by simp only [Val.ren, Val.ren_id' v]
  | .inr v => by simp only [Val.ren, Val.ren_id' v]

private theorem Tmr.ren_id' {J : Ctx S} : {Γ : Ctx S} → (τ : Tmr S Γ J) →
    τ.ren (Ren.id J) (Ren.id Γ) = τ
  | _, .br ℓ v => by simp only [Tmr.ren, Val.ren_id']; rfl
  | _, .case v τ₁ τ₂ => by
      simp only [Tmr.ren, Val.ren_id', Ren.lift_id, Tmr.ren_id' τ₁, Tmr.ren_id' τ₂]
  | _, .abort v => by simp only [Tmr.ren, Val.ren_id']

private theorem Blk.ren_id' {J : Ctx S} : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) →
    β.ren (Ren.id J) (Ren.id Γ) = β
  | _, _, .end_ τ => by simp only [Blk.ren, Tmr.ren_id']
  | _, _, .let_ v β => by simp only [Blk.ren, Val.ren_id', Ren.lift_id, Blk.ren_id' β]
  | _, _, .pop p v β => by simp only [Blk.ren, Val.ren_id', Ren.lift_id, Blk.ren_id' β]
  | _, _, .eop f v β => by simp only [Blk.ren, Val.ren_id', Ren.lift_id, Blk.ren_id' β]
  | _, _, .letpair v β => by simp only [Blk.ren, Val.ren_id', Ren.lift_id, Blk.ren_id' β]

private theorem Blk.ren_id_appLift {Γ Δ J : Ctx S} (E : Ctx S) (β : Blk S (E ++ Γ) Δ J) :
    β.ren (Ren.id J) (Ren.appLift E (Ren.id Γ)) = β := by
  rw [Ren.appLift_id, Blk.ren_id']

namespace STree

variable {Γ L : Ctx S}

theorem proof_rooted (t : STree S Γ L) : Rooted t.par := by
  have key : ∀ (n : Nat) {A : S.Ty} (q : At t A), q.depth = n →
      Anc t.par none (some ⟨⟨A, q.idx⟩, trivial⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A q hq
      refine .step ?_
      rw [par_idx]
      cases hp : q.par with
      | none => exact .refl _
      | some p =>
        obtain ⟨B, p⟩ := p
        exact ih p.depth (hq ▸ At.depth_par q p hp) p rfl
  rintro ⟨⟨A, x⟩, hx⟩
  have h : ∀ x' : Var t.N A, x' = x → Anc t.par none (some ⟨⟨A, x'⟩, trivial⟩) →
      Anc t.par none (some ⟨⟨A, x⟩, hx⟩) := by
    rintro _ rfl h
    exact h
  exact h _ (t.idx_pos x) (key _ (t.pos x) rfl)

theorem proof_env_bn_pos (t : STree S Γ L) {A : S.Ty} (x : Var t.N A) {B : S.Ty}
    (y : Var (t.pos x).tree.bnd B) : t.env.bn (t.pos x) y = .bnd (some ⟨A, x⟩) y := by
  have key : ∀ (x' : Var t.N A) (_ : x' = x)
      (hc : Var (t.pos x).tree.bnd B = Var (t.pos x').tree.bnd B),
      (GVar.bnd (some ⟨A, x'⟩) (cast hc y) : GVar Γ t.N t.bndF B) = .bnd (some ⟨A, x⟩) y := by
    rintro x' rfl hc
    rfl
  exact key _ (t.idx_pos x) _

theorem proof_scopeName_some (t : STree S Γ L) {A : S.Ty} (x : Var t.N A) :
    extName (t.pos x).tree.bnd (consName (t.env.pn (t.pos x)) ((t.pos x).vname t.env))
        (t.env.bn (t.pos x))
      = t.iface.scopeName (some ⟨A, x⟩) ((t.pos x).vname t.env) := by
  refine Eq.trans ?_ (scopeName_eq t.iface (some ⟨A, x⟩) _).symm
  refine extName_congr _ ?_ ?_
  · intro B v
    cases v with
    | z => exact congrArg GVar.param (t.idx_pos x)
    | s v => rfl
  · intro B y
    exact t.proof_env_bn_pos x y

theorem proof_exists_der_at (t : STree S Γ L) {A : S.Ty} (x : Var t.N A) :
    t.Good ((t.pos x).info t.env) x := by
  have key : ∀ (s : Pack S) {A : S.Ty} (x : Var t.N A),
      (⟨A :: (t.pos x).scope, (t.pos x).labs, (t.pos x).tree⟩ : Pack S) = s →
      t.Good ((t.pos x).info t.env) x := by
    intro s
    induction s using kid_wf.induction with
    | _ s ih =>
      intro A x hs
      subst hs
      have hsub : ∀ ⦃B : S.Ty⦄ (c : Var (t.pos x).tree.lab B),
          ∃ d : t.iface.Der (fun _ => True) t.par
              (ext (ent (some (⟨A, x⟩ : Lab t.N)) ++ (t.pos x).scope) (t.iface.bnd (some ⟨A, x⟩)))
              (t.iface.scopeName (some ⟨A, x⟩) ((t.pos x).vname t.env))
              ((t.pos x).tree.lab ++ (t.pos x).labs)
              (t.iface.labName (t.pos x).tree.lab (fun _ c => ((t.pos x).child c).idx)
                ((t.pos x).lname t.env))
              (some ⟨⟨B, ((t.pos x).child c).idx⟩, trivial⟩),
            d.reg t.prog = ((t.pos x).tree.kids c).rgn := by
        intro B c
        have h : t.Good ((t.pos ((t.pos x).child c).idx).info t.env) ((t.pos x).child c).idx := by
          refine ih _ ⟨B, c, ?_⟩ _ rfl
          rw [t.pos_idx]
          exact congrArg
            (fun i : Info S (GVar Γ t.N t.bndF) (GLab t.N L) B =>
              (⟨B :: i.scope, i.labs, i.tree⟩ : Pack S))
            (At.info_child (t.pos x) t.env c)
        rw [t.pos_idx, At.info_child, proof_scopeName_some] at h
        exact h
      choose sub hsub using hsub
      refine ⟨Iface.Der.dom (P := t.iface) (keep := fun _ => True) (par := t.par)
        (Γs := (t.pos x).scope) (νΓ := (t.pos x).vname t.env) (Ks := (t.pos x).labs)
        (νK := (t.pos x).lname t.env) (some ⟨⟨A, x⟩, trivial⟩) (t.pos x).tree.lab
        (fun _ c => ((t.pos x).child c).idx) (fun _ _ => trivial) ?_ ?_ ?_
        (Ren.id _) (fun _ _ => rfl) (Ren.id _) (fun _ _ => rfl) sub, ?_⟩
      · intro B c
        rw [par_idx, At.par_child]
        exact congrArg
          (fun y : Var t.N A => some (⟨⟨A, y⟩, trivial⟩ : t.iface.KLab fun _ => True))
          (t.idx_pos x)
      · intro B c c' h
        exact At.child_inj _ (At.idx_inj h)
      · rintro ⟨⟨B, y⟩, hy⟩ hb
        have hb' : (t.pos y).par.map (fun p => (⟨⟨p.1, p.2.idx⟩, trivial⟩ :
            t.iface.KLab fun _ => True)) = some ⟨⟨A, x⟩, trivial⟩ := hb
        cases hp : (t.pos y).par with
        | none =>
          rw [hp] at hb'
          cases hb'
        | some p =>
          obtain ⟨A', p⟩ := p
          rw [hp] at hb'
          cases hb'
          obtain ⟨c, hc⟩ := At.par_some _ p hp
          show ∃ c : Var (t.pos p.idx).tree.lab B, ((t.pos p.idx).child c).idx = y
          rw [t.pos_idx]
          exact ⟨c, hc ▸ t.idx_pos y⟩
      · have hk : (fun (B : S.Ty) (c : Var (t.pos x).tree.lab B) => (sub c).reg t.prog) =
            fun B c => ((t.pos x).tree.kids c).rgn := by
          funext B c
          exact hsub c
        simp only [Iface.Der.reg]
        show (fun b' : Blk S (A :: (t.pos x).scope) (t.pos x).tree.bnd
              ((t.pos x).tree.lab ++ (t.pos x).labs) =>
            b'.lets.plug (.wh (t.pos x).tree.lab b'.tmr.rgn fun B c => (sub c).reg t.prog))
            ((t.pos x).tree.blk.ren (Ren.id _) (Ren.appLift [A] (Ren.id _))) = (t.pos x).tree.rgn
        rw [Blk.ren_id_appLift, hk, STree.rgn_eq]
  exact key _ x rfl

theorem proof_exists_der (t : STree S Γ L) :
    ∃ d : t.iface.Der (fun _ => True) t.par Γ t.iface.inpName L t.iface.exitName none,
      d.reg t.prog = t.rgn := by
  have hsub : ∀ ⦃B : S.Ty⦄ (c : Var t.lab B),
      ∃ d : t.iface.Der (fun _ => True) t.par
          (ext (ent (none : Option (Lab t.N)) ++ Γ) (t.iface.bnd none))
          (t.iface.scopeName none t.iface.inpName) (t.lab ++ L)
          (t.iface.labName t.lab (fun _ c => (t.root c).idx) t.iface.exitName)
          (some ⟨⟨B, (t.root c).idx⟩, trivial⟩),
        d.reg t.prog = (t.kids c).rgn := by
    intro B c
    have h := t.proof_exists_der_at (t.root c).idx
    rw [t.pos_idx, STree.root_info, scopeName_none] at h
    exact h
  choose sub hsub using hsub
  refine ⟨Iface.Der.dom (P := t.iface) (keep := fun _ => True) (par := t.par) (Γs := Γ)
    (νΓ := t.iface.inpName) (Ks := L) (νK := t.iface.exitName) none t.lab
    (fun _ c => (t.root c).idx) (fun _ _ => trivial) ?_ ?_ ?_
    (Ren.id _) (fun _ _ => rfl) (Ren.id _) (fun _ _ => rfl) sub, ?_⟩
  · intro B c
    rw [par_idx, STree.root_par]
    rfl
  · intro B c c' h
    exact t.root_inj (At.idx_inj h)
  · rintro ⟨⟨B, y⟩, hy⟩ hb
    have hb' : (t.pos y).par.map (fun p => (⟨⟨p.1, p.2.idx⟩, trivial⟩ :
        t.iface.KLab fun _ => True)) = none := hb
    cases hp : (t.pos y).par with
    | none =>
      obtain ⟨c, hc⟩ := At.par_none _ hp
      exact ⟨c, hc ▸ t.idx_pos y⟩
    | some p =>
      rw [hp] at hb'
      cases hb'
  · have hk : (fun (B : S.Ty) (c : Var t.lab B) => (sub c).reg t.prog) =
        fun B c => (t.kids c).rgn := by
      funext B c
      exact hsub c
    simp only [Iface.Der.reg]
    show (fun b' : Blk S Γ t.bnd (t.lab ++ L) =>
        b'.lets.plug (.wh t.lab b'.tmr.rgn fun B c => (sub c).reg t.prog))
        (t.blk.ren (Ren.id _) (Ren.appLift [] (Ren.id _))) = t.rgn
    rw [Blk.ren_id_appLift, hk, STree.rgn_eq]

end STree

end SSA.Ord
