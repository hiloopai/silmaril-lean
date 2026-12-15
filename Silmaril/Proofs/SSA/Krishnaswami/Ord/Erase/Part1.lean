module

public import Silmaril.SSA.Krishnaswami.Ord.Erase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Erase.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

theorem SRgn.proof_tree_rgn {Γ L : Ctx S} (β : SRgn S Γ L) : β.tree.rgn = β.rgn := by
  induction β with
  | tmr N τ W ih =>
    simp only [SRgn.tree, STree.rgn, SRgn.rgn, Blk.lets, Blk.tmr, Lets.plug]
    congr 1
    funext A x
    exact ih x
  | let_ v β ih =>
    simp only [SRgn.tree, SRgn.rgn, ← ih]
    generalize β.tree = t
    cases t
    rfl
  | pop p v β ih =>
    simp only [SRgn.tree, SRgn.rgn, ← ih]
    generalize β.tree = t
    cases t
    rfl
  | eop f v β ih =>
    simp only [SRgn.tree, SRgn.rgn, ← ih]
    generalize β.tree = t
    cases t
    rfl
  | letpair v β ih =>
    simp only [SRgn.tree, SRgn.rgn, ← ih]
    generalize β.tree = t
    cases t
    rfl

theorem Var.proof_bindElim_bindIn {A : S.Ty} {α : Sort _} : {C : Ctx S} →
    {f : ∀ ⦃B : S.Ty⦄, Var C B → Ctx S} → (h : ∀ ⦃B : S.Ty⦄ (c : Var C B), Var (f c) A → α) →
    {B : S.Ty} → (c : Var C B) → (x : Var (f c) A) →
    Var.bindElim C f h (Var.bindIn c x) = h c x
  | _ :: _, f, h, _, .z, x =>
      Var.appCases_appL (f .z) (motive := fun _ => α) _ _ x
  | _ :: C, f, h, _, .s c, x => by
      show Var.appCases (f .z) (motive := fun _ => α) _ _ (Var.appR _ _) = _
      rw [Var.appCases_appR]
      exact Var.proof_bindElim_bindIn (f := fun _ c => f (.s c)) (fun _ c y => h (.s c) y) c x

theorem Var.proof_bind_cases {A : S.Ty} : (C : Ctx S) → (f : ∀ ⦃B : S.Ty⦄, Var C B → Ctx S) →
    (x : Var (bind C f) A) → ∃ (B : S.Ty) (c : Var C B) (y : Var (f c) A), x = Var.bindIn c y
  | [], _, x => nomatch x
  | _ :: C, f, x => by
      rcases Var.app_cases (f .z) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨_, .z, y, rfl⟩
      · obtain ⟨B, c, y', rfl⟩ := Var.proof_bind_cases C (fun _ c => f (.s c)) y
        exact ⟨B, .s c, y', rfl⟩

theorem STree.proof_pos_idx : {Γ K : Ctx S} → (t : STree S Γ K) → {A : S.Ty} → (q : At t A) →
    t.pos q.idx = q
  | _, _, _, _, .here c => by
      simp only [STree.pos, At.idx, Var.proof_bindElim_bindIn, At.ofCons]
  | _, _, _, _, .there (kids := kids) c q => by
      simp only [STree.pos, At.idx, Var.proof_bindElim_bindIn, At.ofCons, STree.proof_pos_idx (kids c) q]

theorem STree.proof_idx_pos : {Γ K : Ctx S} → (t : STree S Γ K) → {A : S.Ty} → (x : Var t.N A) →
    (t.pos x).idx = x
  | _, _, .node _ C _ kids, _, x => by
      obtain ⟨B, c, y, rfl⟩ := Var.proof_bind_cases C (fun B c => B :: (kids c).N) x
      cases y with
      | z =>
        simp only [STree.pos, At.idx, Var.proof_bindElim_bindIn, At.ofCons]
        rfl
      | s y =>
        simp only [STree.pos, At.idx, Var.proof_bindElim_bindIn, At.ofCons, STree.proof_idx_pos (kids c) y]
        rfl

theorem STree.proof_root_par {Γ K : Ctx S} (t : STree S Γ K) {B : S.Ty} (c : Var t.lab B) :
    (t.root c).par = none := by
  cases t
  rfl

theorem STree.proof_root_inj {Γ K : Ctx S} (t : STree S Γ K) {B : S.Ty} {c c' : Var t.lab B}
    (h : t.root c = t.root c') : c = c' := by
  cases t
  cases h
  rfl

namespace At

theorem proof_par_child : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → (q : At t A) → {B : S.Ty} →
    (c : Var q.tree.lab B) → (q.child c).par = some ⟨A, q⟩
  | _, _, _, _, .here (kids := kids) c, _, c' => by
      have h := (kids c).proof_root_par c'
      simp only [child, par, h]
  | _, _, _, _, .there c q, _, c' => by
      simp only [child, par, proof_par_child q c']

theorem proof_child_inj : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → (q : At t A) → {B : S.Ty} →
    {c c' : Var q.tree.lab B} → q.child c = q.child c' → c = c'
  | _, _, _, _, .here (kids := kids) c₀, _, c, c', h => by
      simp only [child, there.injEq, heq_eq_eq, true_and] at h
      exact (kids c₀).proof_root_inj h
  | _, _, _, _, .there c₀ q, _, c, c', h => by
      simp only [child, there.injEq, heq_eq_eq, true_and] at h
      exact proof_child_inj q h

theorem proof_par_none : {Γ K : Ctx S} → {t : STree S Γ K} → {B : S.Ty} → (q : At t B) →
    q.par = none → ∃ c : Var t.lab B, q = t.root c
  | _, _, _, _, .here c, _ => ⟨c, rfl⟩
  | _, _, _, _, .there _ _, h => by simp only [par, reduceCtorEq] at h

theorem proof_par_some : {Γ K : Ctx S} → {t : STree S Γ K} → {B : S.Ty} → (q : At t B) → {A : S.Ty} →
    (p : At t A) → q.par = some ⟨A, p⟩ → ∃ c : Var p.tree.lab B, q = p.child c
  | _, _, _, _, .here c, _, _, h => by simp only [par, reduceCtorEq] at h
  | _, _, _, _, .there c₀ q, A, p, h => by
      simp only [par, Option.some.injEq] at h
      cases hq : q.par with
      | none =>
        rw [hq] at h
        obtain ⟨c, rfl⟩ := proof_par_none q hq
        cases h
        exact ⟨c, rfl⟩
      | some p' =>
        obtain ⟨B', p'⟩ := p'
        rw [hq] at h
        cases h
        obtain ⟨c, rfl⟩ := proof_par_some q p' hq
        exact ⟨c, rfl⟩

theorem proof_depth_par : {Γ K : Ctx S} → {t : STree S Γ K} → {B : S.Ty} → (q : At t B) → {A : S.Ty} →
    (p : At t A) → q.par = some ⟨A, p⟩ → p.depth < q.depth
  | _, _, _, _, .here c, _, _, h => by simp only [par, reduceCtorEq] at h
  | _, _, _, _, .there c₀ q, A, p, h => by
      simp only [par, Option.some.injEq] at h
      cases hq : q.par with
      | none =>
        rw [hq] at h
        cases h
        simp only [depth]
        omega
      | some p' =>
        obtain ⟨B', p'⟩ := p'
        rw [hq] at h
        cases h
        have := proof_depth_par q p' hq
        simp only [depth]
        omega

end At

namespace STree

variable {Γ L : Ctx S}

theorem proof_kid_wf : WellFounded (Kid (S := S)) := ⟨by
  rintro ⟨Γ, K, t⟩
  induction t with
  | node Δ C b kids ih =>
    refine ⟨_, ?_⟩
    rintro _ ⟨B, c, rfl⟩
    exact ih c⟩

end STree

end SSA.Ord
