module

public import Silmaril.Proofs.SSA.StandardResetLoop.Congruence

/-! Finite cancellation under precise availability, including a fresh binder.
Adapted from Neel Krishnaswami’s Ref/GhostLaws and Silmaril’s StandardReset. -/

@[expose] public noncomputable section
namespace SSA.StandardResetLoop.Proofs
open StandardReset
open Ref Nom SepAlg Machine
variable {Γ : Ctx sig} {l : sig.LTy} {T : sig.Ty} {X Y : Type} [Nominal ℕ X] [Nominal ℕ Y]

theorem _root_.SSA.StandardResetLoop.Same.cancel {c : I.T X} {f : X → I.T Y} {s t u : Finset ℕ} {P x}
    (p : Plain c) (h : I.M.Agree c (.ret x) P)
    (hc : Supports (↑s : Set ℕ) c) (hd : Supports (↑t : Set ℕ) (Tree.ret x : I.T X))
    (hf : FunSupports (↑u : Set ℕ) f) : Same (c.bind f) (f x) P := by
  have e : Same c (.ret x) P := by
    intro a ha g w hj
    have eq := h a ha g w hj
    exact quiet_eq hc hd (p.quiet w) (quiet_ret _ _) (fun hh => I.M.not_faults_ret ((out_eq_iff'.mp eq).1.mp hh)) eq
  simpa only [Tree.ret_bind] using e.prefix hf

theorem AR.observeLaw {P : Assn I (T :: Γ)} {R : Assn I Γ}
    (e : Tm sig .pure Γ T) (hfun : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((P.subst e).star .top)) (r : RTm I (T :: Γ) l .reg) :
    AR (.observe T P r) (r.subst₁ e) R := fun γ => by
  rw [RTm.den_subst₁]
  refine Same.cancel (plain_observe T (P.fam γ)) ?_ (supports_observe P γ)
    (supports_ret_val e γ) (funSupports_cont r γ id fun _ _ => rfl)
  have h := AgreeReg.observeLaw equivariant noInvent w1 e hfun hR (RTm.exit (.var .z)) γ
  rw [RTm.den_subst₁] at h
  simp only [RTm.den,Model.val_var] at h
  change I.M.Agree ((I.observe T (P.fam γ)).bind Tree.ret) _ _ at h
  rwa [Tree.bind_ret] at h

theorem AR.exhaleWeaken {P P' : Assn I (T :: Γ)} {F : Assn I Γ}
    (e : Tm sig .pure Γ T) (hPP' : P.Entails P') (hdet : ∀ γ, (P'.fam γ).Determinate)
    (r : RTm I (T :: Γ) l .reg) : AR (.exhale T P' r) (.exhale T P r) ((P.subst e).star F) := fun γ => by
  have h := AgreeReg.exhaleWeaken (F := F) equivariant noInvent w1 e hPP' hdet (RTm.exit (.var .z)) γ
  simp only [RTm.den,Model.val_var] at h
  change I.M.Agree ((I.exhale T (P'.fam γ)).bind Tree.ret) ((I.exhale T (P.fam γ)).bind Tree.ret) _ at h
  rw [Tree.bind_ret,Tree.bind_ret] at h
  refine Same.prefix ?_
    (funSupports_cont r γ id fun _ _ => rfl)
  intro a ha g w hj
  obtain ⟨p,f,hp,hf,j⟩ := ha
  have ht := (triple_exhale (M₀ := I.mach) w1 (hdet γ) (I.val e γ) (F.supports γ)).1
  exact quiet_eq (supports_exhale P' γ) (supports_exhale P γ)
    ((plain_exhale _ _).quiet w) ((plain_exhale _ _).quiet w) (ht _ ⟨p,f,hPP' _ hp,hf,j⟩ _ _ hj).1
    (h _ ⟨p,f,hp,hf,j⟩ _ _ hj)

theorem AR.newDiscard (r : RTm I Γ l .reg) (P : Assn I Γ) : AR (.new r.wk) r P := fun γ => by
  let c : RTm I Γ (.arr U) .reg := .new (RTm.exit .unit).wk
  have h := AgreeReg.newDiscard equivariant noInvent w1 (RTm.exit .unit) P γ
  have eq : (RTm.new r.wk).den γ = (c.den γ).bind fun _ => r.den γ := by
    change (I.new.bind fun x => (r.wk (A := .base I.loc)).den (γ,I.ofName x)) =
      (I.new.bind fun _ => Tree.ret (PUnit.unit : I.ty U)).bind _
    rw [Tree.bind_assoc]
    congr 1
    funext x
    rw [Tree.ret_bind,RTm.den_wk]
  rw [eq]
  exact Same.cancel (c := c.den γ) (f := fun _ => r.den γ) (x := PUnit.unit)
    (Plain.bind plain_new fun _ => Plain.ret _) h (c.supports_den γ) (supports_ret_val .unit γ)
    (u := supp γ) (fun π hp _ => r.supports_den γ π hp)

theorem AR.newInhale (r : RTm I (.base I.loc :: Γ) l .reg) (P : Assn I Γ) :
    AR (.new r) (.inhale (.base I.loc) Assn.emp r) P := fun γ => by
  let F : Assn I (.base I.loc :: Γ) := .emp
  have h := AgreeReg.newInhale (I := I) equivariant noInvent w1 Function.surjective_id
    (RTm.exit (.var .z)) P γ
  simp only [RTm.den,Model.val_var] at h
  change I.M.Agree (I.new.bind Tree.ret) ((I.inhale (.base I.loc) (F.fam γ)).bind Tree.ret) _ at h
  rw [Tree.bind_ret,Tree.bind_ret] at h
  refine Same.prefix (c := I.new) ?_ (funSupports_cont r γ I.ofName I.ofName_smul)
  intro a ha g w hj
  have hc : Supports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) I.new := fun π _ => I.smul_new π
  have q : Plain (I.inhale (.base I.loc) (F.fam γ)) :=
    Plain.op (free_unique (F := F.fam γ) fun _ _ h _ k => h.trans k.symm)
  exact quiet_eq hc (supports_inhale F γ) (plain_new.quiet w) (q.quiet w)
    ((triple_new_fresh (I := I) equivariant P γ) a ha g w hj).1 (h a ha g w hj)

/-- Availability against heaps avoiding even one given name precludes a mark.
Take such a nonempty heap and use it as the frame of the availability test. -/
theorem free_avoids {P : Assn I (T :: Γ)} (γ : I.env Γ) (n : ℕ)
    (prec : ∀ δ, ((P.wk (A := U)).fam δ).Determinate)
    (hav : ∀ w, n ∉ supp w → ∃ a p, p ∈ P.sat (γ,a) ∧ ∃ v, Join w p v) :
    free (inh T (P.fam γ)) := by
  intro h
  obtain ⟨F,e,sp⟩ := h
  cases congrArg (fun a : A => a.kind) e
  obtain ⟨w,hw,hn,hs⟩ := ((mark_unit _).mp ⟨F,e,sp⟩).2 n
  obtain ⟨⟨⟩,p,hp,_,hj⟩ := hav w hs
  have eq : w = p := (prec (γ,.unit) (a₁ := .unit) (a₂ := .unit) hj (join_comm hj) hp hw).2
  subst p
  apply hn
  apply Heap.ext_val
  funext x
  exact Heap.val_eq_none fun hx => Finset.disjoint_left.mp (Heap.join_iff.mp hj).1 hx hx

theorem cancel_available {P : Assn I (T :: Γ)} (γ : I.env Γ)
    (hav : ∀ w, ∃ a p, p ∈ P.sat (γ,a) ∧ ∃ v, Join w p v)
    (prec : ∀ δ, ((P.wk (A := U)).fam δ).Determinate) (r : RTm I Γ l .reg) (F : Set W) :
    Same ((RTm.inhale T P (.exhale U P.wk r.wk.wk)).den γ) (r.den γ) F := by
  let c : RTm I Γ (.arr U) .reg := .inhale T P (.exhale U P.wk (RTm.exit .unit))
  have hc : Plain (c.den γ) := Plain.bind (Plain.op (free_avoids γ 0 prec fun w _ => hav w))
    fun _ => Plain.bind (plain_exhale _ _) fun _ => Plain.ret _
  have eq : (RTm.inhale T P (.exhale U P.wk r.wk.wk)).den γ = (c.den γ).bind fun _ => r.den γ := by
    unfold c
    simp only [RTm.den,Tree.bind_assoc]
    congr 1
    funext a
    congr 1
    funext b
    rw [Tree.ret_bind,RTm.den_wk,RTm.den_wk]
  rw [eq]
  refine Same.cancel (f := fun _ => r.den γ) (x := PUnit.unit) hc ?_ (c.supports_den γ)
    (supports_ret_val .unit γ) (u := supp γ) (fun π h _ => r.supports_den γ π h)
  exact fun _ _ _ w _ => (outIs_inhaleExhale equivariant noInvent w1 Std.w2 prec γ w (hav w)).out_eq
    (outIs_ret _ _)

theorem AR.fresh_cancel {P : Assn I (T :: .base I.loc :: Γ)} {F : Assn I Γ}
    (hav : P.AvailNu) (prec : ∀ δ, ((P.wk (A := U)).fam δ).Determinate) (r : RTm I Γ l .reg) :
    AR (.new (.inhale T P (.exhale U P.wk r.wk.wk.wk))) r F := by
  intro γ
  let it : RTm I (.base I.loc :: Γ) (.arr U) .reg := .inhale T P (.exhale U P.wk (RTm.exit .unit))
  let c : RTm I Γ (.arr U) .reg := .new it
  have quiet : Good (c.den γ) (F.sat γ) := by
    have hs : Supports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) I.new := fun π _ => I.smul_new π
    let R := F.wk.and (Assn.fresh (A := .base I.loc))
    refine Good.bind hs (funSupports_cont it γ I.ofName I.ofName_smul)
      (supports_postOf R γ I.ofName I.ofName_smul) (triple_new_fresh equivariant F γ)
      (plain_new.good _) ?_
    rintro n u ⟨_,fresh⟩ g w _
    have hn : n ∉ supp (𝔸 := ℕ) γ := Finset.disjoint_left.mp fresh (by
      change n ∈ supp (𝔸 := ℕ) n
      rw [supp_name]
      exact Finset.mem_singleton_self _)
    have hf := free_avoids (P := P) (γ,I.ofName n) n prec (fun w hw => hav γ w n hn hw)
    have p : Plain (it.den (γ,I.ofName n)) := Plain.bind (Plain.op hf)
      fun _ => Plain.bind (plain_exhale _ _) fun _ => Plain.ret _
    exact p.quiet w
  have eq : (RTm.new (.inhale T P (.exhale U P.wk r.wk.wk.wk))).den γ =
      (c.den γ).bind fun _ => r.den γ := by
    unfold c it
    simp only [RTm.den,Tree.bind_assoc]
    congr 1
    funext a
    congr 1
    funext b
    congr 1
    funext u
    rw [Tree.ret_bind,RTm.den_wk,RTm.den_wk,RTm.den_wk]
  have h := AgreeReg.newInhaleExhale (F := F) equivariant noInvent w1 Std.w2 hav prec
    (RTm.exit .unit) γ
  have e : Same (c.den γ) (Tree.ret (PUnit.unit : I.ty U)) (F.sat γ) := by
    intro a ha g w hj
    have he := h a ha g w hj
    exact quiet_eq (c.supports_den γ) (supports_ret_val .unit γ) (quiet a ha g w hj)
      (quiet_ret _ _) (fun hf => I.M.not_faults_ret ((out_eq_iff'.mp he).1.mp hf)) he
  rw [eq]
  simpa only [Tree.ret_bind] using e.prefix
    (f := fun _ => r.den γ) (u := supp γ) (fun π h _ => r.supports_den γ π h)

end SSA.StandardResetLoop.Proofs
