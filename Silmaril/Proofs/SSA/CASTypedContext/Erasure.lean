module

public import Silmaril.SSA.CASTypedContext.Defs
public import Silmaril.Proofs.SSA.CASTypedContext.Plug

public section
namespace SSA.CASTypedContext.Proofs

open Nom SepAlg CASChoice CASChoiceTyping CASContinuation
open Designated.Ref Designated.RAV.Atomic RAV RAV.Atomic
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

private abbrev rel : Designated.Ref.SafeRel P.threads :=
  xPart (erasure A (Counting.IFam A)) (machWC A (Counting.IFam A)) P.threads
    (atFamW ((erasure A (Counting.IFam A)).semUp (iThr A).sem) Counting.iapp)

private abbrev orig (A : Type) [DecidableEq A] [Infinite A] :=
  aSpecs (iThr A) Counting.iapp Counting.iapp_smul

/-- Reify both evaluated arguments in a larger environment of the released signature.
Its support is unchanged, so the freshness premise is exactly the original one. -/
private theorem op : Specified.Ref.SafeRel.Op (rel P) (specs P) := by
  intro f Γ l Post a v e F F' γ d hs hd hx hc
  let I := interp A (Counting.IFam A)
  let S : OpSpec (iThr A) f := (orig A).sp f
  let Δ : Ctx P.sig := ((specs P).sp f).G :: P.sig.esrc f :: Γ
  let δ : P.interp.env Δ := ((γ, P.interp.val v γ), P.interp.val e γ)
  let b : S.AnnIn Δ := ⟨fun η => a.at η.1.1, fun π η => a.at_smul π η.1.1⟩
  let x : Tm sig .pure Δ (sig.esrc f) := .var (.s .z)
  let y : Tm sig .pure Δ ((specs P).sp f).G := .var .z
  let H : CAssn (iThr A) Δ := ⟨fun η => F.sat η.1.1, fun π η => F.smul_mem π η.1.1⟩
  let H' : CAssn (iThr A) (sig.etrg f :: Δ) :=
    ⟨fun η => F'.sat (η.1.1.1, η.2), fun π η => F'.smul_mem π (η.1.1.1, η.2)⟩
  have ex : I.val x δ = P.interp.val v γ := by simp only [x, Interpretation.val, Interpretation.var]; rfl
  have ey : I.val y δ = P.interp.val e γ := by simp only [y, Interpretation.val, Interpretation.var]; rfl
  have es : @supp A _ _ _ (Ref.instNominalEnvDen P.interp.base Δ) δ = supp (𝔸 := A) γ := by
    refine (supp_cons (I := P.interp) (A := ((specs P).sp f).G) (Γ := P.sig.esrc f :: Γ)
      (γ, P.interp.val v γ) (P.interp.val e γ)).trans ?_
    rw [supp_cons_val (I := P.interp) v γ]
    exact Finset.union_eq_left.mpr (supp_val (I := P.interp) e γ)
  have H0 := (aSafetyPart (iThr A) Counting.iapp Counting.iapp_smul).op f
    (Post := Post) b x y (F := H) (F' := H') (γ := δ) (d := d) hs
  erw [es] at H0
  have exc (w : I.ty (sig.etrg f)) :
      (H.wk.star (OpSpec.takeAt b x y)).sat (δ, w) ⊆
        ((OpSpec.putAt b x y).star H').sat (δ, w) := by
    change SepAlg.star _ (S.take _ (I.val x δ) (I.val y δ) w) ⊆
      SepAlg.star (S.put _ (I.val x δ) (I.val y δ) w) _
    erw [ex, ey]
    exact hx w
  have next (w : I.ty (sig.etrg f)) (hw : (orig A).fresh f → Disjoint (supp (𝔸 := A) w) (supp γ)) :
      (aPart (iThr A) Counting.iapp).ValidAt Post
        (@supp A _ _ _ (Ref.instNominalEnvDen P.interp.base (P.sig.etrg f :: Δ)) (δ, w))
        (d w) (((OpSpec.postAt b x y).star H').sat (δ, w)) := by
    change (aPart (iThr A) Counting.iapp).ValidAt _ _ _ (SepAlg.star (S.post _ (I.val x δ) (I.val y δ) w) _)
    erw [ex, ey, supp_cons, es]
    have h := hc w hw
    rw [supp_cons] at h
    exact h
  have h := H0 hd exc next
  change (aPart (iThr A) Counting.iapp).ValidAt Post (supp γ)
    (Tree.bind (Tree.thrF (𝔸 := A) (Fml := Counting.IFml A) (I.act f (I.val x δ))) d)
    (SepAlg.star (S.pre _ (I.val x δ) (I.val y δ)) _) at h
  erw [ex, ey] at h
  exact h

/-- Reify the witness alone. Keep the entire observation family and guard. -/
private theorem observe : (rel P).Observe := by
  intro Γ l Post B Q F e γ d hfun hob hd hnext
  let I := interp A (Counting.IFam A)
  let δ : P.interp.env (B :: Γ) := (γ, P.interp.val e γ)
  let x : Tm sig .pure (B :: Γ) B := .var .z
  let G : Assn I (B :: B :: Γ) :=
    ⟨fun η => Q.sat (η.1.1, η.2), fun π η => Q.smul_mem π (η.1.1, η.2)⟩
  let H : CAssn (iThr A) (B :: Γ) := ⟨fun η => F.sat η.1, fun π η => F.smul_mem π η.1⟩
  have ev : I.val x δ = P.interp.val e γ := by
    simp only [x, Interpretation.val, Interpretation.var]; rfl
  have es : supp (𝔸 := A) δ = supp γ := supp_cons_val (I := P.interp) e γ
  have pre : ((liftA (iThr A) (G.subst x)).star H).sat δ =
      ((liftA P.threads (Q.subst e)).star F).sat γ := by
    change SepAlg.star (liftS (Q.sat (γ, I.val x δ))) (F.sat γ) = _
    rw [ev]
    rfl
  have h := (aSafetyPart (iThr A) Counting.iapp Counting.iapp_smul).observe
    (Post := Post) (P := G) (F := H) x (γ := δ) (d := d)
  erw [pre, es] at h
  apply h hfun hob hd
  intro w
  have hw := hnext w
  erw [supp_cons, es]
  erw [supp_cons] at hw
  intro ρ hρ
  refine hw ρ ⟨?_, ?_⟩
  · exact pre.subset hρ.1
  · have he : w = (iThr A).parts.val x δ := hρ.2
    change w = P.threads.parts.val e γ
    erw [(iThr A).val_eq, ev] at he
    erw [P.threads.val_eq]
    exact he

private def safety : Specified.Ref.Safety P.threads (specs P) .part :=
  { aSafetyPart (iThr A) Counting.iapp Counting.iapp_smul with
    toSafeRel := rel P
    op := op P
    observe := observe P
    fork _ := xPart_fork
    forkT h := nomatch h
    join _ := xPart_join
    joinT h := nomatch h
    detach := xPart_detach
    newlock := xPart_newlock
    acquire := xPart_acquire
    release := xPart_release
    destroy := xPart_destroy }

variable {τ σ : P.sig.Ty} {Ax : CAx P.threads} {F : CAssn P.threads []} {φ : Fx}
  {C : Context P (.arr τ) (.arr σ)} {Q : CAssn P.threads [σ]} {ψ : Fx}
  {G : CAssn P.threads []} {r : CTm P.threads [] .nil (.arr τ) .reg}
  {V : RA.View A} {m : Mem A}

theorem erase_plug (h : At P Ax F φ C Q ψ G) (hr : Typed P Ax F φ r) (init : Initial P G V m) :
    ¬ RPoolFaults (machine A) (start P C r V) m ∧
    ¬ RPoolFaults (RAV.Atomic.mach A) (physical P (C.plug r) V) m ∧
    outR (machine A) (start P C r V) m =
      outR (RAV.Atomic.mach A) (physical P (C.plug r) V) m := by
  let B := (safety P).moded
  have hv := RunOrder.Ref.CDerOn.reg_validIn B (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) hr
  have both := valid_plug B (fun _ h => h) h hv
  obtain ⟨p, g, hj, hc, hp⟩ := init
  have : Nonempty P.threads.Fml := ⟨.emp⟩
  have nf : ¬ RPoolFaults (machine A) (start P C r V) m :=
    (xPart_run (T := P.threads) (besideW A (Counting.IFam A))
      (atExtW ((erasure A (Counting.IFam A)).semUp (iThr A).sem) Counting.iapp)
      machW_equivariant machW_viewGrows both
      (p := (p, emp)) (g := (g, emp)) (z := (m, emp)) (V := V)
      hp (curC_noCell hc) ⟨hj, join_emp emp⟩ (atInv_emp rfl)).1
  have eq : IsGhostW A (Counting.IFam A) = P.interp.IsGhost := by
    funext k
    cases k <;> rfl
  have st : RStutters (machine A) P.interp.IsGhost := eq ▸ machW_rstutters
  have step := outR_eq_of_perases machW_equivariant st
    (CTm.perases_erased (C.plug r) .unit) (Views.init V) nf
  have incl := Designated.ETm.prelab_den₀ (T := P.threads) (C.plug r).erased
    (P.interp.cenv .nil .unit)
  exact ⟨nf, fun hf => step.2 ((incl.faults_iff ghostIncl_inj machW_restrict_ghostIncl).2 hf),
    step.1.trans (incl.outR_eq ghostIncl_inj machW_restrict_ghostIncl _ _)⟩

end
end SSA.CASTypedContext.Proofs
