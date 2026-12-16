module

public import Silmaril.SSA.BasePreservation.Limits.Defs

/-! Necessary availability for standalone total inhalation. -/

public section

namespace SSA.BasePreservation.Limits.Proofs

open Nom Ref SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {X : sig.CTy}

private def startsInhale : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} → RTm (model N) Γ l X → Prop
  | _, _, _, .inhale .. => True
  | _, _, _, _ => False

private theorem startsInhale_ren (t : RTm (model N) Γ l X) (ρ : Ren Γ Δ) :
    startsInhale (t.ren ρ) ↔ startsInhale t := by
  cases t <;> rfl

/-- At an inhabited input, a standalone inhale has to be possible beside *every*
heap. Follow the entered body of a stoup binding, and allow either total new rule. -/
private def Needs : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} →
    RTm (model N) Γ l X → (model N).env Γ → Prop
  | _, _, _, .inhale A P _, γ =>
      ∀ w : Heap N, ∃ (a : (model N).ty A) (p z : Heap N), p ∈ P.sat (γ, a) ∧ Join w p z
  | _, _, _, .slet _ r, γ => Needs r γ
  | _, _, _, .new r, γ => startsInhale r ∨ ∃ a : (model N).ty loc, Needs r (γ, a)
  | _, _, _, _, _ => True

private theorem needs_ren (t : RTm (model N) Γ l X) (ρ : Ren Γ Δ) (δ : (model N).env Δ) :
    Needs (t.ren ρ) δ ↔ Needs t ((model N).renEnv ρ δ) := by
  induction t generalizing Δ <;> try rfl
  case inhale => simp only [RTm.ren, Needs, Assn.ren, Assn.map, (model N).renEnv_lift ρ δ]
  case slet ih => exact ih ρ δ
  case new ih => simp only [RTm.ren, Needs, startsInhale_ren, ih, (model N).renEnv_lift ρ δ]

private def Necessary {E : EffAlg (model N)} : Judg (model N) E → Prop
  | .reg m _ t P _ => m = .tot → ∀ γ w, w ∈ P.sat γ → Needs t γ
  | _ => True

private theorem necessary {T : Specs (model N)} {E : EffAlg (model N)}
    {j : Judg (model N) E} (d : Der T E j) : Necessary j := by
  induction d
  all_goals try exact trivial
  all_goals try assumption
  all_goals intro hm γ w hw
  all_goals try contradiction
  all_goals try exact trivial
  case conseq h ih => exact ih hm γ w (h γ hw)
  case or ih ih' => exact hw.elim (ih hm γ w) (ih' hm γ w)
  case frameReg ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih hm γ p hp
  case roInv ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih hm γ p hp.1
  case exReg ih =>
    obtain ⟨a, ha⟩ := hw
    have h := ih hm (γ, a) w ha
    rwa [RTm.wk, needs_ren, Model.renEnv_wk] at h
  case inhaleTotal ha _ _ =>
    intro g
    obtain ⟨x, p, hp, z, hj⟩ := ha γ g
    exact ⟨x, p, z, hp, hj⟩
  case newInhaleTotal => exact .inl trivial
  case new ih =>
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
    refine .inr ⟨a, ih hm (γ, a) w ⟨hw, ?_⟩⟩
    change Disjoint (supp (𝔸 := N) a) (supp γ)
    rwa [supp_name, Finset.disjoint_singleton_left]

theorem split_needs_availability {T : Specs (model N)} {E : EffAlg (model N)}
    {k : sig.LTy} {A : sig.Ty} {Q : Assn (model N) (A :: loc :: Γ)} {P : Assn (model N) Γ}
    {t : RTm (model N) (loc :: Γ) l (.lab k)} {r : RTm (model N) (A :: loc :: Γ) k .reg}
    {L : LTyR (model N) Γ l} {ε : E.E Γ}
    (d : Der T E (.reg .tot L (.new (.slet t (.inhale A Q r))) P ε))
    (γ : (model N).env Γ) (w : Heap N) (hw : w ∈ P.sat γ) :
    ∃ a : N, ∀ g : Heap N, ∃ (v : (model N).ty A) (p h : Heap N),
      p ∈ Q.sat ((γ, a), v) ∧ Join g p h := by
  rcases necessary d rfl γ w hw with bad | good
  · exact bad.elim
  · exact good

variable (N)

theorem no_total {Sg : Specs (model N)} {E : EffAlg (model N)}
    (L : LTyR (model N) [] out) (P : Assn (model N) []) (ε : E.E [])
    (hne : ∃ γ w, w ∈ P.sat γ) :
    ¬ Der Sg E (.reg .tot L (separated N) P ε) := by
  rintro h
  obtain ⟨γ, w, hw⟩ := hne
  obtain ⟨a, good⟩ := split_needs_availability h γ w hw
  obtain ⟨x, p, z, hp, hj⟩ := good (Heap.single a (.num 0))
  change p ∈ (pt (𝔸 := N) (.var .z) (numT 0)).sat (γ, a) at hp
  simp only [pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var] at hp
  subst p
  exact Finset.disjoint_left.mp hj.1 (mem_dom_single _ _) (mem_dom_single _ _)

local macro "ok" : term => `(by unfold Regular; decide)

private noncomputable abbrev cell : Assn (model N) [.unit, loc] := (pt (.var .z) (numT 0)).wk

private theorem avail : (cell N).AvailNu := by
  intro γ w a _ ha
  refine ⟨PUnit.unit, Heap.single a (.num 0), ?_, _, Heap.join_single (fun h => ha (w.dom_subset_supp h)) _⟩
  change Heap.single a (.num 0) ∈ (pt (𝔸 := N) (.var .z) (numT 0)).sat (γ, a)
  simp only [pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var]

private theorem jump :
    On (specs N) (HeapTypicality.effects N) Regular
      (.reg .tot (finish N).wk.wk (.app .stoup .unit) (cell N) Fx.one) := by
  refine .conseq ok (.app ok (.stoup ok) .unit (Fx.one_le _)) ?_
  rintro ⟨⟨γ, a⟩, x⟩ w hw
  refine ⟨a, ?_⟩
  change w ∈ (pt (𝔸 := N) (.var .z) (numT 0)).sat (γ, a) at hw
  simpa only [pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var] using hw

theorem adjacent_total :
    On (specs N) (HeapTypicality.effects N) Regular
      (.reg .tot (finish N) (adjacent N) .emp (Fx.detNb.both (Fx.none.both Fx.one))) := by
  refine .newInhaleTotal (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ok (avail N) (.conseq ok (jump N) ?_)
  rintro _ _ ⟨⟨p, q, hp, rfl, hj⟩, _⟩
  rwa [join_func hj (join_emp p)]

theorem separated_partial :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .part (finish N) (separated N) .emp (Fx.detNb.both (Fx.none.both Fx.one))) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqReg (finish N) (separated N) (adjacent N) .emp) := by
  have d : Der (specs N) (HeapTypicality.effects N) (.reg .part (finish N).wk (takeCell N)
      (Assn.emp.wk.and Assn.fresh) (Fx.none.both Fx.one)) := by
    refine .inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (.conseq (.forgetReg (toDer (jump N))) ?_)
    rintro _ _ ⟨p, q, hp, ⟨rfl, _⟩, hj⟩
    rwa [join_func hj (join_emp p)]
  have e := Der.sletReg .stoup d
  exact ⟨.new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both Fx.one) e, .congNew (.stoupBetaReg e d)⟩

theorem read_failure :
    let L := LTyR.arr (I := model N) .unit .top Fx.one
    (∃ φ, Der (specs N) (HeapTypicality.effects N) (.lab .tot L (before N) (entry N φ))) ∧
    (∀ m φ, ¬ Der (specs N) (HeapTypicality.effects N) (.lab m L (after N) (entry N φ))) ∧
    (∀ φ, ¬ Der (specs N) (HeapTypicality.effects N) (.eqLab L (before N) (after N) (entry N φ))) := by
  obtain ⟨M, ε, hr, ht, _⟩ := Read.region_failure N
  have d := weaken_nameFree (heapSubst N) (Der.sletReg (toDer ht) hr) .unit supp_punit
  obtain ⟨_, _, _, _, bad, noeq⟩ := Read.label_failure N
  exact ⟨⟨_, .lam d⟩, bad, fun φ h => noeq _ φ (.symmLab h)⟩

end SSA.BasePreservation.Limits.Proofs
