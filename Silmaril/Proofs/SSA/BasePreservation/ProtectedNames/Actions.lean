module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Fence

/-! The proof's ghost argument can mention a protected name. At read,
remember in the frame that the old cell supplied its contents. Use
the exact stored value and the fresh rule for allocation. Adapts
Silmaril's argument for `BaseStructure.Standard.heap_producer`. -/

@[expose] public section
namespace SSA.BasePreservation.ProtectedNames.Proofs.Fence
open Ref Nom SSA.Std SepAlg Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {A : sig.Ty} {D : Finset N} {G : Guard N} {m : Mode} (g : Fence G Γ)

noncomputable def remember (F : Assn (model N) Γ) (v : Tm sig .pure Γ A) := (g.lift.cut F.wk).subst v

private theorem cell (a : N) (v : Val N) : Safe D (Heap.single a v) ↔ Safe D a ∧ Safe D v := by
  rw [Safe, Heap.supp_single, ← Finset.singleton_union, ← supp_name a, Finset.disjoint_union_left]
  rfl

private theorem unit (a : (model N).ty .unit) : Safe D a :=
  (Finset.disjoint_empty_left D).mono_left (supp_subset (fun _ _ => Subsingleton.elim _ _))

private theorem pre (f : SEOp) (v : (model N).ty (sig.esrc f)) (e : (model N).ty ((specs N).sp f).G)
    {p : Heap N} (hv : Safe D v) (hs : G.heap D p) (hp : p ∈ ((specs N).sp f).pre v e) : Safe D e := by
  cases f with
  | read => obtain rfl := hp; exact G.read hv hs
  | _ => exact unit e

private theorem post (f : SEOp) (v : (model N).ty (sig.esrc f)) (e : (model N).ty ((specs N).sp f).G)
    (a : (model N).ty (sig.etrg f)) {p : Heap N} (hv : Safe D v) (he : Safe D e)
    (hf : f = .alloc → Safe D a) (hp : p ∈ ((specs N).sp f).post v e a) : Safe D a ∧ Safe D p := by
  cases f with
  | read => obtain ⟨rfl, rfl⟩ := hp; exact ⟨he, (cell _ _).mpr ⟨hv, he⟩⟩
  | alloc => obtain rfl := hp; exact ⟨hf rfl, (cell _ _).mpr ⟨hf rfl, hv⟩⟩
  | write =>
    obtain rfl := hp
    refine ⟨unit a, (cell _ _).mpr ?_⟩
    unfold Safe
    rw [← Finset.disjoint_union_left, ← supp_prod]
    exact hv
  | free =>
    obtain rfl := hp
    exact ⟨unit a, by rw [Safe, NomSepAlg.supp_emp]; exact Finset.disjoint_empty_left _⟩
  | ch =>
    obtain rfl := hp
    exact ⟨(Finset.disjoint_empty_left D).mono_left (supp_subset (by intro π _; cases a <;> rfl)),
      by rw [Safe, NomSepAlg.supp_emp]; exact Finset.disjoint_empty_left _⟩

variable {nb : Bool} {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))
  (e : Tm sig .pure Γ ((specs N).sp f).G) (F : Assn (model N) Γ)
  {r : RTm (model N) (sig.etrg f :: Γ) l .reg} {L : LTyR (model N) Γ l}

private theorem input (h : g.Good nb (.op f v r)) : (g.cut ((((specs N).sp f).preAt v e).star F)).Entails
    ((((specs N).sp f).preAt v e).star (g.remember F e)) := by
  rintro γ w ⟨⟨p, q, hp, hq, j⟩, hg, hs⟩
  obtain ⟨a, b⟩ := (G.join _ j).mp hs
  exact ⟨p, q, hp, ⟨hq, ⟨hg, pre f _ _ (h γ hg).1 a hp⟩, b⟩, j⟩

private theorem output (h : g.Good nb (.op f v r))
    (γ : (model N).env Γ) (a : (model N).ty (sig.etrg f)) {w : Heap N}
    (hf : f = .alloc → Disjoint (supp (𝔸 := N) a) (supp γ))
    (hw : w ∈ ((((specs N).sp f).postAt v e).star (g.remember F e).wk).sat (γ, a)) :
    w ∈ (g.lift.cut ((((specs N).sp f).postAt v e).star F.wk)).sat (γ, a) := by
  obtain ⟨p, q, hp, ⟨hq, ⟨hg, he⟩, hs⟩, j⟩ := hw
  obtain ⟨ha, ht⟩ := post f _ _ a (h γ hg).1 he (fun k => (hf k).mono_right (g.sub _)) hp
  exact ⟨⟨p, q, hp, hq, j⟩, ⟨hg, ha⟩, (G.join _ j).mpr ⟨G.of_safe ht, hs⟩⟩

variable {ax : Table N}
local notation "E" => HeapTypicality.effects N

theorem nonblocking {ε : Fx} (h : ε.nb) : (ε.both (grade nb)).le (grade nb) :=
  ⟨False.elim, False.elim, fun k => ⟨h, k⟩⟩

private theorem action_nb (f : SEOp) : (actFx f).nb := by cases f <;> trivial

theorem action (h : g.Good nb (.op f v r))
    (d : WithTable ax (.reg m (g.lift.lab nb L.wk) r (g.lift.cut ((((specs N).sp f).postAt v e).star F.wk))
      (grade nb))) :
    WithTable ax (.reg m (g.lab nb L) (.op f v r) (g.cut ((((specs N).sp f).preAt v e).star F)) (grade nb)) := by
  have k := Der.narrowReg d (g.under nb L)
  refine .conseq (.subEffectReg ?_ (nonblocking (action_nb f))) (g.input v e F h)
  by_cases hf : f = .alloc
  · refine .opFresh (Sg := { specs N with ax := @ax }) (𝓔 := E) (ε := grade nb) v e hf (.conseq k ?_)
    exact fun ⟨γ, a⟩ _ hw => g.output v e F h γ a (fun _ => hw.2) hw.1
  · refine .op (Sg := { specs N with ax := @ax }) (𝓔 := E) (ε := grade nb) v e (.conseq k ?_)
    exact fun ⟨γ, a⟩ _ hw => g.output v e F h γ a (fun m => (hf m).elim) hw

theorem freshAction (h : g.Good nb (.op f v r)) (hf : (specs N).fresh f)
    (d : WithTable ax (.reg m (g.lift.lab nb L.wk) r
      (g.lift.cut (((((specs N).sp f).postAt v e).star F.wk).and .fresh)) (grade nb))) :
    WithTable ax (.reg m (g.lab nb L) (.op f v r) (g.cut ((((specs N).sp f).preAt v e).star F)) (grade nb)) := by
  refine .conseq (.subEffectReg (.opFresh (Sg := { specs N with ax := @ax }) (𝓔 := E) (ε := grade nb) v e hf
    (.conseq (.narrowReg d (g.under nb L)) ?_)) (nonblocking (action_nb f))) (g.input v e F h)
  rintro ⟨γ, a⟩ w ⟨hw, ha⟩
  have p := g.output v e F h γ a (fun _ => ha) hw
  exact ⟨⟨p.1, ha⟩, p.2⟩

end SSA.BasePreservation.ProtectedNames.Proofs.Fence
