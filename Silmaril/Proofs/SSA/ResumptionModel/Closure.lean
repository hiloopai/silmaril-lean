module

public import Silmaril.SSA.ResumptionModel.Closure.Defs
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Bounding even the totalized operations lets us restrict the original monad directly. -/

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 P L X Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 X] [Nominal 𝔸 Y] {K : Type*} [Infinite K]

omit [Infinite K] in
private theorem empty_bound {T : Type*} {s : Set T} (h : ∀ x ∈ s, False) : Bounded K s :=
  ⟨fun _ => none, fun x hx => (h x hx).elim⟩

private theorem lists {T : Type*} {s : Set T} (h : Bounded (List K) s) : Bounded K s := by
  obtain ⟨i⟩ := (Cardinal.le_def _ _).mp (Cardinal.mk_list_eq_mk K).le
  exact bounded_mono h i

private theorem pairs {T : Type*} {s : Set T} (h : Bounded (K × K) s) : Bounded K s := by
  apply lists
  exact bounded_mono h ⟨fun x => [x.1, x.2], fun a b e =>
    Prod.ext (List.cons.inj e).1 (List.cons.inj (List.cons.inj e).2).1⟩

omit [Infinite K] in
private theorem total_ext {f : X → P → Seg.NObs 𝔸 P L Y}
    (hf : ∀ x p, Bounded K (f x p).ex) (o : Res 𝔸 (X × P)) : Bounded K (Seg.ext f o).ex := by
  by_cases h : ∃ s, Seg.NSupp s f
  · obtain ⟨s, hs⟩ := h
    obtain ⟨b, ⟨x, p⟩, rfl, hb⟩ := o.exists_rep_disjoint s
    rw [Seg.ext_mk hs hb]
    exact bounded_map (Res.nu b) (hf x p)
  · refine empty_bound ?_
    rintro x ⟨s, _, _, _, hs, _⟩
    exact h ⟨s, hs⟩

variable {δ : Seg.DeadAt 𝔸 P L}

private def NBound (K : Type*) (m : Seg.NSeg δ X) : Prop := ∀ p, Bounded K (m.1 p).ex

omit [Infinite K] in
private theorem fs_bound (m : P → Seg.NObs 𝔸 P L X) (h : ∀ p, Bounded K (m p).ex) :
    NBound K (Seg.NSeg.fs (δ := δ) m) := by
  classical
  by_cases hx : Seg.InSeg δ m
  · have eq : Seg.NSeg.fs (δ := δ) m = ⟨m, hx⟩ := dite_eq_left hx
    rw [eq]
    exact h
  · have eq : Seg.NSeg.fs (δ := δ) m = ⟨_, Seg.inSeg_bot δ⟩ := dite_eq_right hx
    rw [eq]
    exact fun _ => empty_bound fun _ hv => hv

private theorem bind_bound {a : Seg.NSeg δ X} {f : X → Seg.NSeg δ Y}
    (ha : NBound K a) (hf : ∀ x, NBound K (f x)) : NBound K (a.bind f) :=
  fs_bound _ fun p => pairs (bounded_bind _ _ (ha p) (total_ext hf))

private theorem dagger_bound {f : X → Seg.NSeg δ (Y ⊕ X)} (hf : ∀ x, NBound K (f x)) (x : X) :
    NBound K (Seg.NSeg.dagger f x) :=
  fs_bound _ fun _ => lists (bounded_dagger _ _ (fun k => bounded_map Seg.split (total_ext hf k)) _)

variable {E : Seg.NEnv 𝔸 P L}

theorem within_ret (h : WaitBound K E) (x : X) : Within K E ((Seg.segN 𝔸 E).ret x) := by
  refine bind_bound (a := Seg.waitS E) (f := fun _ => Seg.NSeg.ret x) h fun _ p => ?_
  refine ⟨fun _ => some (1, Res.mk ∅ (x, p)), ?_⟩
  intro z hz
  exact ⟨Classical.choice (inferInstance : Nonempty K), congrArg some (Set.mem_singleton_iff.mp hz).symm⟩

/-- The unit fits the bound exactly when waiting does. -/
theorem waitBound_iff_ret : WaitBound K E ↔
    ∀ (X : Type u) [Nominal 𝔸 X] (x : X), Within K E ((Seg.segN 𝔸 E).ret x) := by
  refine ⟨fun h _ _ x => within_ret h x, fun h => ?_⟩
  let M := Seg.nseg 𝔸 E.div
  let w := Seg.waitS E
  have e : ((Seg.segN 𝔸 E).ret Seg.Pt.pt).1 = w := by
    change M.bind w (fun _ => M.ret Seg.Pt.pt) = w
    rw [show (fun _ : Seg.Pt.{u} => M.ret Seg.Pt.pt) = M.ret from funext fun x => by cases x; rfl]
    exact M.bind_ret w
  have hb := h _ Seg.Pt.pt
  unfold Within at hb
  rw [e] at hb
  exact hb

private theorem wrap_bound (h : WaitBound K E) {s : Seg.NSeg E.div X} (hs : NBound K s) :
    NBound K ((Seg.nseg 𝔸 E.div).wrap (Seg.waitS E) s) :=
  bind_bound (bind_bound (a := Seg.waitS E) h fun _ => hs) fun x => within_ret h x

theorem within_bind (h : WaitBound K E) {s : (Seg.segN 𝔸 E).T X} {f : X → (Seg.segN 𝔸 E).T Y}
    (hs : Within K E s) (hf : ∀ x, Within K E (f x)) : Within K E ((Seg.segN 𝔸 E).bind s f) := by
  exact wrap_bound h (bind_bound (a := s.1) (f := fun x => (f x).1) hs hf)

theorem within_dagger (h : WaitBound K E) {f : X → (Seg.segN 𝔸 E).T (Y ⊕ X)}
    (hf : ∀ x, Within K E (f x)) (x : X) : Within K E ((Seg.segN 𝔸 E).dagger f x) := by
  exact wrap_bound h (dagger_bound (f := fun x => (f x).1) hf x)

end Silmaril.SSA.ResumptionModel.Proofs
