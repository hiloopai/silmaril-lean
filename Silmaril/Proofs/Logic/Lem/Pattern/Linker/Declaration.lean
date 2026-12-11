module

public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Proofs

open Core Elaboration

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F} {n : Nat} {a : Ty n}
  {w v z : World} {k : Key} {sig : Scheme}

theorem total (p : Pat M a) (h : total? p = true) : Total p := by
  intro δ x
  simp only [total?, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact p.matches_of_irrefutable δ x _ h
  · exact p.cube_sound h δ x _ (by simp [Cube.accepts])

theorem export_map {hd : v.types = I} {t : Body F sig}
    (hh : Export v.frame hd k t M) (f : Extension v z) :
    Export z.frame (f.types_eq.trans hd) k t M := by
  obtain ⟨c, hc, eq⟩ := hh
  refine ⟨f.hom _ c, f.lookup hc, fun δ => ?_⟩
  exact (congrFun (congrFun (congrFun (f.runtimeAt_reduct hd) _) c) δ).trans (eq δ)

theorem export_new (f : Extension w v) (k : Key) (t : Body w.frag sig) :
    Export (v.extend k sig (t.map f.hom)).frame (I := w.types) f.types_eq k t w.runtime := by
  let _ := w.types
  refine ⟨.inr .fresh, by simp [World.frame, World.extend], fun δ => ?_⟩
  have applied (D : TypeModel) (hd : v.types = D) :
      ((v.extend k sig (t.map f.hom)).frame.runtimeAt hd) _ (.inr .fresh) δ =
        (t.map f.hom).value (v.runtimeAt hd) δ := by cases hd; rfl
  exact (applied w.types f.types_eq).trans (by simp only [Term.value, Term.eval_map, f.runtime_reduct])

theorem binds {v : Frame} {hd : v.types = I} {s : Scope} {p : Pat M a} {u : Closed F a}
    (h : Total p) (values : ∀ i, Export v hd (key s (p.scope []) i) (project p u i) M) :
    Binds v hd s p u := by
  intro δ
  obtain ⟨σ, hs⟩ := h δ (u.value M δ)
  refine ⟨σ, hs, fun i => ?_⟩
  obtain ⟨c, hc, eq⟩ := values i
  exact ⟨c, hc, (eq δ).trans (p.eval_feed (l := []) δ u (.var i) _ σ hs)⟩

theorem map_bindings {hd : v.types = I} {s : Scope} {p : Pat M a} {u : Closed F a}
    (h : Binds v.frame hd s p u) (f : Extension v z) :
    Binds z.frame (f.types_eq.trans hd) s p u := by
  intro δ
  obtain ⟨σ, hm, hc⟩ := h δ
  refine ⟨σ, hm, fun i => ?_⟩
  obtain ⟨c, hk, eq⟩ := hc i
  exact ⟨f.hom _ c, f.lookup hk,
    (congrFun (congrFun (congrFun (f.runtimeAt_reduct hd) _) c) δ).trans eq⟩

theorem value {v : Frame} {hd : v.types = I} {s : Scope} {p : Pat M a} {u : Closed F a}
    (h : Binds v hd s p u) (δ : TyEnv n) {σ : Env δ (p.scope []).ctx}
    (hm : p.Matches δ (u.value M δ) [] (fun i => i.elim0) σ)
    (i : Fin (p.scope []).length) (c : v.frag.Const (scheme (p.scope []) i))
    (hc : v.lookup (key s (p.scope []) i) = some ⟨_, c⟩) :
    v.runtimeAt hd _ c δ = σ i := by
  obtain ⟨τ, ht, values⟩ := h δ
  have eq := p.matches_unique δ _ _ ht hm
  subst τ
  obtain ⟨d, hk, he⟩ := values i
  rw [hc] at hk
  cases hk
  exact he

end Silmaril.Logic.Lem.Pattern.Linker.Proofs
