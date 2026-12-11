module

public import Silmaril.Logic.Lem.Directives.Inactive.Defs
import Silmaril.Logic.Lem.Elaboration.Thms

namespace Silmaril.Logic.Lem.Directives.Inactive.Proofs
open CrossTarget Elaboration
attribute [local instance] Elaboration.instDecidableEqSpan

private def Between (w v u : World) := Nonempty (Extension w u) ∧ Nonempty (Extension u v)

private theorem widen {w v a b u} (left : Extension w a) (right : Extension b v)
    (h : Between a b u) : Between w v u :=
  ⟨h.1.map left.comp, h.2.map (fun x => x.comp right)⟩

private def InRange (s : Start) (u : World) := s.world = u ∨ ∃ j, (j, u) ∈ s.steps

private theorem ordinary_world {w v js u} (c : Code w js v)
    (h : w = u ∨ ∃ j, (j, u) ∈ ordinary c) : Between w v u := by
  induction c with
  | done w =>
    obtain rfl | ⟨_, m⟩ := h
    · exact ⟨⟨.id _⟩, ⟨.id _⟩⟩
    · cases m
  | install i ok more ih =>
    obtain rfl | ⟨_, m⟩ := h
    · exact ⟨⟨.id _⟩, ⟨i.extension.comp more.extension⟩⟩
    · cases m
  | defn sig b _ fresh more ih =>
    obtain rfl | ⟨j, m⟩ := h
    · exact ⟨⟨.id _⟩, ⟨(.add _ _ sig.scheme b.term fresh.1 _ : Extension ..).comp more.extension⟩⟩
    refine widen (.add _ _ sig.scheme b.term fresh.1 _) (.id _) (ih ?_)
    rcases List.mem_cons.mp m with e | m
    · exact .inl (Prod.mk.inj e).2.symm
    · exact .inr ⟨j, m⟩
  | claim b more ih =>
    apply ih
    obtain eq | ⟨j, m⟩ := h
    · exact .inl eq
    rcases List.mem_cons.mp m with e | m
    · exact .inl (Prod.mk.inj e).2.symm
    · exact .inr ⟨j, m⟩

private theorem after_world {w v js u l a} (c : Code w js v)
    (m : a ∈ after l c) (h : InRange a u) :
    Between w v u ∧ ∃ s d p, Job.install s d p ∈ js ∧ a.scope = s.install p d.val := by
  induction c with
  | done => cases m
  | defn sig b _ fresh _ ih =>
    obtain ⟨range, s, d, p, mem, eq⟩ := ih m
    exact ⟨widen (.add _ _ sig.scheme b.term fresh.1 _) (.id _) range, s, d, p, .tail _ mem, eq⟩
  | claim _ _ ih =>
    obtain ⟨range, s, d, p, mem, eq⟩ := ih m
    exact ⟨range, s, d, p, .tail _ mem, eq⟩
  | install i _ more ih =>
    simp only [after] at m
    split at m
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨widen i.extension (.id _) (ordinary_world more h), _, _, _, .head _, rfl⟩
    · obtain ⟨range, s, d, p, mem, eq⟩ := ih m
      exact ⟨widen i.extension (.id _) range, s, d, p, .tail _ mem, eq⟩

private def InFile (s : Scope) (f : Surface.File) :=
  ∃ n, moduleName f = some n ∧ BlockIn [n] f.decls s.path s.block ∧ s.remaining ⊆ s.block

private theorem files {t r w fs out v l a u} (c : Files t r w fs out v)
    (m : a ∈ starts l c) (h : InRange a u) : Between w v u ∧ ∃ f ∈ fs, InFile a.scope f := by
  induction c with
  | nil => cases m
  | @cons reg w f mid fs out v typed more ih =>
    simp only [starts] at m
    split at m
    · split at m
      · obtain rfl := List.mem_singleton.mp m
        exact ⟨widen (.id _) more.extension (ordinary_world typed.code h),
          f, .head _, typed.name, typed.named, .root, fun _ e => e⟩
      · obtain ⟨range, s, d, p, job, eq⟩ := after_world typed.code m h
        let b : Build t reg w [f] := ⟨_, .refl _, _, _, .cons typed (.nil _ _)⟩
        obtain ⟨x, hx, n, hn, _, block, pre, ds, _, _, all, tail, _⟩ :=
          b.install_site (List.mem_append_left _ job)
        obtain rfl := List.mem_singleton.mp hx
        rw [eq]
        refine ⟨widen (.id _) more.extension range, _, .head _, n, hn, block, ?_⟩
        change s.remaining.tail ⊆ s.block
        rw [tail, all]
        exact fun _ e => List.mem_append_right _ (.tail _ e)
    · obtain ⟨range, g, mem, inside⟩ := ih m
      exact ⟨widen typed.code.extension (.id _) range, g, .tail _ mem, inside⟩

private theorem inRange {t l s w js q v} (h : Walk t l s w js q v) :
    w = v ∨ ∃ j, (j, v) ∈ js := by
  induction h with
  | here => exact .inl rfl
  | enter _ _ ih | lexical _ _ _ _ ih => exact ih
  | job _ _ _ _ _ ih =>
    rcases ih with rfl | ⟨j, m⟩
    · exact .inr ⟨_, .head _⟩
    · exact .inr ⟨j, .tail _ m⟩

public theorem world {t r w fs out v l a s u} (c : Files t r w fs out v)
    (m : a ∈ starts l c) {target} (walk : Walk target l a.scope a.world a.steps s u) :
    Nonempty (Extension w u) ∧ Nonempty (Extension u v) :=
  (files c m (inRange walk)).1

private theorem ordinary_notes {w v js u j} (c : Code w js v) (m : (j, u) ∈ ordinary c) :
    HEq u.notes w.notes := by
  induction c with
  | done | install => cases m
  | defn _ _ _ _ _ ih | claim _ _ ih =>
    rcases List.mem_cons.mp m with e | m
    · cases (Prod.mk.inj e).2; rfl
    · exact ih m

private theorem after_notes {w v js u j a l} (c : Code w js v) (m : a ∈ after l c) (h : (j, u) ∈ a.steps) :
    HEq u.notes a.world.notes := by
  induction c with
  | done => cases m
  | defn _ _ _ _ _ ih | claim _ _ ih => exact ih m
  | install _ _ more ih =>
    simp only [after] at m
    split at m
    · obtain rfl := List.mem_singleton.mp m
      exact ordinary_notes more h
    · exact ih m

private theorem file_notes {t r w fs out v l a u j} (c : Files t r w fs out v)
    (m : a ∈ starts l c) (h : (j, u) ∈ a.steps) : HEq u.notes a.world.notes := by
  induction c with
  | nil => cases m
  | cons typed more ih =>
    simp only [starts] at m
    split at m
    · split at m
      · obtain rfl := List.mem_singleton.mp m
        exact ordinary_notes typed.code h
      · exact after_notes typed.code m h
    · exact ih m

public theorem notes {ss t k l} {d : Spine t ss} (s : Site d k l) :
    HEq s.world.notes s.first.world.notes := by
  rcases inRange s.reached with eq | ⟨_, mem⟩
  · rw [eq]
  · exact file_notes d.development.files s.origin mem

private theorem advance {t s x mid js f} (h : Action t s x mid js) (eq : mid.path = s.path)
    (inside : InFile s f) : InFile mid f := by
  have block : mid.block = s.block := by cases h <;> rfl
  have tail : mid.remaining = s.remaining.tail := by cases h <;> rfl
  obtain ⟨n, hn, decls, sub⟩ := inside
  unfold InFile
  rw [eq, block, tail]
  exact ⟨n, hn, decls, fun _ e => sub (List.mem_of_mem_tail e)⟩

private theorem original {t l s w js q v f} (h : Walk t l s w js q v) (inside : InFile s f) :
    InFile q f ∧ ∃ d xs, q.remaining = d :: xs ∧ d.span = l := by
  induction h with
  | here eq sp => exact ⟨inside, _, _, eq, sp⟩
  | enter rem _ ih =>
    obtain ⟨n, hn, b, sub⟩ := inside
    exact ih ⟨n, hn, .child b (sub (rem.symm ▸ List.mem_cons_self ..)), fun _ e => e⟩
  | lexical _ action path _ ih | job _ action path _ _ ih => exact ih (advance action path inside)

public theorem exactSource {ss t k l node} {d : Spine t ss} (s : Site d k l)
    (src : (k, ⟨l, node⟩) ∈ declarations d.source.inputs) :
    s.scope.remaining.head? = some ⟨l, node⟩ := by
  obtain ⟨_, f, hf, inside⟩ := files d.development.files s.origin (inRange s.reached)
  obtain ⟨⟨n, hn, b, sub⟩, x, xs, eq, sp⟩ := original s.reached inside
  have mem := declarations_mem (d.development.perm.mem_iff.mpr hf) hn b (sub (eq.symm ▸ List.mem_cons_self ..))
  have p : (_, x) ∈ atSpan d.source.inputs l := List.mem_filter.mpr ⟨mem, by simp [sp]⟩
  have r : (k, ⟨l, node⟩) ∈ atSpan d.source.inputs l := List.mem_filter.mpr ⟨src, by simp⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp s.unique
  rw [ha, List.mem_singleton] at p r
  rw [eq, (Prod.mk.inj (p.trans r.symm)).2]
  rfl

end Silmaril.Logic.Lem.Directives.Inactive.Proofs

namespace Silmaril.Logic.Lem.Directives.Linker.Proofs
open Core Elaboration Indreln.Binders
variable {F : Fragment} {T : TypeModel} {n d k : Nat} {Γ : Ctx n d}

public theorem instance_value (M : Model F) (r : Ref F n) (b : Body F r.scheme) (δ : TyEnv n) (ρ : Env δ Γ) :
    (insertBody r b).eval M δ ρ = instanceValue M r b δ := by
  refine (eval_rename M δ (Inline.instantiate r.args (Δ := Fin.elim0) (fun i => i.elim0) b)
    (fun i => i.elim0) ρ).trans ?_
  apply eq_of_heq
  exact (Inline.eval_instantiate M δ r.args b _ _ (fun i => i.elim0) (fun i => i.elim0)).trans (cast_heq _ _).symm

private theorem cast_eval {a b : Ty n} (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ) (e : a = b)
    (f : Term F Γ a) : (e ▸ f : Term F Γ b).eval M δ ρ = e ▸ f.eval M δ ρ := by cases e; rfl

public theorem use_iff (M : Model F) (r : Ref F n) (b : Body F r.scheme) (δ : TyEnv n) (ρ : Env δ Γ)
    (args : Ctx n k) (result : Ty n) (e : r.type = Ty.arrows args result) (xs : ∀ i, Term F Γ (args i)) :
    (beta (Term.apps (e ▸ insertBody r b) xs)).eval M δ ρ = (Term.apps (e ▸ Term.global r) xs).eval M δ ρ ↔
      Curried.uncurry δ args result (e ▸ instanceValue M r b δ) (fun i => (xs i).eval M δ ρ) =
      Curried.uncurry δ args result (e ▸ r.eval M δ) (fun i => (xs i).eval M δ ρ) := by
  rw [eval_beta, Term.eval_apps, Term.eval_apps, cast_eval, cast_eval, instance_value]
  rfl

end Silmaril.Logic.Lem.Directives.Linker.Proofs
