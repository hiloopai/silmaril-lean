module

public import Silmaril.Calculi.ForspCBPV.Reference
import Silmaril.Proofs.Calculi.ForspCBPV.Divergence

/-!
# Sound embeddings in Forsp

The theorems preserve successful weak evaluation and infinite evaluation.
For a relational primitive specification these are existence claims.
-/

public section
namespace Silmaril.Calculi.ForspCBPV

variable {D P W : Type} {M : Model D P W} {δ : Ops D}

/-! ## Determinism and divergence -/

theorem Eval.deterministic {ρ m t t'} (h : Eval δ ρ m t) (h' : Eval δ ρ m t') : t = t' := by
  induction h generalizing t' <;> cases h' <;> grind

theorem CBN.Eval.deterministic {ρ : CBN.Context D} {m t t'} (h : CBN.Eval ρ m t)
    (h' : CBN.Eval ρ m t') : t = t' := by
  induction h generalizing t' <;> cases h' <;> grind

theorem CBV.Eval.deterministic {ρ : CBV.Context D} {m t t'} (h : CBV.Eval ρ m t)
    (h' : CBV.Eval ρ m t') : t = t' := by
  induction h generalizing t' <;> cases h' <;> grind

theorem Infinite.uncons {α : Type} {R : α → α → Prop} {a : α} (h : Infinite R a) :
    ∃ b, R a b ∧ Infinite R b := by
  obtain ⟨path, rfl, steps⟩ := h
  exact ⟨path 1, steps 0, fun i => path (i + 1), rfl, fun i => steps (i + 1)⟩

theorem Eval.not_diverges {ρ m t} (h : Eval δ ρ m t) : ¬ Diverges δ ρ m := by
  simp only [Diverges]
  induction h <;> intro hd <;> obtain ⟨b, edge, tail⟩ := hd.uncons <;> cases edge <;>
    grind [Eval.deterministic]

theorem CBN.Eval.not_diverges {ρ : CBN.Context D} {m t} (h : CBN.Eval ρ m t) :
    ¬ CBN.Diverges ρ m := by
  simp only [CBN.Diverges]
  induction h <;> intro hd <;> obtain ⟨b, edge, tail⟩ := hd.uncons <;> cases edge <;>
    grind [CBN.Eval.deterministic]

theorem CBV.Eval.not_diverges {ρ : CBV.Context D} {m t} (h : CBV.Eval ρ m t) :
    ¬ CBV.Diverges ρ m := by
  simp only [CBV.Diverges]
  induction h <;> intro hd <;> obtain ⟨b, edge, tail⟩ := hd.uncons <;> cases edge <;>
    grind [CBV.Eval.deterministic]

/-! ## Source equations -/

theorem fix_iff {ρ x m t} : Eval δ ρ (.fix x m) t ↔ Eval δ (ρ.unfold x m) m t :=
  ⟨fun h => by cases h; assumption, Eval.fix⟩

/-- A forced thunk uses its capture even in a different scope. -/
theorem force_closure_iff {ρ v m σ t} (hv : Value.eval ρ v = some (.thunk m σ)) :
    Eval δ ρ (.force v) t ↔ Eval δ σ m t := by
  refine ⟨fun h => ?_, Eval.force hv⟩
  cases h <;> grind

theorem force_thunk_iff {ρ m t} : Eval δ ρ (.force (.thunk m)) t ↔ Eval δ ρ m t :=
  force_closure_iff rfl

theorem force_self_iff {ρ v x m σ t} (hv : Value.eval ρ v = some (.self x m σ)) :
    Eval δ ρ (.force v) t ↔ Eval δ σ (.fix x m) t := by
  rw [fix_iff]
  refine ⟨fun h => ?_, Eval.recur hv⟩
  cases h <;> grind

theorem app_lam_iff {ρ x m v a t} (hv : Value.eval ρ v = some a) :
    Eval δ ρ (.app (.lam x m) v) t ↔ Eval δ (.bind x a ρ) m t := by
  refine ⟨fun h => ?_, Eval.app hv .lam⟩
  cases h with | app ha hl _ => cases hl; grind

theorem bind_ret_iff {ρ x n v a t} (hv : Value.eval ρ v = some a) :
    Eval δ ρ (.bind (.ret v) x n) t ↔ Eval δ (.bind x a ρ) n t := by
  refine ⟨fun h => ?_, Eval.bind (.ret hv)⟩
  cases h with | bind hm _ => cases hm; grind

/-! ## Machine embeddings -/

theorem Ident.key_injective {x y : Ident} (h : x.key = y.key) : x = y :=
  Proofs.key_injective h

/-- Y applied to any closure enters its body with a delayed self-call
on top of the ambient stack, in the functional's captured environment. -/
theorem y_unfold {ρ e} (he : Matches M ρ e) (body : Object D P) (closed : Bindings D P)
    (i : Nat) (rest : Object D P) (s : List (Object D P)) (w : W)
    (k : List (Object D P × Bindings D P)) :
    let f := Forsp.Obj.closure body closed i
    ∃ j l u ks, Advances M (cfg (.pair Code.y (Code.word "force" rest)) e (f :: s) w k)
      (cfg body closed (recursiveThunk f e j l :: s) u ks) ∧ Restores M ks rest e k :=
  Proofs.y_unfold he body closed i rest s w k

/-- Every self-call re-enters the same functional with the same
captured half of Y. Only the outer thunk's allocation label is renewed. -/
theorem self_unfold {ρ e σ caller} (he : Matches M ρ e) (hc : Matches M σ caller)
    (body : Object D P) (closed : Bindings D P) (i j l : Nat) (rest : Object D P)
    (s : List (Object D P)) (w : W) (k : List (Object D P × Bindings D P)) :
    let f := Forsp.Obj.closure body closed i
    ∃ ks, Advances M (cfg (Code.word "force" rest) caller (recursiveThunk f e j l :: s) w k)
      (cfg body closed (recursiveThunk f e j (M.alloc w).1 :: s) (M.alloc w).2 ks) ∧
      Restores M ks rest caller k :=
  Proofs.self_unfold he hc body closed i j l rest s w k

theorem value_sound {ρ v a e} (he : Matches M ρ e) (hv : Value.eval ρ v = some a)
    (r : Object D P) (s : List (Object D P)) (w : W) (k : List (Object D P × Bindings D P)) :
    ∃ o u, Represents M a o ∧ Advances M (cfg (Code.value v r) e s w k) (cfg r e (o :: s) u k) :=
  Proofs.value he hv r s w k

/-- The live prefix leaves exactly one encoded terminal above the caller's
stack, with the original lexical environment, code suffix and frames. -/
theorem comp_sound {ρ m t e} (h : Eval M.ops ρ m t) (he : Matches M ρ e)
    (r : Object D P) (s : List (Object D P)) (w : W) (k : List (Object D P × Bindings D P)) :
    ∃ o u, Encodes M t o ∧ Advances M (cfg (Code.comp m r) e s w k) (cfg r e (o :: s) u k) :=
  Proofs.executes h he r s w k

theorem comp_diverges {ρ m e} (h : Diverges M.ops ρ m) (he : Matches M ρ e)
    (r : Object D P) (s : List (Object D P)) (w : W) (k : List (Object D P × Bindings D P)) :
    Forsp.Diverges M.rules M.rel (cfg (Code.comp m r) e s w k) :=
  Proofs.diverges h he r s w k

theorem compile_sound {m t} (h : Eval M.ops .nil m t) (s : List (Object D P)) (w : W) :
    ∃ o, Encodes M t o ∧ Returns M (compile m) s w o :=
  Proofs.sound h s w

/-- On ground results the representation fixes the object exactly. -/
theorem compile_literal {m d} (h : Eval M.ops .nil m (.ret (.lit d))) (s : List (Object D P))
    (w : W) : Returns M (compile m) s w (.data d) := by
  obtain ⟨_, ho, run⟩ := compile_sound h s w
  cases ho with
  | ret hv => cases hv; exact run

theorem compile_diverges {m} (h : Diverges M.ops .nil m) (s : List (Object D P)) (w : W) :
    Forsp.Diverges M.rules M.rel (.start (compile m) M.base s w) :=
  Proofs.compile_diverges h s w

/-! ## Lambda embeddings -/

theorem CBV.translate_sound {ρ m v σ} (h : CBV.Eval ρ m v) (he : CBV.Matches ρ σ) :
    ∃ w, CBV.Represents v w ∧ ForspCBPV.Eval δ σ (CBV.translate m) (.ret w) :=
  Proofs.cbv h he

theorem CBN.translate_sound {ρ m v} (h : CBN.Eval ρ m v) :
    ForspCBPV.Eval δ ρ.embed (CBN.translate m) v.embed :=
  Proofs.cbn h

theorem CBV.translate_diverges {ρ σ m} (h : CBV.Diverges ρ m) (he : CBV.Matches ρ σ) :
    ForspCBPV.Diverges δ σ (CBV.translate m) :=
  Proofs.cbv_diverges h he

theorem CBN.translate_diverges {ρ m} (h : CBN.Diverges ρ m) :
    ForspCBPV.Diverges δ ρ.embed (CBN.translate m) :=
  Proofs.cbn_diverges h

theorem CBV.compile_sound {m v} (h : CBV.Eval .nil m v) (s : List (Object D P)) (w : W) :
    ∃ a o, CBV.Represents v a ∧ Encodes M (.ret a) o ∧ Returns M (CBV.compile m) s w o := by
  obtain ⟨a, ha, hm⟩ := CBV.translate_sound (δ := M.ops) h .nil
  obtain ⟨o, ho, run⟩ := ForspCBPV.compile_sound hm s w
  exact ⟨a, o, ha, ho, run⟩

theorem CBN.compile_sound {m v} (h : CBN.Eval .nil m v) (s : List (Object D P)) (w : W) :
    ∃ o, Encodes M v.embed o ∧ Returns M (CBN.compile m) s w o :=
  ForspCBPV.compile_sound (CBN.translate_sound h) s w

theorem CBV.compile_diverges {m} (h : CBV.Diverges .nil m) (s : List (Object D P)) (w : W) :
    Forsp.Diverges M.rules M.rel (.start (CBV.compile m) M.base s w) :=
  ForspCBPV.compile_diverges (CBV.translate_diverges h .nil) s w

theorem CBN.compile_diverges {m} (h : CBN.Diverges .nil m) (s : List (Object D P)) (w : W) :
    Forsp.Diverges M.rules M.rel (.start (CBN.compile m) M.base s w) :=
  ForspCBPV.compile_diverges (CBN.translate_diverges h) s w

/-! ## Reference executions -/

/-- The force installation agrees instruction for instruction with the
reference program, including the closure body. -/
theorem compile_forceDef (m : Comp Int64) :
    compile m = Forsp.Examples.forceDef.foldr (fun v k => .pair v k) (Code.comp m .nil) :=
  rfl

/-- The closure created first by the shared recursion program has body Y. -/
theorem Code.y_reference : Forsp.Examples.recursion.head? = some Code.y :=
  rfl

/-- Reference allocation does not perform input or output. -/
theorem Allocations.reference_io {w u} (h : Allocations reference w u) :
    w.input = u.input ∧ w.output = u.output := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step _ ih => exact ih

/-- In the reference instance each relational return determines the exact
executable result for every sufficiently large budget. -/
theorem Returns.run {code o} (h : Returns reference code [] {} o) :
    ∃ n u, Allocations reference {} u ∧
      ∀ fuel ≥ n, run fuel code = .done ⟨reference.initial 1, [o], u⟩ := by
  obtain ⟨n, u, steps, hw⟩ := h
  exact ⟨n, u, hw, fun _ hn => (Forsp.run_terminal_iff (r := .done _) True.intro).mp ⟨n, hn, steps⟩⟩

theorem run_diverges {code} (h : Forsp.Diverges reference.rules reference.rel
    (.start code reference.base [] {})) : ∀ fuel, ∃ c, run fuel code = .more c :=
  Forsp.diverges_iff.mp h

end Silmaril.Calculi.ForspCBPV
