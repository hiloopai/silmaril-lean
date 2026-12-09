module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarTyping

/-! # Proofs: function entry for the scalar subprofile

See `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Thms` for the statements.

* `entry_eq`: binding scalar parameters runs as `bindParam`. `resolveValType` returns a scalar
  type unchanged, and `fresh` makes the next cell.
* `envOk_params`: by induction from the last parameter. A fresh cell does not disturb the
  cells already bound.
* `varsAgree_params`: the fragment's variable list is `paramEntries` with Core types.
* `lowerEntry_fold`: with distinct names that are not reserved, `Namespace.add` keeps each
  name. `idMatches_eq`: the resolver finds a parameter at its position, uniquely.
-/

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs.Entry

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Fragment
open Silmaril.Wasm.Wax.Full.Elab

theorem forIn_params (env : ModuleEnv)
    (f : Option Ident × Wax.Full.ValType → PUnit → ElabM (ForInStep PUnit))
    (hf : ∀ σ p, f (p.1, p.2.full) PUnit.unit env σ = .ok (.yield PUnit.unit, bindParam σ p)) :
    ∀ (ps : List (Option Ident × Scalar)) σ,
      forIn (toParams ps) PUnit.unit f env σ = .ok (PUnit.unit, ps.foldl bindParam σ)
  | [], σ => rfl
  | p :: ps, σ => by
    simp only [toParams, List.map_cons, List.forIn_cons, List.foldl_cons]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hf]
    exact forIn_params env f hf ps _

theorem elabFuncWith_eq (cfg : Config) (params : List (Option Ident × Wax.Full.ValType))
    results body loc label :
    elabFuncWith cfg params results body loc label =
      withScope (bindParamsM params >>= fun _ => funcBody cfg results body loc label) := by
  unfold elabFuncWith withScope bindParamsM funcBody
  rfl

theorem entry_eq (cfg : Config) (ps : List (Option Ident × Scalar)) (results body loc label)
    (menv : ModuleEnv) (σ : State) :
    elabFuncWith cfg (toParams ps) results body loc label menv σ =
      (elabFuncWith cfg [] results body loc label menv (ps.foldl bindParam σ)).map
        (fun p => (p.1, { p.2 with locals := σ.locals })) := by
  rw [elabFuncWith_eq, elabFuncWith_eq]
  generalize funcBody cfg results body loc label = R
  unfold withScope bindParamsM
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    liftM, monadLift, MonadLift.monadLift, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rw [forIn_params menv _ ?hf ps σ]
  case hf =>
    intro σ1 p
    rcases p with ⟨_ | n, k⟩
    · rfl
    · cases k <;> rfl
  simp only [List.forIn_nil, pure, ReaderT.pure, StateT.pure, Except.pure]
  cases R menv (ps.foldl bindParam σ) <;> rfl

theorem run_entry (cfg : Config) (ps : List (Option Ident × Scalar)) (results body loc label)
    (menv : ModuleEnv) :
    Elab.run menv (elabFuncWith cfg (toParams ps) results body loc label) =
      (elabFuncWith cfg [] results body loc label menv (ps.foldl bindParam {})).map
        (fun p => (p.1, p.2.store)) := by
  unfold Elab.run
  simp only [ReaderT.run, StateT.run]
  rw [entry_eq]
  cases elabFuncWith cfg [] results body loc label menv (ps.foldl bindParam {}) <;> rfl

theorem paramEntries_snoc (qs : List (Option Ident × Scalar)) (p : Option Ident × Scalar) :
    paramEntries (qs ++ [p]) =
      (p.1.map fun n => (n.desc, qs.length, p.2)).toList ++ paramEntries qs := by
  simp only [paramEntries, List.zipIdx_append, List.filterMap_append, List.reverse_append]
  rcases p with ⟨_ | n, k⟩ <;> simp [List.zipIdx]

theorem envOk_params : ∀ ps : List (Option Ident × Scalar),
    EnvOk (paramsΓ ps) (ps.foldl bindParam {}) ∧ (ps.foldl bindParam {}).uninit = [] := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil => exact ⟨fun x i k h => by simp [paramsΓ, paramEntries] at h, rfl⟩
  | append_singleton qs p ih =>
    obtain ⟨ih, hu⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases p with ⟨_ | n, k⟩
    · refine ⟨fun x i k' h => ?_, hu⟩
      simp only [paramsΓ, paramEntries_snoc, Option.map_none, Option.toList_none,
        List.nil_append] at h
      exact ih x i k' h
    · refine ⟨fun x i k' h => ?_, hu⟩
      simp only [paramsΓ, paramEntries_snoc, Option.map_some, Option.toList_some,
        List.singleton_append, List.lookup_cons] at h
      simp only [bindParam, List.lookup_cons, hu, List.not_mem_nil, not_false_eq_true, and_true]
      split at h
      · next hx =>
        cases h
        refine ⟨⟨_, n.loc⟩, ?_, ⟨none, Proofs.UF.make_get_new _ _⟩⟩
        simp_all
      · next hx =>
        obtain ⟨li, h1, h2, -⟩ := ih x i k' h
        refine ⟨li, ?_, Proofs.UF.cellTy_frame h2 (Proofs.UF.make_frame _ _)⟩
        simp_all

theorem lookup_map_snd {β γ : Type} (f : β → γ) (x : String) :
    ∀ l : List (String × β), (l.map fun e => (e.1, f e.2)).lookup x = (l.lookup x).map f
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all [lookup_map_snd f x l]

theorem fragParamVars_eq (ps : List (Option Ident × Scalar)) :
    fragParamVars (ps.map (·.1.map (·.desc))) (ps.map (·.2.core)) =
      (paramEntries ps).map fun e => (e.1, e.2.1, e.2.2.core) := by
  simp only [fragParamVars, paramEntries, List.zip_map', List.zipIdx_map, List.filterMap_map,
    List.map_reverse]
  congr 1
  rw [List.map_filterMap]
  congr 1
  funext ⟨⟨n, k⟩, i⟩
  cases n <;> rfl

theorem varsAgree_params (ps : List (Option Ident × Scalar)) (ctx : Wax.Elab.FCtx)
    (h : ctx.vars = fragParamVars (ps.map (·.1.map (·.desc))) (ps.map (·.2.core))) :
    VarsAgree (paramsΓ ps) ctx := by
  intro x i k hx
  rw [h, fragParamVars_eq, lookup_map_snd (fun e : Nat × Scalar => (e.1, e.2.core))]
  simp only [paramsΓ] at hx
  simp [hx]

/-- The names of the named lowering parameters. -/
def locNames (sps : List (Located (Option Ident × Wax.Full.ValType))) : List String :=
  sps.filterMap (·.desc.1.map (·.desc))

theorem lookup_ones_none {x : String} : ∀ R : List String, x ∉ R → (R.map (·, 1)).lookup x = none
  | [], _ => rfl
  | y :: R, h => by
    have hy : (x == y) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; exact h (e ▸ List.mem_cons_self)
    simp only [List.map_cons, List.lookup_cons, hy]
    exact lookup_ones_none R (fun hm => h (List.mem_cons_of_mem _ hm))

theorem lookup_diag {x : String} (l : List (String × String)) :
    ∀ L : List String, x ∈ L → ((L.map fun y => (y, y)) ++ l).lookup x = some x
  | [], h => by simp at h
  | y :: L, h => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons]
    split
    · next hxy => simp only [beq_iff_eq] at hxy; rw [hxy]
    · next hxy =>
      have : x ∈ L := by
        rcases List.mem_cons.1 h with e | e
        · subst e; simp at hxy
        · exact e
      exact lookup_diag l L this

theorem lowerEntry_fold :
    ∀ (sps : List (Located (Option Ident × Wax.Full.ValType))) (s : Lower.LState),
    (∀ x ∈ locNames sps, s.ns.existing.lookup x = none) → (locNames sps).Nodup →
    (sps.foldl lowerParam s).locals = ((locNames sps).reverse.map fun x => (x, x)) ++ s.locals
  | [], s, _, _ => rfl
  | p :: sps, s, hfresh, hnd => by
    rcases p with ⟨⟨_ | n, t⟩, l⟩
    · simp only [locNames, List.filterMap_cons, Option.map_none, List.foldl_cons, lowerParam]
        at hfresh hnd ⊢
      exact lowerEntry_fold sps s hfresh hnd
    · simp only [locNames, List.filterMap_cons, Option.map_some, List.foldl_cons,
        List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hfresh hnd ⊢
      obtain ⟨hn, hrest⟩ := hfresh
      have hadd : s.ns.add n.desc = (n.desc, ⟨(n.desc, 1) :: s.ns.existing⟩) := by
        simp [Lower.Namespace.add, hn]
      simp only [lowerParam, hadd]
      rw [lowerEntry_fold sps _ ?_ hnd.2]
      · simp [locNames]
      · intro x hx
        have hne : (x == n.desc) = false := by
          simp only [beq_eq_false_iff_ne]; rintro rfl; exact hnd.1 hx
        simp only [List.lookup_cons, hne]
        exact hrest x hx

theorem paramNames_snoc (qs : List (Option Ident × Scalar)) (p : Option Ident × Scalar) :
    paramNames (qs ++ [p]) = paramNames qs ++ (p.1.map (·.desc)).toList := by
  rcases p with ⟨_ | n, k⟩ <;> simp [paramNames]

theorem mem_of_paramsΓ (x : String) : ∀ ps : List (Option Ident × Scalar),
    paramsΓ ps x ≠ none → x ∈ paramNames ps := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil => simp [paramsΓ, paramEntries]
  | append_singleton qs p ih =>
    intro h
    rw [paramNames_snoc]
    rcases p with ⟨_ | n, k⟩
    · simp only [paramsΓ, paramEntries_snoc] at h; simpa using ih h
    · simp only [paramsΓ, paramEntries_snoc, Option.map_some, Option.toList_some,
        List.singleton_append, List.lookup_cons] at h
      split at h
      · next hx => simp only [beq_iff_eq] at hx; simp [hx]
      · simpa using Or.inl (ih h)

/-- The resolver's matches for `x` among the parameter ids. -/
def idMatches (x : String) (l : List (Option String)) (n : Nat) : List Nat :=
  ((l.zipIdx n).filter (·.1 == some x)).map (·.2)

theorem idMatches_eq (x : String) : ∀ ps : List (Option Ident × Scalar), (paramNames ps).Nodup →
    idMatches x (paramIds ps) 0 = ((paramsΓ ps x).map (·.1)).toList := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil => intro; rfl
  | append_singleton qs p ih =>
    intro hnd
    rw [paramNames_snoc] at hnd
    have hq := ih (List.Nodup.sublist (List.sublist_append_left _ _) hnd)
    simp only [idMatches, paramIds, List.map_append, List.zipIdx_append, List.filter_append,
      List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.length_map,
      Nat.zero_add] at hq ⊢
    rw [hq]
    rcases p with ⟨_ | n, k⟩
    · simp [paramsΓ, paramEntries_snoc]
    · simp only [paramsΓ, paramEntries_snoc, Option.map_some, Option.toList_some,
        List.singleton_append, List.lookup_cons]
      by_cases hx : x = n.desc
      · subst hx
        have hnot : paramsΓ qs n.desc = none := by
          by_contra hc
          have := mem_of_paramsΓ _ qs hc
          simp only [Option.map_some, Option.toList_some, List.nodup_append] at hnd
          exact hnd.2.2 _ this _ (List.mem_singleton_self _) rfl
        simp only [paramsΓ] at hnot
        simp
        simpa using hnot
      · have hx' : (x == n.desc) = false := by simpa using hx
        have hx'' : (some n.desc == some x) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; exact fun e => hx e.symm
        simp [hx', hx'']

theorem idMatches_none (x : String) :
    ∀ (l : List (Option String)) n, some x ∉ l → idMatches x l n = []
  | [], _, _ => rfl
  | y :: l, n, h => by
    have hy : (y == some x) = false := by
      simp only [beq_eq_false_iff_ne]; rintro rfl; exact h List.mem_cons_self
    simp only [idMatches, List.zipIdx_cons, List.filter_cons, hy] at *
    exact idMatches_none x l (n + 1) (fun hm => h (List.mem_cons_of_mem _ hm))

theorem locNames_eq (ps : List (Option Ident × Scalar))
    (sps : List (Located (Option Ident × Wax.Full.ValType)))
    (hs : sps.map (·.desc.1) = ps.map (·.1)) :
    locNames sps = paramNames ps := by
  have : locNames sps = (sps.map (·.desc.1)).filterMap (Option.map (·.desc)) := by
    simp [locNames, List.filterMap_map]
  rw [this, hs]; simp [paramNames, List.filterMap_map]

theorem localsAgree_entry (ps : List (Option Ident × Scalar))
    (sps : List (Located (Option Ident × Wax.Full.ValType)))
    (hs : sps.map (·.desc.1) = ps.map (·.1))
    (hnd : (paramNames ps).Nodup) (hres : ∀ x ∈ paramNames ps, x ∉ Lower.reservedWords)
    (label : Option Label) (renv : Resolve.Env) (extra : List (Option String))
    (hloc : renv.locals = ((sps.map fun p => p.desc.1.map (·.desc)) ++ extra).toArray)
    (hex : ∀ x ∈ paramNames ps, some x ∉ extra) :
    LocalsAgree (paramsΓ ps) (lowerEntry label sps) renv := by
  intro x i k hx
  have hm : x ∈ paramNames ps := mem_of_paramsΓ x ps (by simp [hx])
  have hln := locNames_eq ps sps hs
  refine ⟨x, ?_, ?_⟩
  · unfold lowerEntry
    rw [lowerEntry_fold sps _ ?_ (hln ▸ hnd)]
    · exact lookup_diag _ _ (by simpa [hln] using hm)
    · intro y hy
      exact lookup_ones_none _ (hres y (hln ▸ hy))
  · have hids : (sps.map fun p => p.desc.1.map (·.desc)) = paramIds ps := by
      have : (sps.map fun p => p.desc.1.map (·.desc)) =
          (sps.map (·.desc.1)).map (Option.map (·.desc)) := by
        simp
      rw [this, hs]; simp [paramIds]
    have hmatch : ((renv.locals.toList.zipIdx.filter (·.1 == some x)).map (·.2)) = [i] := by
      rw [hloc, hids, List.toList_toArray, List.zipIdx_append, List.filter_append, List.map_append]
      have h1 := idMatches_eq x ps hnd
      have h2 := idMatches_none x extra (paramIds ps).length (hex x hm)
      simp only [idMatches] at h1 h2
      rw [h1, Nat.zero_add, h2, hx]; rfl
    simp only [Resolve.Space.resolve, hmatch]; rfl

end Silmaril.Wasm.Wax.Full.Fragment.Proofs.Entry
