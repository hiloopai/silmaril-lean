module

public import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Defs
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import Silmaril.Cerberus.Bmc.InitializedPointers.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedPointerEnv

open Silmaril.Cerberus Core Core.Dynamics
open Bmc Bmc.Preexec Bmc.PreexecCat Bmc.CoreVariadic Bmc.InitializedPointers Bmc.InitializedPointerEnv
open Bmc.DirectScalarCandidate (SeqSite sequenceSites armSequenceSites)

variable {M : MemoryModel} {a : Type} {keys : CoreDirectData.InputKeys}

private def Patterns (keys : CoreDirectData.InputKeys) (sites : List (SeqSite M a)) : Prop :=
  ∀ site ∈ sites, ∀ value bs, matchPattern site.2.1 value = some bs → Framed keys bs

private def LetPatterns (keys : CoreDirectData.InputKeys) (sites : List (LetSite M a)) : Prop :=
  ∀ site ∈ sites, ∀ value bs, matchPattern site.2.1 value = some bs → Framed keys bs

private structure Receipt (keys : CoreDirectData.InputKeys) (os : List (Occurrence M a))
    (sites : List (SeqSite M a)) (lets : List (LetSite M a)) : Prop where
  marked : ∀ o ∈ os, ∀ op, operand o.2 = some op → Marked keys op
  patterns : Patterns keys sites
  letPatterns : LetPatterns keys lets

private theorem Receipt.append {l r : List (Occurrence M a)} {ls rs : List (SeqSite M a)}
    {ll rl : List (LetSite M a)} (hl : Receipt keys l ls ll) (hr : Receipt keys r rs rl) :
    Receipt keys (l ++ r) (ls ++ rs) (ll ++ rl) where
  marked o ho := (List.mem_append.mp ho).elim (hl.marked o) (hr.marked o)
  patterns site hs := (List.mem_append.mp hs).elim (hl.patterns site) (hr.patterns site)
  letPatterns site hs := (List.mem_append.mp hs).elim (hl.letPatterns site) (hr.letPatterns site)

private theorem frame_base (ann : List Annot) (s : Option Sym) (ty : BaseType) (value : Val)
    (bs : Bindings) (hs : ∀ b ∈ s.toList, keys b.key = false)
    (hb : matchPattern (.mk ann (.base (s, ty))) value = some bs) : Framed keys bs := by
  cases s with
  | none =>
    change some [] = some bs at hb
    cases hb
    simp [Framed]
  | some b =>
    change some [(b, value)] = some bs at hb
    cases hb
    intro bind hbind
    cases List.mem_singleton.mp hbind
    exact hs b (by simp)

private theorem Receipt.base {os : List (Occurrence M a)} {sites : List (SeqSite M a)}
    {lets : List (LetSite M a)} (h : Receipt keys os sites lets)
    (p : CoreAdapter.Path) (ann : List Annot) (s : Option Sym) (ty : BaseType)
    (x y : E M a) (hs : ∀ b ∈ s.toList, keys b.key = false) :
    Receipt keys os ((p, .mk ann (.base (s, ty)), x, y) :: sites) lets := by
  refine ⟨h.marked, ?_, h.letPatterns⟩
  intro site hsite value bs hb
  rcases List.mem_cons.mp hsite with rfl | hsite
  · exact frame_base ann s ty value bs hs hb
  · exact h.patterns site hsite value bs hb

private theorem Receipt.let_base {os : List (Occurrence M a)} {sites : List (SeqSite M a)}
    {lets : List (LetSite M a)} (h : Receipt keys os sites lets)
    (p : CoreAdapter.Path) (ann : List Annot) (s : Sym) (x : E M a) (hs : keys s.key = false) :
    Receipt keys os sites ((p, .mk ann (.base (some s, .boolean)), x) :: lets) := by
  refine ⟨h.marked, h.patterns, ?_⟩
  intro site hsite value bs hb
  rcases List.mem_cons.mp hsite with rfl | hsite
  · exact frame_base ann (some s) .boolean value bs (by simpa) hb
  · exact h.letPatterns site hsite value bs hb

private theorem load_receipt {p : CoreAdapter.Path} {x : E M a} {rank : IntegerBaseType} {ptr : Sym}
    (h : CoreDirectData.loadShape x = some (rank, ptr)) (hm : keys ptr.key = true) :
    Receipt keys (occurrences p x) (sequenceSites p x) (letSites p x) := by
  unfold CoreDirectData.loadShape at h
  split at h
  · cases h
    refine ⟨?_, by simp [Patterns, sequenceSites], by simp [LetPatterns, letSites]⟩
    · intro o ho op hp
      rw [occurrences] at ho
      cases List.mem_singleton.mp ho
      simp only [operand, CoreDirectData.loadShape, CoreDirectData.storeShape] at hp
      split at hp <;> try contradiction
      next =>
        cases hp
        simp_all only [Option.some.injEq, Prod.mk.injEq, Marked]
  · contradiction

private theorem store_receipt {p : CoreAdapter.Path} {x : E M a} {rank : IntegerBaseType} {ptr val : Sym}
    (h : CoreDirectData.storeShape x = some (rank, ptr, val)) (hm : keys ptr.key = true) :
    Receipt keys (occurrences p x) (sequenceSites p x) (letSites p x) := by
  unfold CoreDirectData.storeShape at h
  split at h
  · cases h
    refine ⟨?_, by simp [Patterns, sequenceSites], by simp [LetPatterns, letSites]⟩
    · intro o ho op hp
      rw [occurrences] at ho
      cases List.mem_singleton.mp ho
      simp only [operand, CoreDirectData.loadShape, CoreDirectData.storeShape] at hp
      split at hp <;> try contradiction
      next =>
        cases hp
        simp_all only [Option.some.injEq, Prod.mk.injEq, Marked]
  · contradiction

private theorem closed_receipt {bs : BoolKeys} {p : CoreAdapter.Path} {e : E M a} {ds : Edges}
    (h : ClosedAt keys bs p e ds) : Receipt keys (occurrences p e) (sequenceSites p e) (letSites p e) := by
  refine ClosedAt.rec
    (motive_1 := fun _ p e _ _ => Receipt keys (occurrences p e) (sequenceSites p e) (letSites p e))
    (motive_2 := fun _ p i xs _ _ => Receipt keys (armOccurrences p i xs) (armSequenceSites p i xs) (armLetSites p i xs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros
    exact ⟨by simp [occurrences], by simp [Patterns, sequenceSites], by simp [LetPatterns, letSites]⟩
  · intros
    refine ⟨?_, by simp [Patterns, sequenceSites], by simp [LetPatterns, letSites]⟩
    intro o ho op hop
    rw [occurrences] at ho
    cases List.mem_singleton.mp ho
    cases hop
    trivial
  · intro _ p ann pann ty x y l r mode _ _ hl hr
    cases mode <;> rw [CoreDirectData.seqNode, occurrences, sequenceSites, letSites] <;>
      exact (hl.append hr).base p pann none ty x y (by simp)
  · intro _ p ann pann s x y mode hlink _
    unfold CoreDirectData.Link at hlink
    split at hlink <;> try contradiction
    next r rp w wp value hload hstore =>
      have hl := load_receipt (p := CoreAdapter.child p 0) hload hlink.2.2.1
      have hr := store_receipt (p := CoreAdapter.child p 1) hstore hlink.2.2.2.1
      cases mode <;> rw [CoreDirectData.seqNode, occurrences, sequenceSites, letSites] <;>
        exact (hl.append hr).base p pann (some s) (.loaded .integer) x y
          (fun b hb => by simpa using (show b = s from List.mem_singleton.mp hb) ▸ hlink.2.2.2.2)
  · intro _ p ann c x y l r _ _ _ hl hr
    rw [occurrences, sequenceSites, letSites]
    exact hl.append hr
  · intro _ p ann pann s rhs x ds hk _ _ ih
    rw [occurrences, sequenceSites, letSites]
    exact ih.let_base p pann s x hk
  · intro _ p ann x ds _ ih
    simpa only [occurrences, sequenceSites, letSites] using ih
  · intro _ p ann xs ds _ _ ih
    simpa only [occurrences, sequenceSites, letSites] using ih
  · intros
    exact ⟨by simp [armOccurrences], by simp [Patterns, armSequenceSites], by simp [LetPatterns, armLetSites]⟩
  · intro _ p i x xs l r _ _ hl hr
    rw [armOccurrences, armSequenceSites, armLetSites]
    exact hl.append hr

private theorem binding_iff (v : Val) (f : ObjectFields) :
    binding v = .objectPointer f ↔ v = .object (.pointer (.allocated f.provenance f.address.index)) := by
  rcases f with ⟨provenance, ⟨addr⟩⟩
  cases v <;> simp [binding]
  next o =>
    cases o <;> simp
    next ptr => cases ptr <;> simp [ObjectFields.mk.injEq, SameLoc.Address.mk.injEq]

theorem snapshot_iff (env : Env) (s : Sym) (f : ObjectFields) :
    snapshot env s.key = some (.objectPointer f) ↔
      env.lookup s = some (.object (.pointer (.allocated f.provenance f.address.index))) := by
  change (env.lookup s).map binding = _ ↔ _
  cases h : env.lookup s <;> simp [binding_iff]

theorem lookup_frame {ptr : Sym} (env : Env) (binds : Bindings) (hp : keys ptr.key = true)
    (hf : Framed keys binds) : (extendEnv binds env).lookup ptr = env.lookup ptr := by
  induction binds with
  | nil => rfl
  | cons b bs ih =>
    have hk : ptr.key ≠ b.1.key := fun h => by
      have hb := hf b List.mem_cons_self
      rw [h, hb] at hp
      contradiction
    change ((extendEnv bs env).insert b.1 b.2).lookup ptr = _
    rw [Map.lookup_insert_of_key_ne _ _ hk]
    exact ih (fun bind h => hf bind (List.mem_cons_of_mem _ h))

theorem eval_symbol_iff (env : Env) (ptr : Sym) (file : Program) (fuel : Nat) (f : ObjectFields) :
    evalUpdate ∅ (fuel + 1) file (symbolOperand ptr) env = .ok (.object (.pointer (.allocated f.provenance f.address.index))) ↔
      snapshot env ptr.key = some (.objectPointer f) := by
  rw [snapshot_iff]
  cases h : env.lookup ptr <;> simp [symbolOperand, evalUpdate, h, Pure.pure, Except.pure]

theorem named_scope_frame (env : Env) (ptr binder : Sym) (ann : List Annot) (ty : BaseType) (value : Val)
    (binds : Bindings) (h : matchPattern (.mk ann (.base (some binder, ty))) value = some binds)
    (hne : ptr.key ≠ binder.key) : (extendEnv binds env).lookup ptr = env.lookup ptr := by
  change some [(binder, value)] = some binds at h
  cases h
  exact Map.lookup_insert_of_key_ne _ _ hne

theorem retained_resolves {σ : Type} {param : ScalarParamInit.Parameter}
    {input : ScalarParamInit.ScalarInputs param} {e : E M a} {p : InitializedCandidate.Profile σ param input keys e}
    {env : Env} {t : TargetInt} (c : Projection p (snapshot env) t) (i : Vertex p.body.metadata.preexec)
    (o : Occurrence M a) (ptr : Sym) (ho : (occurrences [] e)[i.val]? = some o)
    (hp : operand o.2 = some (.load ptr) ∨ operand o.2 = some (.store ptr))
    (binds : Bindings) (hb : LocalBindings e o binds) :
    ∃ fields, c.cells i = .memory fields ∧ keys ptr.key = true ∧
      env.lookup ptr = some (.object (.pointer (.allocated fields.provenance fields.address.index))) ∧
      ∀ fuel file, evalUpdate ∅ (fuel + 1) file (symbolOperand ptr) (extendEnv binds env) =
        .ok (.object (.pointer (.allocated fields.provenance fields.address.index))) := by
  have hc := (generate_direct_closed _ _ _ p.body.checked).2
  have h := closed_receipt hc
  have hk : keys ptr.key = true := hp.elim
    (fun hl => h.marked o (List.mem_of_getElem? ho) _ hl) (fun hs => h.marked o (List.mem_of_getElem? ho) _ hs)
  have hbind : Framed keys binds := by
    intro b hmem
    obtain ⟨pat, value, bs, hsites, hmatch, hmem'⟩ := hb b hmem
    rcases hsites with ⟨q, x, y, hsite, _⟩ | ⟨q, x, hsite, _⟩
    · exact h.patterns _ hsite _ _ hmatch b hmem'
    · exact h.letPatterns _ hsite _ _ hmatch b hmem'
  obtain ⟨f, hsnap, hf⟩ := c.memory_cell i o ptr ho hp
  have hget := (snapshot_iff env ptr f).mp hsnap
  refine ⟨f, hf, hk, hget, fun fuel file => ?_⟩
  apply (eval_symbol_iff (extendEnv binds env) ptr file fuel f).mpr
  rw [snapshot_iff, lookup_frame env binds hk hbind]
  exact hget

end Silmaril.Proofs.Cerberus.Bmc.InitializedPointerEnv
