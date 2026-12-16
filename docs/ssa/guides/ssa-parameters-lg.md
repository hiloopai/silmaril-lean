# Checking the label scoping comparison against LambdaGraph

**Neel Krishnaswami** asks how his first-order rule dom relates to higher-order
label passing in *λ_SSA, ordinary SSA, and the label calculus*, §3.6 and §5,
point 8. The [parameter and scoping guide](ssa-parameters.md) gives the revision,
attribution and library results.

**Roland Leißa and Johannes Griebler** wrote
[*SSA without Dominance for Higher-Order Programs*](https://arxiv.org/abs/2604.09961)
and the [accompanying LambdaGraph development](https://doi.org/10.5281/zenodo.19069679).
The comparison below is new. It checks against their two original files.
Neither file is a library dependency or included here.

## What is compared

`LGComparison.erase` retains parameter and label occurrences. Application,
pairing and conditional expressions each contribute the union of their
children's occurrences. The comparison erases the difference between those
operators. **This is a scoping comparison only.** It does not translate
typing, substitution, execution, or the optimizer.

The adapter uses natural numbers for labels, as in the archive. Unset main
and out-of-range indices have no outgoing edges. The variable of function
`i` is `some i`. A body may still mention an out-of-range index.

| Bidirectional check | Meaning |
| --- | --- |
| `localVar`, `localFn`, `edge` | Local variables, literal function references and successors |
| `live`, `free` | Live-in parameters of a block and free variables of any expression |
| `nests`, `encloses` | Strict and reflexive nesting for an in-range source |
| `wf`, `dominates` | Well-formedness and dominance on paths starting at any function |

`viaSilmaril` recovers the type of the archive's
`Program.dominates_of_nestsEq` using `Higher.Program.nesting_dominance`.
There is no added `ValidRefs`, reachability, or closed-root premise.
In a cycle every source is also a target and therefore in range. This is
why `wf` needs no index-validity assumption.

## Reproduction

The archive specifies Lean 4.28.0. The two unchanged modules and the client
below also compile with [Silmaril's toolchain](../../../lean-toolchain).
The standalone client uses the archive's legacy import format. It stays outside
the Lake project and no library module imports it.

Download `mimir.tar.gz` from the DOI above to a location outside the repository.
Set `ARCHIVE` to its path. The following commands use Python 3.11 or newer,
verify the archive and the two source files, and extract only those files.
They do not load or execute the container image.

```bash
set -euo pipefail
lake build --wfail +Silmaril.SSA.SSAParameters.Higher.Thms
tmp=$(mktemp -d)
python3 - "$ARCHIVE" "$tmp" <<'PY'
import hashlib
import sys
import tarfile
from pathlib import Path

archive, dest = map(Path, sys.argv[1:])
with archive.open("rb") as stream:
    actual = hashlib.file_digest(stream, "sha256").hexdigest()
if actual != "318643b77e6e878749e2cf98662356a13e239b4dfe8c6778605b9cd0b82c3952":
    raise SystemExit("Unexpected archive")
expected = {
    "Basic.lean": "d7b8f3105f0136fd7a402ba6128141bddb23c9518376171d388756fa6b4a69f4",
    "Nest.lean": "074c54ffb9d5df2651ab92f8510bcd8ac53e46c021a0a1d6009905942e52911f",
}
out = dest / "LambdaGraph"
out.mkdir()
with tarfile.open(archive, "r|gz") as image:
    for blob in image:
        if not blob.isfile() or not blob.name.startswith("blobs/sha256/"):
            continue
        try:
            layer = tarfile.open(fileobj=image.extractfile(blob), mode="r|*")
        except tarfile.ReadError:
            continue
        with layer:
            for item in layer:
                name = Path(item.name).name
                if name not in expected or not item.isfile():
                    continue
                if not item.name.endswith("lambda-graph/LambdaGraph/" + name):
                    continue
                data = layer.extractfile(item).read()
                if hashlib.sha256(data).hexdigest() != expected[name]:
                    raise SystemExit("Unexpected " + name)
                (out / name).write_bytes(data)
if not all((out / name).exists() for name in expected):
    raise SystemExit("Missing module")
PY
awk '/^```lean$/{p=1;next} /^```$/{p=0} p' \
  docs/projects/compilers/ssa-parameters-lg.md > "$tmp/Comparison.lean"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for m in LambdaGraph/Basic LambdaGraph/Nest Comparison; do
  lean -DwarningAsError=true --root="$tmp" -o "$tmp/$m.olean" "$tmp/$m.lean"
done
leanchecker --fresh Comparison
```

## Standalone client

```lean
import LambdaGraph.Nest
import Silmaril.SSA.SSAParameters.Higher.Thms

namespace LGComparison

open SSA.Ord (Flow)

abbrev Exp := SSA.Parameters.Higher.Expr Nat Const 0
abbrev Prog := SSA.Parameters.Higher.Program Nat Const

/-- Scope projection only. Pair and conditional preserve the union of references. -/
def erase : Expr → Exp
  | .var n => .param (some n)
  | .fn b => .label b
  | .const c => .const c
  | .bin _ e f => .app (erase e) (erase f)
  | .cond c t f => .app (erase c) (.app (erase t) (erase f))
  | .proj e i => .get (erase e) i

def overlay (p : Program) : Prog where
  body
    | none => none
    | some b => if h : b < p.size then some (erase p.fn[b]) else none

theorem localVar (e : Expr) (x : Nat) : .inl (some x) ∈ (erase e).names ↔ e.LocalVar x := by
  induction e <;> simp [erase, SSA.Parameters.Higher.Expr.names, Expr.LocalVar, eq_comm, *]

theorem localFn (e : Expr) (x : Nat) : .inr x ∈ (erase e).names ↔ e.LocalFn x := by
  induction e <;> simp [erase, SSA.Parameters.Higher.Expr.names, Expr.LocalFn, eq_comm, *]

variable {p : Program} {x i j k b : Nat}

theorem edge : (overlay p).flow.edge (some i) j ↔ p.Succ i j := by
  change .inr j ∈ (overlay p).names (some i) ↔ _
  by_cases h : i < p.size
  · simp [overlay, SSA.Parameters.Higher.Program.names, Program.Succ, h, localFn]
  · simp [overlay, SSA.Parameters.Higher.Program.names, Program.Succ, h]

theorem used :
    some x ∈ (overlay p).flow.use (some i) ↔ ∃ (_ : i < p.size), p.fn[i].LocalVar x ∧ x ≠ i := by
  change (.inl (some x) ∈ (overlay p).names (some i) ∧ some x ≠ some i) ↔ _
  by_cases h : i < p.size
  · simp [overlay, SSA.Parameters.Higher.Program.names, h, localVar]
  · simp [overlay, SSA.Parameters.Higher.Program.names, h]

private theorem live_forward {n} (h : (overlay p).flow.Live (some x) n) :
    ∀ i, n = some i → ∃ (_ : i < p.size), x ≠ i ∧ p.fn[i].Free p x := by
  induction h with
  | here hu _ =>
    intro i eq
    rw [eq] at hu
    obtain ⟨hi, hv, hn⟩ := used.mp hu
    exact ⟨hi, hn, Expr.free_of_localVar hv⟩
  | back he _ hn ih =>
    intro i eq
    rw [eq] at he hn
    obtain ⟨hj, hne, hf⟩ := ih _ rfl
    obtain ⟨hi, hs⟩ := edge.mp he
    exact ⟨hi, fun eq => hn (congrArg some eq), Expr.free_of_localFn_of_free hj hne hs hf⟩

private theorem live_back (h : p.PathWithout x i j) :
    (overlay p).flow.Live (some x) (some j) → (overlay p).flow.Live (some x) (some i) := by
  induction h with
  | refl => exact id
  | step _ _ _ hn he _ ih =>
    exact fun hl => .back (edge.mpr he) (ih hl) (fun eq => hn (Option.some.inj eq))

theorem live :
    some x ∈ (overlay p).flow.live (some i) ↔ ∃ (_ : i < p.size), x ≠ i ∧ p.fn[i].Free p x := by
  constructor
  · exact fun h => live_forward h _ rfl
  · rintro ⟨hi, hn, h⟩
    obtain ⟨j, hj, hv, path⟩ := (Program.free_in_fn_iff hi hn).mp h
    exact live_back path (.here (used.mpr ⟨hj, hv, path.ne_end⟩)
      (fun eq => path.ne_end (Option.some.inj eq)))

theorem free (e : Expr) : some x ∈ (overlay p).support (erase e) ↔ e.Free p x := by
  constructor
  · rintro (hv | ⟨m, hfn, hl⟩)
    · exact Expr.free_of_localVar ((localVar _ _).mp hv)
    · obtain ⟨hm, hne, hf⟩ := live.mp hl
      exact Expr.free_of_localFn_of_free hm hne ((localFn _ _).mp hfn) hf
  · intro h
    rcases Expr.free_iff.mp h with hv | ⟨m, k, hk, hfn, path, hv⟩
    · exact .inl ((localVar _ _).mpr hv)
    · exact .inr ⟨m, (localFn _ _).mpr hfn, live_back path
        (live.mpr ⟨hk, path.ne_end, Expr.free_of_localVar hv⟩)⟩

private theorem nest_forward (hi : i < p.size) {n}
    (h : (overlay p).flow.Nests (some i) n) : ∃ j, n = some j ∧ p.Nests i j := by
  have single {a : Nat} (ha : a < p.size) {n} (h : (overlay p).flow.DirectNest (some a) n) :
      ∃ j, n = some j ∧ p.Nests a j := by
    obtain ⟨y, eq, hy⟩ := h
    change y = some a at eq
    subst y
    cases n with
    | none => cases hy with
      | here hx _ => exact hx.1.elim
      | back he _ _ => exact he.elim
    | some j =>
      obtain ⟨hj, hne, hf⟩ := live.mp hy
      exact ⟨j, rfl, .free a j ha hj hne hf⟩
  induction h with
  | single h => exact single hi h
  | tail _ h ih =>
    obtain ⟨j, rfl, hij⟩ := ih
    obtain ⟨k, rfl, hjk⟩ := single (Program.lt_size_right_of_nests hij) h
    exact ⟨k, rfl, .trans _ _ _ hij hjk⟩

theorem nests (hi : i < p.size) : (overlay p).flow.Nests (some i) (some j) ↔ p.Nests i j := by
  constructor
  · intro h
    obtain ⟨_, eq, hh⟩ := nest_forward hi h
    exact (Option.some.inj eq).symm ▸ hh
  · intro h
    clear hi
    induction h with
    | free i j _ hj hne hf => exact .single ⟨some i, rfl, live.mpr ⟨hj, hne, hf⟩⟩
    | trans _ _ _ _ _ h h' => exact h.trans h'

theorem encloses (hi : i < p.size) :
    (overlay p).encloses (some i) (some j) ↔ p.NestsEq i j := by
  constructor
  · rintro (eq | h)
    · cases Option.some.inj eq; exact .refl hi
    · exact .nests _ ((nests hi).mp h)
  · intro h; cases h with
    | refl => exact .inl rfl
    | nests _ h => exact .inr ((nests hi).mpr h)

private theorem target_bound {n} (h : (overlay p).flow.Nests n (some i)) : i < p.size := by
  have single {m} (h : (overlay p).flow.DirectNest m (some i)) : i < p.size := by
    obtain ⟨x, _, hx⟩ := h
    by_contra hn
    have he : (overlay p).names (some i) = ∅ := by
      simp [overlay, SSA.Parameters.Higher.Program.names, hn]
    rw [(overlay p).live_iff, he] at hx
    simp at hx
  cases h with
  | single h => exact single h
  | tail _ h => exact single h

theorem wf : (overlay p).WellFormed ↔ p.WF := by
  constructor
  · intro h
    refine Program.wf_iff.mpr (fun h1 h2 => Option.some.inj (h _ _
      ((encloses (Program.lt_size_left_of_nestsEq h1)).mpr h1)
      ((encloses (Program.lt_size_left_of_nestsEq h2)).mpr h2)))
  · rintro h a b (eq | hab) (eq' | hba)
    · exact eq
    · exact eq
    · exact eq'.symm
    · cases a with
      | some i => exact (h ((nests (target_bound hba)).mp (hab.trans hba))).elim
      | none => cases b with
        | none => rfl
        | some j => exact (h ((nests (target_bound hab)).mp (hba.trans hab))).elim

private theorem extend (h : p.PathWithout x i j) {l : List (Option Nat)}
    (start : (overlay p).flow.Path (some k) (some i) l) (hx : some x ∉ l) :
    ∃ t, (overlay p).flow.Path (some k) (some j) t ∧ some x ∉ t := by
  induction h generalizing l with
  | refl => exact ⟨_, start, hx⟩
  | step _ _ _ _ hs path ih =>
    exact ih (start.snoc (edge.mpr hs)) (by simp [path.ne_start, hx])

private theorem project {n l} (h : (overlay p).flow.Path (some i) n l) (hx : some x ∉ l) :
    ∃ j, n = some j ∧ p.PathWithout x i j := by
  induction h with
  | nil => exact ⟨i, rfl, .refl i (by simpa using hx)⟩
  | snoc _ he ih =>
    obtain ⟨j, rfl, hj⟩ := ih (fun hv => hx (List.mem_cons_of_mem _ hv))
    exact ⟨_, rfl, Program.pathWithout_trans hj
      (.step _ _ _ hj.ne_end (edge.mp he) (.refl _ (fun eq => hx (by simp [eq]))))⟩

theorem dominates :
    p.Dominates i x j ↔ ∀ l, (overlay p).flow.Path (some i) (some j) l → some x ∈ l := by
  constructor
  · intro h l hl
    by_contra hx
    obtain ⟨_, eq, hh⟩ := project hl hx
    exact h ((Option.some.inj eq).symm ▸ hh)
  · intro h path
    obtain ⟨_, hl, hx⟩ := extend path (.nil (some i)) (by simp [path.ne_start])
    exact hx (h _ hl)

/-- Recover the archive's conclusion using Silmaril's nesting-dominance theorem. -/
theorem viaSilmaril (hw : p.WF) (h1 : p.NestsEq i x) (h2 : p.NestsEq x j) :
    p.Dominates i x j :=
  dominates.mpr (fun _ hl => (overlay p).nesting_dominance (wf.mpr hw)
    ((encloses (Program.lt_size_left_of_nestsEq h1)).mpr h1)
    ((encloses (Program.lt_size_left_of_nestsEq h2)).mpr h2) hl)

end LGComparison

#print axioms LGComparison.edge
#print axioms LGComparison.live
#print axioms LGComparison.free
#print axioms LGComparison.nests
#print axioms LGComparison.encloses
#print axioms LGComparison.wf
#print axioms LGComparison.dominates
#print axioms LGComparison.viaSilmaril
#print axioms Program.dominates_of_nestsEq
```
