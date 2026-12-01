module

public import Silmaril.Logic.Milawa.Level7.Defs

public section

namespace Silmaril.Milawa.Level7.Blocks

open Level2 (Dag DagNode)

/-- Candidate recipes in original split-node order. The reader supplies data only. -/
structure Recipes where
  count : Nat
  read : Nat → Option SplitRecipe

structure Prefix where
  formulas : Array Formula := #[]
  nextRecipe : Nat := 0

private structure Boundary where
  indices : Std.HashMap Nat Nat := {}
  ids : Array Nat := #[]

private def boundary (nodes : Array DagNode) (start stop : Nat) : Option Boundary :=
  (List.range' start (stop - start)).foldlM (init := {}) fun built i => do
    let node ← nodes[i]?
    node.premises.foldlM (init := built) fun current child =>
      if child >= i then none
      else if child < start && !current.indices.contains child then
        some ⟨current.indices.insert child current.ids.size, current.ids.push child⟩
      else some current

@[expose] def resolve (formulas : Array Formula) (indices : List Nat) : Option (List Formula) :=
  indices.mapM (fun i => formulas[i]?)

def boundaryMethod : Method := .unsupported "SILMARIL.BLOCK-INPUT"

private def boundaryNode (formula : Formula) : DagNode := ⟨boundaryMethod, formula, [], none⟩

structure Block where
  ids : List Nat
  proof : Level7.Proof
  nextRecipe : Nat

def assemble (original : Level7.Proof) (source : Recipes) (prior : Prefix)
    (stop : Nat) : Option Block := do
  let start := prior.formulas.size
  let frame ← boundary original.inherited.dag.nodes start stop
  let claims ← resolve prior.formulas frame.ids.toList
  let initial := claims.toArray.map boundaryNode
  let remap := fun id => if id < start then frame.indices[id]? else some (initial.size + (id - start))
  let (nodes, extras) ← (List.range' start (stop - start)).foldlM
      (init := (initial, Array.replicate initial.size ({ prior := .none } : Level6.Extra)))
      fun (nodes, extras) i => do
        let node ← original.inherited.dag.nodes[i]?
        let extra ← original.inherited.extras[i]?
        -- Only the locally constructed input prefix may carry boundary markers.
        if node.method == boundaryMethod then none else do
          let children ← node.premises.mapM remap
          return (nodes.push { node with premises := children }, extras.push extra)
  let splits := original.splits.extract start stop
  let (recipes, next) ← splits.toList.foldlM (init := ([], prior.nextRecipe)) fun (recipes, j) split =>
    if split.isNone then some (recipes, j) else do
      if j >= source.count then none else
        let recipe ← source.read j
        if recipe.dag.nodes.any (fun node => node.method == boundaryMethod) then none
        else return (recipe :: recipes, j + 1)
  let roots := List.range' initial.size (stop - start)
  let proof : Level7.Proof := ⟨⟨⟨nodes, roots⟩, extras, []⟩,
    Array.replicate initial.size none ++ splits, some recipes.reverse⟩
  return ⟨frame.ids.toList, proof, next⟩

def lower (ctx : Context) (proof : Level7.Proof) : Option Dag := do
  let level7 ← Level7.lower ctx proof
  let level6 ← Level6.lower ctx level7
  let level5 ← Level5.lower ctx level6
  let level4 ← Level4.lower ctx level5
  Level3.lower ctx level4

/-- The first lowered slots must be the exact boundary markers. Drop those
markers and check all remaining nodes in the unchanged baseline context. -/
@[expose] def checkLocal (ctx : Context) (prior : Array Formula) (block : Block) : Option (List Formula) := do
  let inputs ← resolve prior block.ids
  let dag ← lower ctx block.proof
  let prefixNodes := dag.nodes.extract 0 inputs.length
  if prefixNodes.size != inputs.length ||
      !(prefixNodes.toList.zip inputs).all (fun (node, f) =>
        node.method == boundaryMethod && node.conclusion == f && node.premises.isEmpty && node.extras.isNone) then
    none
  else
    let body : Dag := { dag with nodes := dag.nodes.extract inputs.length dag.nodes.size }
    body.checkFrom ctx inputs.toArray

@[expose] def step (ctx : Context) (original : Level7.Proof) (source : Recipes)
    (prior : Prefix) (stop : Nat) : Option Prefix := do
  let block ← assemble original source prior stop
  let checked ← checkLocal ctx prior.formulas block
  let expected := (original.inherited.dag.nodes.extract prior.formulas.size stop).toList.map DagNode.conclusion
  if checked == expected then return ⟨prior.formulas ++ checked.toArray, block.nextRecipe⟩ else none

@[expose] def run (ctx : Context) (original : Level7.Proof) (source : Recipes)
    (blockSize : Nat) : Nat → Prefix → Option (List Formula)
  | 0, _ => none
  | fuel + 1, prior => do
    let size := original.inherited.dag.nodes.size
    if prior.formulas.size == size then
      if prior.nextRecipe == source.count then resolve prior.formulas original.inherited.dag.roots else none
    else
      let stop := min size (prior.formulas.size + blockSize)
      run ctx original source blockSize fuel (← step ctx original source prior stop)

/-- Start with no derived formulas. Retain only original-node conclusions
between blocks, plus the cursor for the untrusted recipe stream. -/
@[expose] def check (ctx : Context) (original : Level7.Proof) (source : Recipes)
    (blockSize : Nat := 128) : Option (List Formula) := do
  let base := original.inherited
  if blockSize == 0 || base.dag.nodes.size != base.extras.size || base.dag.nodes.size != original.splits.size ||
      !base.recipes.isEmpty || original.splitRecipes.isSome then none else
    let claims ← base.dag.claims
    let checked ← run ctx original source blockSize (base.dag.nodes.size + 1) {}
    if checked = claims then some checked else none

end Silmaril.Milawa.Level7.Blocks
