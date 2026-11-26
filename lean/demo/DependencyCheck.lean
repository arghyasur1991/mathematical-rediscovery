-- What does a theorem rest on?  A walk over everything its proof uses.
--
-- Run from the lean folder, after `lake build Rediscovery.Volume3.Capstone_QuadraticReciprocity`:
--
--     lake env lean demo/DependencyCheck.lean
--
-- For each theorem in `roots` below it collects every constant that the theorem's statement and proof
-- refer to, then every constant those refer to, and so on to the bottom (definitions, proofs, instances:
-- all of it). It then reports
--
--   1. the axioms (the same answer as `#print axioms`);
--   2. for each name in `watch`: whether it is among the constants reached, and if so *through what*:
--      the declarations of the Rediscovery library at which it enters (the declaration calls a library
--      constant from which the watched one is reached through library constants only; that chain is shown);
--   3. how the theorem under test reaches each of those entry points (a shortest chain);
--   4. the gate tests: the walk is repeated without looking inside the declarations of a gate (for example
--      Volume 1's Wilson's theorem). What is still reached is what the theorem uses *apart from* the gate;
--      if nothing on the watch list is, the gate is the only way in;
--   5. which constants are reached in the namespaces of `watchNamespaces`;
--   6. which constants are reached in the Mathlib files of `watchModules` (the files where the library keeps
--      quadratic residues, Wilson's theorem, finite fields, cyclic groups, orders of elements); the same
--      census is printed for the first gate test, to show what is left of those files without the gate;
--   7. for the theorems of `detailed`: every library theorem that a declaration of the Rediscovery library
--      on the way calls directly, by Mathlib file. This is the whole interface between the notebook's
--      argument and the library; anything deep that is used has to come in through one of these calls;
--   8. for the same theorems: the declarations of the Rediscovery library on the way, file by file.
--
-- "Absent" is a proof that the theorem does not use the fact, directly or indirectly. "Present" means some
-- constant on the way refers to it; the chain shows where. A definition can be present without any theorem
-- about it being used (for example `orderOf` appears wherever the n-function of Volume 1 is compared with
-- it), so read the chain.
--
-- To check another theorem, add its name to `roots`.
import Rediscovery.Volume3.Capstone_QuadraticReciprocity
open Lean Elab Command

namespace DependencyCheck

/-- The theorems to examine. The last two are controls: a proof that is known to use the library's
Eisenstein lemma, and the library's own proof of the reciprocity law. -/
def roots : List (Name × String) := [
  (``Rediscovery.V3.Capstone.formula_4, "formula (4), no hypothesis"),
  (``Rediscovery.V3.Capstone.eisenstein, "Eisenstein's lemma by the notebook's route, no hypothesis"),
  (``Rediscovery.V3.Capstone.remainder_form, "Gauss's lemma (sum-of-remainders form) by the notebook's route"),
  (``Rediscovery.V3.Capstone.quadratic_reciprocity, "THE CAPSTONE: the law, in the notebook's objects"),
  (``Rediscovery.V3.Capstone.quadratic_reciprocity_remainders, "the same in whole-number remainders"),
  (``Rediscovery.V3.Capstone.quadratic_reciprocity_legendre, "the corollary in Mathlib's language"),
  (``Rediscovery.V3.Reciprocity5130.reciprocity,
    "CONTROL: the earlier version, which used the library's Eisenstein lemma"),
  (``legendreSym.quadratic_reciprocity, "CONTROL: Mathlib's own theorem")]

/-- Library facts that belong to the theory of quadratic residues, or are deep. Written as strings so that
a name that does not exist in this Mathlib is reported instead of stopping the file. -/
def watch : List String := [
  -- the reciprocity law and its relatives
  "legendreSym.quadratic_reciprocity", "legendreSym.quadratic_reciprocity'",
  "legendreSym.quadratic_reciprocity_one_mod_four", "legendreSym.quadratic_reciprocity_three_mod_four",
  "jacobiSym.quadratic_reciprocity", "ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one",
  -- Euler's criterion and the Legendre symbol
  "ZMod.euler_criterion", "ZMod.euler_criterion_units", "ZMod.pow_div_two_eq_neg_one_or_one",
  "legendreSym", "legendreSym.eq_pow", "legendreSym.eq_one_or_neg_one", "jacobiSym", "quadraticChar",
  "quadraticChar_eq_pow_of_char_ne_two'", "FiniteField.isSquare_iff", "FiniteField.pow_dichotomy",
  -- Gauss's lemma, Eisenstein's lemma
  "ZMod.gauss_lemma", "ZMod.eisenstein_lemma", "ZMod.sum_mul_div_add_sum_mul_div_eq_mul",
  -- the supplements, Gauss sums
  "ZMod.χ₄", "ZMod.χ₈", "legendreSym.at_two", "legendreSym.at_neg_one", "ZMod.exists_sq_eq_neg_one_iff",
  "gaussSum",
  -- Wilson's theorem
  "ZMod.wilsons_lemma", "Nat.prime_iff_fac_equiv_neg_one", "FiniteField.prod_univ_units_id_eq_neg_one",
  -- a primitive root exists (the units of a finite field are cyclic)
  "IsCyclic", "ZMod.isCyclic_units_prime", "instIsCyclicUnitsOfFinite", "isCyclic_of_card_pow_eq_one_le",
  "IsCyclic.exists_generator", "IsPrimitiveRoot", "Polynomial.card_nthRoots", "Polynomial.card_roots'",
  -- orders of elements, Lagrange's theorem, Fermat's little theorem, Euler's theorem
  "orderOf", "orderOf_dvd_card", "orderOf_dvd_natCard", "Subgroup.card_subgroup_dvd_card",
  "ZMod.orderOf_dvd_card_sub_one", "ZMod.orderOf_units_dvd_card_sub_one", "pow_card_eq_one",
  "ZMod.pow_card_sub_one_eq_one", "ZMod.units_pow_card_sub_one_eq_one", "ZMod.pow_card",
  "FiniteField.pow_card_sub_one_eq_one", "FiniteField.pow_card", "ZMod.pow_totient", "Nat.ModEq.pow_totient",
  "ZMod.card_units_eq_totient", "Nat.totient",
  -- the same notions for addition (the residues modulo `P` as a group under `+`): not deep, listed so that
  -- nothing in the files of group theory is passed over in silence
  "AddSubgroup.card_addSubgroup_dvd_card", "ZMod.instIsSimpleAddGroup", "ZMod.instIsAddCyclic", "addOrderOf"]

/-- Gate tests: the walk is repeated without looking inside these declarations. -/
def gates : List (String × List Name) := [
  ("Volume 1's Wilson's theorem, `(P−1)! ≡ −1`  (Rediscovery.V1.Ch5.factorial_pred_mod)",
    [`Rediscovery.V1.Ch5.factorial_pred_mod]),
  ("Volume 1's \"let m be a number with n-function P−1\", a primitive root  (Rediscovery.V1.Ch5.exists_full_period)",
    [`Rediscovery.V1.Ch5.exists_full_period]),
  ("the primitive root, and the step \"the period divides P−1\" of Volume 1's Theorem 1  (…exists_full_period, Rediscovery.V1.Ch2.least_period_dvd)",
    [`Rediscovery.V1.Ch5.exists_full_period, `Rediscovery.V1.Ch2.least_period_dvd])]

/-- Namespaces whose every constant is reported. -/
def watchNamespaces : List Name :=
  [`legendreSym, `jacobiSym, `quadraticChar, `quadraticCharFun, `gaussSum, `MulChar, `IsPrimitiveRoot,
   `IsCyclic, `FiniteField]

/-- Mathlib files (by prefix of the module name) whose constants are reported. -/
def watchModules : List Name :=
  [`Mathlib.NumberTheory.LegendreSymbol, `Mathlib.NumberTheory.Wilson, `Mathlib.NumberTheory.GaussSum,
   `Mathlib.NumberTheory.MulChar, `Mathlib.NumberTheory.SumTwoSquares, `Mathlib.NumberTheory.Zsqrtd,
   `Mathlib.NumberTheory.LucasLehmer, `Mathlib.NumberTheory.Fermat, `Mathlib.FieldTheory.Finite,
   `Mathlib.GroupTheory.SpecificGroups.Cyclic, `Mathlib.GroupTheory.OrderOfElement,
   `Mathlib.RingTheory.RootsOfUnity, `Mathlib.RingTheory.IntegralDomain, `Mathlib.GroupTheory.Coset.Card,
   `Mathlib.Data.Nat.Totient, `Mathlib.Data.ZMod.Units]

/-- Theorems for which the direct calls into the library are listed (item 7). -/
def detailed : List Name := [``Rediscovery.V3.Capstone.quadratic_reciprocity]

/-- In item 7, files under these prefixes are counted and not listed: logic, order, the basic algebra of
rings and groups, casts, and what the tactics (`omega`, `ring`, `simp`, `linear_combination`) leave behind. -/
def plainModules : List Name :=
  [`Init, `Std, `Lean, `Batteries, `Mathlib.Tactic, `Mathlib.Order, `Mathlib.Logic, `Mathlib.Algebra.Order,
   `Mathlib.Algebra.Group, `Mathlib.Algebra.Ring, `Mathlib.Algebra.GroupWithZero, `Mathlib.Algebra.Notation,
   `Mathlib.Algebra.NeZero, `Mathlib.Data.Nat.Cast, `Mathlib.Data.Int.Cast, `Mathlib.Data.Set,
   `Mathlib.Algebra.Field, `Mathlib.Algebra.GroupPower, `Mathlib.Data.Nat.Basic, `Mathlib.Data.Nat.Init,
   `Mathlib.Data.Int.Init, `Mathlib.Data.Int.Basic, `Mathlib.Util]

def isOurs (n : Name) : Bool := (`Rediscovery).isPrefixOf n

/-- Is `s` the word `pre` followed only by digits and underscores (`match_1`, `eq_1`, `proof_2`, …)? -/
def machineMade (s pre : String) : Bool :=
  s.startsWith pre && (s.drop pre.length).all fun c => c.isDigit || c == '_'

/-- Drop the machine-made endings (`._proof_3`, `._simp_1_2`, `.match_1`, `.eq_1`) and the private prefix, so
that a helper is reported under the declaration it belongs to. -/
partial def tidy (n : Name) : Name :=
  let n := (privateToUserName? n).getD n
  match n with
  | .str p s =>
    if s.startsWith "_" || machineMade s "match_" || machineMade s "eq_" || machineMade s "proof_"
    then tidy p else n
  | .num p _ => tidy p
  | .anonymous => n

/-- Everything reachable from `root` without looking inside the constants of `blocked`. For each constant,
the constant through which it was first reached (breadth-first, so the chain back to `root` is a shortest
one). -/
def closure (env : Environment) (root : Name) (blocked : List Name := []) :
    Std.HashMap Name Name × Array Name := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  parent := parent.insert root root
  let mut queue : Array Name := #[root]
  let mut i := 0
  while i < queue.size do
    let c := queue[i]!
    i := i + 1
    if blocked.contains (tidy c) then continue
    if let some info := env.find? c then
      for d in info.getUsedConstantsAsSet do
        unless parent.contains d do
          parent := parent.insert d c
          queue := queue.push d
  return (parent, queue)

/-- Follow `next` from `n` until it stops; tidy names, no repetitions. In the order walked. -/
def follow (next : Std.HashMap Name Name) (n : Name) : List Name := Id.run do
  let mut out : Array Name := #[]
  let mut cur := n
  let mut fuel := 10000
  while fuel > 0 do
    fuel := fuel - 1
    let t := tidy cur
    if out.back? != some t then out := out.push t
    match next[cur]? with
    | some p => if p == cur then break else cur := p
    | none => break
  return out.toList

def arrow (l : List Name) : String := " → ".intercalate (l.map toString)

def dedup (l : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  for n in l do
    unless seen.contains n do
      seen := seen.insert n
      out := out.push n
  return out

def sorted (l : Array Name) : Array Name := l.qsort fun a b => a.toString < b.toString

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `«this file»

/-- The constants of `all` that live in the watched Mathlib files, file by file. -/
def moduleCensus (env : Environment) (all : Array Name) (indent : String := "") : String := Id.run do
  let mut perModule : Std.HashMap Name (Array Name) := {}
  for n in all do
    let m := moduleOf env n
    if watchModules.any fun p => p.isPrefixOf m then
      perModule := perModule.insert m ((perModule.getD m #[]).push (tidy n))
  let mods := sorted (perModule.toArray.map (·.1))
  if mods.isEmpty then return indent ++ "none\n"
  let mut out := ""
  for m in mods do
    let hits := sorted (dedup (perModule.getD m #[]))
    out := out ++ s!"{indent}{m}: {hits.size}: {hits.toList.take 10}{if hits.size > 10 then " …" else ""}\n"
  return out

def report (root : Name) (what : String) : CommandElabM Unit := do
  let env ← getEnv
  let (parent, all) := closure env root
  let ours := all.filter isOurs
  let mut out : String :=
    s!"\n================================================================\n{root}\n  ({what})\n"
  out := out ++ s!"constants reached: {all.size}, of which {ours.size} in the Rediscovery library "
    ++ s!"({(dedup (ours.map tidy)).size} declarations)\n"
  let axs ← Lean.collectAxioms root
  out := out ++ s!"axioms: {sorted axs}\n"
  -- who refers to whom, inside the closure, backwards
  let mut rev : Std.HashMap Name (Array Name) := {}
  for c in all do
    if let some info := env.find? c then
      for d in info.getUsedConstantsAsSet do
        rev := rev.insert d ((rev.getD d #[]).push c)
  -- 1. the watch list
  out := out ++ "\n-- watch list --\n"
  let mut absent : Array String := #[]
  let mut missing : Array String := #[]
  let mut entryPoints : Array Name := #[]
  for w in watch do
    let f := w.toName
    if !env.contains f then
      missing := missing.push w
    else if !parent.contains f then
      absent := absent.push w
    else if !isOurs root then
      out := out ++ s!"PRESENT  {w}\n    chain: {arrow (follow parent f).reverse}\n"
    else
      -- walk backwards from `f` through library constants only, to the Rediscovery declarations that enter
      let mut next : Std.HashMap Name Name := {}
      next := next.insert f f
      let mut queue : Array Name := #[f]
      let mut entries : Array (Name × Name) := #[]
      let mut i := 0
      while i < queue.size do
        let x := queue[i]!
        i := i + 1
        for r in rev.getD x #[] do
          if isOurs r then
            entries := entries.push (r, x)
          else unless next.contains r do
            next := next.insert r x
            queue := queue.push r
      let byName := entries.qsort fun a b => (tidy a.1).toString < (tidy b.1).toString
      out := out ++ s!"PRESENT  {w}\n"
      let mut seen : NameSet := {}
      for (r, x) in byName do
        let t := tidy r
        if seen.contains t then continue
        seen := seen.insert t
        entryPoints := entryPoints.push r
        out := out ++ s!"    enters at {t}, which calls {arrow (follow next x)}\n"
  out := out ++ s!"absent   ({absent.size}): {", ".intercalate absent.toList}\n"
  let present := watch.filter fun w => parent.contains w.toName
  out := out ++ s!"IN SHORT: of the {watch.length} watched names, {present.length} are reached: "
    ++ s!"{", ".intercalate present}\n"
  unless missing.isEmpty do
    out := out ++ s!"not a constant of this Mathlib ({missing.size}): {", ".intercalate missing.toList}\n"
  -- 2. how the theorem reaches the entry points
  if isOurs root then
    out := out ++ "\n-- how the theorem reaches each entry point (a shortest chain) --\n"
    let mut seen : NameSet := {}
    for r in entryPoints do
      let t := tidy r
      if seen.contains t then continue
      seen := seen.insert t
      out := out ++ s!"{t}:\n    {arrow (follow parent r).reverse}\n"
    if entryPoints.isEmpty then out := out ++ "no entry points: nothing on the watch list is reached\n"
    -- 3. gate tests
    out := out ++ "\n-- gate tests --\n"
    let mut first := true
    for (label, gate) in gates do
      if gate.all fun g => !parent.contains g then
        out := out ++ s!"without looking inside {label}:\n    the gate is not reached at all\n"
      else
        let (parent', all') := closure env root gate
        let still := watch.filter fun w => parent'.contains w.toName
        out := out ++ s!"without looking inside {label}:\n    constants reached: {all'.size}; "
          ++ s!"still on the watch list ({still.length}): {", ".intercalate still}\n"
        if first then
          out := out ++ "    still reached in the watched Mathlib files:\n" ++ moduleCensus env all' "      "
      first := false
  -- 4. namespaces
  out := out ++ "\n-- constants reached in the watched namespaces --\n"
  for ns in watchNamespaces do
    let hits := sorted (dedup ((all.filter fun n => ns.isPrefixOf ((privateToUserName? n).getD n)).map tidy))
    if hits.isEmpty then out := out ++ s!"{ns}: none\n"
    else out := out ++ s!"{ns}: {hits.size}: {hits.toList.take 12}{if hits.size > 12 then " …" else ""}\n"
  -- 5. Mathlib files
  out := out ++ "\n-- constants reached in the watched Mathlib files --\n" ++ moduleCensus env all
  -- 6. the interface with the library
  if detailed.contains root then
    out := out ++ "\n-- library theorems called directly by the Rediscovery declarations on the way --\n"
    let mut direct : NameSet := {}
    for c in ours do
      if let some info := env.find? c then
        for d in info.getUsedConstantsAsSet do
          unless isOurs d do
            if let some (.thmInfo _) := env.find? d then direct := direct.insert (tidy d)
    let mut perModule : Std.HashMap Name (Array Name) := {}
    for d in direct do
      let m := moduleOf env d
      perModule := perModule.insert m ((perModule.getD m #[]).push d)
    let mods := sorted (perModule.toArray.map (·.1))
    let mut plainCount := 0
    let mut plainFiles := 0
    for m in mods do
      let hits := sorted (perModule.getD m #[])
      if plainModules.any fun p => p.isPrefixOf m then
        plainCount := plainCount + hits.size
        plainFiles := plainFiles + 1
      else
        out := out ++ s!"{m}: {hits.toList}\n"
    out := out ++ s!"({direct.size} theorems in {mods.size} files; {plainCount} of them, in {plainFiles} files of "
      ++ "logic, order, basic algebra, casts and tactic support, are counted here and not listed)\n"
    -- 7. our own declarations on the way
    out := out ++ "\n-- the declarations of the Rediscovery library on the way --\n"
    let mut perFile : Std.HashMap Name (Array Name) := {}
    for c in ours do
      let m := moduleOf env c
      perFile := perFile.insert m ((perFile.getD m #[]).push (tidy c))
    for m in sorted (perFile.toArray.map (·.1)) do
      let decls := sorted (dedup (perFile.getD m #[]))
      out := out ++ s!"{m} ({decls.size}): {decls.toList}\n"
  logInfo out

run_cmd do
  for (r, what) in roots do
    report r what

end DependencyCheck
