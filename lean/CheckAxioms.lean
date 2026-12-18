import InfiniteNoodle

/-!
Run with `lake env lean CheckAxioms.lean` after building the library.
Check the two public CKST statements and fail on any extra axiom in the
transitive dependencies of any declaration in an InfiniteNoodle module.
-/

open Lean MeasureTheory InfiniteNoodle

example : (∀ᵐ ω ∂noodleMeasure, npaths ω = 0) ∨ (∀ᵐ ω ∂noodleMeasure, npaths ω = 1) :=
  ckst_theorem_1

example : ∀ᵐ ω ∂noodleMeasure, EInf 0 ω = 0 ∨ EInf 0 ω = 2 := ckst_at_most_one

#print axioms InfiniteNoodle.npaths_ae_constant
#print axioms InfiniteNoodle.CKST.infiniteComponents_subsingleton
#print axioms InfiniteNoodle.ckst_theorem_1
#print axioms InfiniteNoodle.EInf_zero_eq_twice_npaths
#print axioms InfiniteNoodle.ckst_at_most_one
#print axioms InfiniteNoodle.proposition_1_3
#print axioms InfiniteNoodle.ends_one_ae
#print axioms InfiniteNoodle.theorem_1_1
#print axioms InfiniteNoodle.npaths_zero_ae
#print axioms InfiniteNoodle.corollary_1_4

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`InfiniteNoodle).isPrefixOf mod then
      for decl in data.constNames do
        let extra := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless extra.isEmpty do
          throwError "{decl} in {mod} uses unexpected axioms {extra}"
        count := count + 1
  if count == 0 then throwError "No InfiniteNoodle declarations found"
  logInfo m!"Checked {count} declarations in the InfiniteNoodle library."
