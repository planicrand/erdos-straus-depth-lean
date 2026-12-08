import PrimeAvoidanceV9Integrated

-- Separate import: inspect the actual hypotheses, not just the axiom names.
#check @PrimeAvoidanceV9.local_safety_noncovering_with_adapters
#check @PrimeAvoidanceV9.es_counting_one_sixth_with_adapters
#print axioms PrimeAvoidanceV9.local_safety_noncovering_with_adapters
#print axioms PrimeAvoidanceV9.es_counting_one_sixth_with_adapters
#print axioms PrimeAvoidanceV9.inflated_event_weighted_lll_from_library
#print axioms PrimeAvoidanceV9.prob_zero_of_safe_fixed
#print axioms PrimeAvoidanceV9.dyadicDecode_hits_prefix
#print axioms ESCShiftedRankin.shifted_mean

-- Distinct ambient representatives stay distinct when measured modulo 2.
example : (({1,5,7,11} : Finset ℕ).filter
    (fun (r : ℕ) => (r : ZMod 2) = 1)).card = 4 := by decide
