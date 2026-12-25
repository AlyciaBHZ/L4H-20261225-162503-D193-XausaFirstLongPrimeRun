import Target
import Evidence7

theorem wishpool_solution : wishpool_target_prop :=
  ⟨Chains.first, Chains.reduceAll (Chains.full
    (Chains.merge Chains.oksmallFactors Chains.okextras) Chains.coverage)⟩
