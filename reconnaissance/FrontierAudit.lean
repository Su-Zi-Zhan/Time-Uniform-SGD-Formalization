import TimeUniformSGD

set_option pp.universes true in
#check @TimeUniformSGD.frontier_proved
set_option pp.universes true in
#check @TimeUniformSGD.frontierSet_proved
set_option pp.universes true in
#check @TimeUniformSGD.noSmallestProfile_proved

#print TimeUniformSGD.frontier_proved
#print TimeUniformSGD.frontierSet_proved
#print TimeUniformSGD.noSmallestProfile_proved
#check @TimeUniformSGD.positive_capped_constant
#check @TimeUniformSGD.SmallerProfile.exists_slow_weights
#check @TimeUniformSGD.SmallerProfile.blockWeight_before_first
#check @TimeUniformSGD.SmallerProfile.blockWeight_on_block
#check @TimeUniformSGD.SmallerProfile.runningMax_isLittleO
#check @TimeUniformSGD.SmallerProfile.exists_smaller_sequence
#check @TimeUniformSGD.SmallerProfile.exists_smaller_profile

#print axioms TimeUniformSGD.constructiveSufficiency_proved
#print axioms TimeUniformSGD.sufficiency_proved
#print axioms TimeUniformSGD.necessity_proved
#print axioms TimeUniformSGD.frontier_proved
#print axioms TimeUniformSGD.frontierSet_proved
#print axioms TimeUniformSGD.noSmallestProfile_proved
#print axioms TimeUniformSGD.SmallerProfile.exists_smaller_profile

example (n : ℕ+) : TimeUniformSGD.SmallerProfile.dyadicSlot n =
    max 1 (Nat.log 2 (n : ℕ)) - 1 := by
  unfold TimeUniformSGD.SmallerProfile.dyadicSlot
  omega

example : TimeUniformSGD.SmallerProfile.dyadicSlot 1 = 0 := by
  simp [TimeUniformSGD.SmallerProfile.dyadicSlot]
