import TimeUniformSGD.Necessity.NecessityProof

set_option pp.universes true in
#print TimeUniformSGD.NecessityStatement
set_option pp.universes true in
#check @TimeUniformSGD.necessity_proved
set_option pp.universes true in
#check @TimeUniformSGD.fixedGaussianInstance
#print TimeUniformSGD.NecessityHypotheses
#print TimeUniformSGD.ValidBoundary
#print TimeUniformSGD.uniformEvent
#print TimeUniformSGD.NonnegativeSchedule
#print TimeUniformSGD.AdmissibleProfile
#print TimeUniformSGD.fixedGaussianVariance
#print TimeUniformSGD.gaussianVarianceFactor
#print TimeUniformSGD.ceilingConstant
#print TimeUniformSGD.BlockNoiseStatement
#print TimeUniformSGD.EnergyAmplificationStatement
#print TimeUniformSGD.RiccatiSummabilityStatement
#print axioms TimeUniformSGD.flatGeometry_proved
#print axioms TimeUniformSGD.fixedWitnessGeometry_proved
#print axioms TimeUniformSGD.flatTransfer_proved
#print axioms TimeUniformSGD.marginalFlatTransfer_proved
#print axioms TimeUniformSGD.progressObstruction_proved
#print axioms TimeUniformSGD.energyObstruction_proved
#print axioms TimeUniformSGD.stepLowerBound_proved
#print axioms TimeUniformSGD.fixedGaussian_exp_sq_exact
#print axioms TimeUniformSGD.diminishingSteps_proved
#print axioms TimeUniformSGD.toleranceBound_proved
#print axioms TimeUniformSGD.subBlockAlgebra_proved
#print axioms TimeUniformSGD.blockNoise_proved
#print axioms TimeUniformSGD.epochCeiling_proved
#print axioms TimeUniformSGD.stepUpperBound_proved
#print axioms TimeUniformSGD.energyAmplification_proved
#print axioms TimeUniformSGD.riccatiSummability_proved
#print axioms TimeUniformSGD.necessity_proved

example (f : ℕ → ℝ) (m : ℕ) : (∑ j ∈ Finset.Ico (m+1) (m+1), f j) = 0 := by simp
