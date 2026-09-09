import TimeUniformSGD.FrontierProof
import TimeUniformSGD.Profiles.SmallerProfile

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed

theorem noSmallestProfile_proved : NoSmallestProfileStatement.{uE,uΩ,uSeed} := by
  intro h hh
  have hs := (frontier_proved h hh.1).mp hh
  obtain ⟨g, hg, hgs, hsmall⟩ := SmallerProfile.exists_smaller_profile hh.1 hs
  exact ⟨g, (frontier_proved g hg).mpr hgs, hsmall⟩

end TimeUniformSGD
