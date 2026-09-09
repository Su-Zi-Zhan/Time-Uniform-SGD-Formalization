import TimeUniformSGD.Sufficiency.Theorem
import TimeUniformSGD.Necessity.Theorem

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

/-- Source: thm:main, pointwise iff form. -/
def FrontierStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h →
    (Achievable.{uE, uΩ, uSeed} h ↔ DyadicSummable h)

/-- Source: thm:main, the printed equality of sets. -/
def FrontierSetStatement : Prop :=
  {h : RateProfile | Achievable.{uE, uΩ, uSeed} h} =
    {h : RateProfile | AdmissibleProfile h ∧ DyadicSummable h}

/-- Source: cor:no-smallest-profile. -/
def NoSmallestProfileStatement : Prop :=
  ∀ h : RateProfile, Achievable.{uE, uΩ, uSeed} h →
    ∃ g : RateProfile, Achievable.{uE, uΩ, uSeed} g ∧
      Asymptotics.IsLittleO Filter.atTop g h

end TimeUniformSGD
