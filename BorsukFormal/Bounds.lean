module

public import BorsukFormal.Reduction
public import BorsukFormal.Orthants
public import BorsukFormal.FourCones
public import BorsukFormal.SevenCones
public import BorsukFormal.SixCones

@[expose] public section

open Metric Bornology

namespace BorsukFormal

theorem borsuk_four {s : Set (Space 4)} (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s 6 := by
  obtain ⟨D⟩ := orthant_cover 2
  exact borsuk_of_acuteConeCover (d := 4) (by decide) D hs hpos

theorem borsuk_five {s : Set (Space 5)} (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s 10 := by
  obtain ⟨D⟩ := orthant_cover 3
  exact borsuk_of_acuteConeCover (d := 5) (by decide) D hs hpos

theorem borsuk_six {s : Set (Space 6)} (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s 17 := by
  obtain ⟨D⟩ := FourCertificate.doubleTriangle_cover
  exact borsuk_of_acuteConeCover (d := 6) (by decide) D hs hpos

theorem borsuk_seven {s : Set (Space 7)} (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s 30 := by
  obtain ⟨D⟩ := SevenCertificate.cone_cover
  exact borsuk_of_acuteConeCover (d := 7) (by decide) D hs hpos

theorem borsuk_eight {s : Set (Space 8)} (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s 46 := by
  obtain ⟨D⟩ := sixDimensional_cover
  exact borsuk_of_acuteConeCover (d := 8) (by decide) D hs hpos

end BorsukFormal
