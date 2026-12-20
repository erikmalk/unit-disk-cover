import Universal

/- Run `lake env lean Audit.lean` after `lake build`.
`#print axioms` also traverses the dependencies of each theorem. -/
open DiskCover
#print axioms coverable_iff
#print axioms universal14_iff_diameter
#print axioms Loss.Geometry.universal_of_pairs
#print axioms Loss.Geometry.universal_of_bins
#print axioms Loss.Geometry.upper_F
#print axioms Loss.Geometry.cone_integral
#check Loss.Geometry.universal_of_pairs
