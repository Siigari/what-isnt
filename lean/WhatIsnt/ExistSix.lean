import WhatIsnt.Exist

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-- 2236: twelve equal terms -/
theorem hasAME_2236 : HasAME ![2, 2, 3, 6] := by
  refine Good.hasAME (T := 12) (N := 12) (term := fun t =>
    lev (c := 3) (d := 6) (![0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1] t) (![0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0] t)
      (![0, 1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 0] t) (![0, 1, 2, 0, 1, 2, 3, 4, 5, 3, 4, 5] t)) (wt := fun _ => 1) (by norm_num) ?_
  unfold Good; decide +kernel

end WhatIsnt
