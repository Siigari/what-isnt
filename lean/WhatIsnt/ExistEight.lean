import WhatIsnt.ExistSix

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-- 2238: four terms with the weight 3/24, four with 2/24 and four with 1/24 -/
theorem hasAME_2238 : HasAME ![2, 2, 3, 8] := by
  refine Good.hasAME (T := 12) (N := 24) (term := fun t =>
    lev (c := 3) (d := 8) (![0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1] t) (![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1] t)
      (![0, 1, 0, 1, 2, 2, 2, 1, 2, 1, 0, 0] t) (![0, 1, 1, 2, 2, 3, 4, 5, 5, 6, 6, 7] t))
    (wt := ![3, 2, 1, 2, 1, 3, 3, 2, 1, 2, 1, 3]) (by norm_num) ?_
  unfold Good; decide +kernel

end WhatIsnt
