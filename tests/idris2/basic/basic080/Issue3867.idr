bump : Bits64 -> Bits64
bump x = (if x == 0 then id else (\y => y + 1)) x
