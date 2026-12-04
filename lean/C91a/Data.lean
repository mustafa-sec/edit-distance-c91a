/- C91a/Data.lean: Unified 64K-slot table over all certificate blocks. -/

import C91a.Table
import C91a.Data00
import C91a.Data01
import C91a.Data02
import C91a.Data03
import C91a.Data04
import C91a.Data05
import C91a.Data06
import C91a.Data07
import C91a.Data08
import C91a.Data09
import C91a.Data10
import C91a.Data11
import C91a.Data12
import C91a.Data13
import C91a.Data14

namespace C91a

def rowTable : Table64K := .mk Data00.block Data01.block Data02.block Data03.block Data04.block Data05.block Data06.block Data07.block Data08.block Data09.block Data10.block Data11.block Data12.block Data13.block Data14.block .nil

def rowAt (i : Nat) : RowV := get64K rowTable i

end C91a
