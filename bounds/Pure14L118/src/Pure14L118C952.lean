import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11756 : Forces 14 118 9 [1,0,6,0,0,7,0,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40963 : Forces 14 118 11 [1,8,6,0,0,7,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step40964 : Forces 14 118 11 [1,8,6,10,0,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0x6cd5a8daea9473111ca40c51862883142),(811,p 0x1b356a2eaa641cc3c62902946),(270,p 0x1b356a2aaa641cc3c62902946),(541,p 0x9a239ce)] ?_
  decide +kernel

theorem step78888 : Forces 14 118 12 [1,8,6,0,10,7,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step78889 : Forces 14 118 12 [1,8,6,11,10,7,0,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step127212 : Forces 14 118 13 [1,8,6,0,10,7,11,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127213 : Forces 14 118 13 [1,8,6,12,10,7,11,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step157973 : Forces 14 118 14 [1,8,6,0,10,7,11,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157974 : Forces 14 118 14 [1,8,6,13,10,7,11,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step157975 : Forces 14 118 14 [1,8,6,0,10,7,11,12,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157976 : Forces 14 118 14 [1,8,6,0,10,7,11,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step127214 : Forces 14 118 13 [1,8,6,0,10,7,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157975⟩, True.intro⟩, step157976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157977 : Forces 14 118 14 [1,8,6,0,10,7,11,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157978 : Forces 14 118 14 [1,8,6,13,10,7,11,0,12,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step186834 : Forces 14 118 20 [1,8,6,0,10,7,11,13,12,4,0,3,2] [19] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186835 : Forces 14 118 20 [1,8,6,19,10,7,11,13,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step186836 : Forces 14 118 20 [1,8,6,0,10,7,11,13,12,4,19,3,2] [] Required := by
  refine collision 6 8 10 13 24 ?_
  decide +kernel

theorem step186760 : Forces 14 118 19 [1,8,6,0,10,7,11,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186320 : Forces 14 118 18 [1,8,6,0,10,7,11,13,12,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186760
  decide +kernel

theorem step184583 : Forces 14 118 17 [1,8,6,0,10,7,11,13,12,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186320
  decide +kernel

theorem step180223 : Forces 14 118 16 [1,8,6,0,10,7,11,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184583
  decide +kernel

theorem step172367 : Forces 14 118 15 [1,8,6,0,10,7,11,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180223
  decide +kernel

theorem step157979 : Forces 14 118 14 [1,8,6,0,10,7,11,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172367
  decide +kernel

theorem step157980 : Forces 14 118 14 [1,8,6,0,10,7,11,0,12,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step127215 : Forces 14 118 13 [1,8,6,0,10,7,11,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157979⟩, True.intro⟩, True.intro⟩, step157980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127216 : Forces 14 118 13 [1,8,6,0,10,7,11,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78890 : Forces 14 118 12 [1,8,6,0,10,7,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127214⟩, step127215⟩, True.intro⟩, step127216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127217 : Forces 14 118 13 [1,8,6,0,10,7,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127218 : Forces 14 118 13 [1,8,6,12,10,7,0,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step157981 : Forces 14 118 14 [1,8,6,0,10,7,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157982 : Forces 14 118 14 [1,8,6,13,10,7,12,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step157983 : Forces 14 118 14 [1,8,6,0,10,7,12,11,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157984 : Forces 14 118 14 [1,8,6,0,10,7,12,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127219 : Forces 14 118 13 [1,8,6,0,10,7,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157983⟩, True.intro⟩, step157984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157985 : Forces 14 118 14 [1,8,6,0,10,7,0,11,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step157986 : Forces 14 118 14 [1,8,6,13,10,7,0,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step186761 : Forces 14 118 19 [1,8,6,0,10,7,13,11,12,4,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186762 : Forces 14 118 19 [1,8,6,18,10,7,13,11,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step186763 : Forces 14 118 19 [1,8,6,0,10,7,13,11,12,4,18,3,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step186321 : Forces 14 118 18 [1,8,6,0,10,7,13,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184584 : Forces 14 118 17 [1,8,6,0,10,7,13,11,12,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186321
  decide +kernel

theorem step180224 : Forces 14 118 16 [1,8,6,0,10,7,13,11,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184584
  decide +kernel

theorem step172368 : Forces 14 118 15 [1,8,6,0,10,7,13,11,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180224
  decide +kernel

theorem step157987 : Forces 14 118 14 [1,8,6,0,10,7,13,11,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172368
  decide +kernel

theorem step157988 : Forces 14 118 14 [1,8,6,0,10,7,0,11,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step127220 : Forces 14 118 13 [1,8,6,0,10,7,0,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157986⟩, True.intro⟩, True.intro⟩, step157987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127221 : Forces 14 118 13 [1,8,6,0,10,7,0,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78891 : Forces 14 118 12 [1,8,6,0,10,7,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127218⟩, True.intro⟩, True.intro⟩, step127219⟩, True.intro⟩, step127220⟩, True.intro⟩, step127221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78892 : Forces 14 118 12 [1,8,6,0,10,7,0,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78893 : Forces 14 118 12 [1,8,6,0,10,7,0,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40965 : Forces 14 118 11 [1,8,6,0,10,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78889⟩, True.intro⟩, True.intro⟩, step78890⟩, step78891⟩, step78892⟩, True.intro⟩, step78893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78894 : Forces 14 118 12 [1,8,6,0,0,7,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step78895 : Forces 14 118 12 [1,8,6,11,0,7,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step127222 : Forces 14 118 13 [1,8,6,0,11,7,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127223 : Forces 14 118 13 [1,8,6,12,11,7,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step157989 : Forces 14 118 14 [1,8,6,0,11,7,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157990 : Forces 14 118 14 [1,8,6,13,11,7,10,12,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step157991 : Forces 14 118 14 [1,8,6,0,11,7,10,12,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157992 : Forces 14 118 14 [1,8,6,0,11,7,10,12,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127224 : Forces 14 118 13 [1,8,6,0,11,7,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157991⟩, True.intro⟩, step157992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157993 : Forces 14 118 14 [1,8,6,0,11,7,10,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157994 : Forces 14 118 14 [1,8,6,13,11,7,10,0,12,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step186837 : Forces 14 118 20 [1,8,6,0,11,7,10,13,12,4,0,3,2] [19] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186838 : Forces 14 118 20 [1,8,6,19,11,7,10,13,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step186839 : Forces 14 118 20 [1,8,6,0,11,7,10,13,12,4,19,3,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step186764 : Forces 14 118 19 [1,8,6,0,11,7,10,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186322 : Forces 14 118 18 [1,8,6,0,11,7,10,13,12,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186764
  decide +kernel

theorem step184585 : Forces 14 118 17 [1,8,6,0,11,7,10,13,12,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186322
  decide +kernel

theorem step180225 : Forces 14 118 16 [1,8,6,0,11,7,10,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184585
  decide +kernel

theorem step172369 : Forces 14 118 15 [1,8,6,0,11,7,10,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180225
  decide +kernel

theorem step157995 : Forces 14 118 14 [1,8,6,0,11,7,10,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172369
  decide +kernel

theorem step157996 : Forces 14 118 14 [1,8,6,0,11,7,10,0,12,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127225 : Forces 14 118 13 [1,8,6,0,11,7,10,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157995⟩, True.intro⟩, True.intro⟩, step157996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127226 : Forces 14 118 13 [1,8,6,0,11,7,10,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78896 : Forces 14 118 12 [1,8,6,0,11,7,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127224⟩, step127225⟩, True.intro⟩, step127226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127227 : Forces 14 118 13 [1,8,6,0,0,7,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127228 : Forces 14 118 13 [1,8,6,12,0,7,10,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c3c62902946),(834,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step157997 : Forces 14 118 14 [1,8,6,0,12,7,10,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157998 : Forces 14 118 14 [1,8,6,13,12,7,10,11,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step157999 : Forces 14 118 14 [1,8,6,0,12,7,10,11,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step158000 : Forces 14 118 14 [1,8,6,0,12,7,10,11,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step127229 : Forces 14 118 13 [1,8,6,0,12,7,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157999⟩, True.intro⟩, step158000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158001 : Forces 14 118 14 [1,8,6,0,0,7,10,11,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step158002 : Forces 14 118 14 [1,8,6,13,0,7,10,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step186765 : Forces 14 118 19 [1,8,6,0,13,7,10,11,12,4,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186766 : Forces 14 118 19 [1,8,6,18,13,7,10,11,12,4,0,3,2] [] Required := by
  refine collision 2 5 6 10 37 ?_
  decide +kernel

theorem step186767 : Forces 14 118 19 [1,8,6,0,13,7,10,11,12,4,18,3,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step186323 : Forces 14 118 18 [1,8,6,0,13,7,10,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184586 : Forces 14 118 17 [1,8,6,0,13,7,10,11,12,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186323
  decide +kernel

theorem step180226 : Forces 14 118 16 [1,8,6,0,13,7,10,11,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184586
  decide +kernel

theorem step172370 : Forces 14 118 15 [1,8,6,0,13,7,10,11,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180226
  decide +kernel

theorem step158003 : Forces 14 118 14 [1,8,6,0,13,7,10,11,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172370
  decide +kernel

theorem step158004 : Forces 14 118 14 [1,8,6,0,0,7,10,11,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step127230 : Forces 14 118 13 [1,8,6,0,0,7,10,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step158001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158002⟩, step158003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127231 : Forces 14 118 13 [1,8,6,0,0,7,10,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78897 : Forces 14 118 12 [1,8,6,0,0,7,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127228⟩, step127229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127230⟩, True.intro⟩, step127231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78898 : Forces 14 118 12 [1,8,6,0,0,7,10,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78899 : Forces 14 118 12 [1,8,6,0,0,7,10,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40966 : Forces 14 118 11 [1,8,6,0,0,7,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78895⟩, step78896⟩, True.intro⟩, True.intro⟩, step78897⟩, step78898⟩, True.intro⟩, step78899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78900 : Forces 14 118 12 [1,8,6,0,0,7,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step78901 : Forces 14 118 12 [1,8,6,11,0,7,0,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127232 : Forces 14 118 13 [1,8,6,0,11,7,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127233 : Forces 14 118 13 [1,8,6,12,11,7,0,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step158005 : Forces 14 118 14 [1,8,6,0,11,7,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158006 : Forces 14 118 14 [1,8,6,13,11,7,12,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step184587 : Forces 14 118 17 [1,8,6,0,11,7,12,10,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184588 : Forces 14 118 17 [1,8,6,16,11,7,12,10,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step184589 : Forces 14 118 17 [1,8,6,0,11,7,12,10,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step180227 : Forces 14 118 16 [1,8,6,0,11,7,12,10,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172371 : Forces 14 118 15 [1,8,6,0,11,7,12,10,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180227
  decide +kernel

theorem step158007 : Forces 14 118 14 [1,8,6,0,11,7,12,10,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172371
  decide +kernel

theorem step158008 : Forces 14 118 14 [1,8,6,0,11,7,12,10,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127234 : Forces 14 118 13 [1,8,6,0,11,7,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158007⟩, True.intro⟩, step158008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127235 : Forces 14 118 13 [1,8,6,0,11,7,0,10,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step127236 : Forces 14 118 13 [1,8,6,0,11,7,0,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78902 : Forces 14 118 12 [1,8,6,0,11,7,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127233⟩, True.intro⟩, True.intro⟩, step127234⟩, True.intro⟩, step127235⟩, True.intro⟩, step127236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127237 : Forces 14 118 13 [1,8,6,0,0,7,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127238 : Forces 14 118 13 [1,8,6,12,0,7,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step158009 : Forces 14 118 14 [1,8,6,0,12,7,11,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158010 : Forces 14 118 14 [1,8,6,13,12,7,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step184590 : Forces 14 118 17 [1,8,6,0,12,7,11,10,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184591 : Forces 14 118 17 [1,8,6,16,12,7,11,10,13,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step184592 : Forces 14 118 17 [1,8,6,0,12,7,11,10,13,4,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step180228 : Forces 14 118 16 [1,8,6,0,12,7,11,10,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172372 : Forces 14 118 15 [1,8,6,0,12,7,11,10,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180228
  decide +kernel

theorem step158011 : Forces 14 118 14 [1,8,6,0,12,7,11,10,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172372
  decide +kernel

theorem step158012 : Forces 14 118 14 [1,8,6,0,12,7,11,10,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step127239 : Forces 14 118 13 [1,8,6,0,12,7,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158011⟩, True.intro⟩, step158012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127240 : Forces 14 118 13 [1,8,6,0,0,7,11,10,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad22d682268c41852082902)] ?_
  decide +kernel

theorem step127241 : Forces 14 118 13 [1,8,6,0,0,7,11,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78903 : Forces 14 118 12 [1,8,6,0,0,7,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127238⟩, step127239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127240⟩, True.intro⟩, step127241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78904 : Forces 14 118 12 [1,8,6,0,0,7,0,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78905 : Forces 14 118 12 [1,8,6,0,0,7,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40967 : Forces 14 118 11 [1,8,6,0,0,7,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78901⟩, step78902⟩, True.intro⟩, step78903⟩, True.intro⟩, step78904⟩, True.intro⟩, step78905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40968 : Forces 14 118 11 [1,8,6,0,0,7,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40969 : Forces 14 118 11 [1,8,6,0,0,7,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21877 : Forces 14 118 10 [1,8,6,0,0,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40964⟩, step40965⟩, True.intro⟩, step40966⟩, step40967⟩, step40968⟩, True.intro⟩, step40969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11757 : Forces 14 118 9 [1,8,6,0,0,7,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21877
  decide +kernel

theorem step11758 : Forces 14 118 9 [1,0,6,8,0,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(377,p 0xd9ab51b5d528e62239481ca31a3082),(189,p 0xd9ab51b55524e61e314818a3122082),(377,p 0x6cd5a8aaa990730f18a4122082),(378,p 0x6cd5a8aaa890730d18a4122082),(188,p 0x4d11ce70e1082)] ?_
  decide +kernel

theorem step21878 : Forces 14 118 10 [1,0,6,0,8,7,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21879 : Forces 14 118 10 [1,9,6,0,8,7,0,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step21880 : Forces 14 118 10 [1,0,6,9,8,7,0,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step21881 : Forces 14 118 10 [1,0,6,0,8,7,9,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21882 : Forces 14 118 10 [1,0,6,0,8,7,0,9,0,4,0,3,2] [] Required := by
  refine priced 9998 [(170,p 0x6cd5a8d9a941528e61472911c831a3082),(455,p 0x6cd5a8d96941524e610728f1883162882),(57,p 0x6cd5a8a94941120e610728d1483122082),(511,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step21883 : Forces 14 118 10 [1,0,6,0,8,7,0,0,9,4,0,3,2] [] Required := by
  refine priced 10004 [(192,p 0x6cd5a86ad26d524e610728f1883162882),(577,p 0x6cd5a86ad25d524e610728f1883162882),(193,p 0x6cd5a86ad25d524e610728d1883122082)] ?_
  decide +kernel

theorem step21884 : Forces 14 118 10 [1,0,6,0,8,7,0,0,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b5d524e610728f1883162882),(2,p 0x1555320e60e728d1083122082),(2,p 0x269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11759 : Forces 14 118 9 [1,0,6,0,8,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21879⟩, True.intro⟩, step21880⟩, True.intro⟩, True.intro⟩, step21881⟩, step21882⟩, step21883⟩, True.intro⟩, step21884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21885 : Forces 14 118 10 [1,0,6,0,0,7,8,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21886 : Forces 14 118 10 [1,9,6,0,0,7,8,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21887 : Forces 14 118 10 [1,0,6,9,0,7,8,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step21888 : Forces 14 118 10 [1,0,6,0,9,7,8,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21889 : Forces 14 118 10 [1,0,6,0,0,7,8,9,0,4,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21890 : Forces 14 118 10 [1,0,6,0,0,7,8,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21891 : Forces 14 118 10 [1,0,6,0,0,7,8,0,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b5ca41c4a0c44f1883162882),(2,p 0x1554941c420c3cd1083122082),(2,p 0x26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11760 : Forces 14 118 9 [1,0,6,0,0,7,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21886⟩, True.intro⟩, step21887⟩, step21888⟩, True.intro⟩, True.intro⟩, step21889⟩, step21890⟩, True.intro⟩, step21891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21892 : Forces 14 118 10 [1,0,6,0,0,7,0,8,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78906 : Forces 14 118 12 [1,9,6,0,0,7,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step78907 : Forces 14 118 12 [1,9,6,11,0,7,0,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127242 : Forces 14 118 13 [1,9,6,0,11,7,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127243 : Forces 14 118 13 [1,9,6,12,11,7,0,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step158013 : Forces 14 118 14 [1,9,6,0,11,7,12,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158014 : Forces 14 118 14 [1,9,6,13,11,7,12,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step158015 : Forces 14 118 14 [1,9,6,0,11,7,12,8,13,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x1b356a1ab48b5a078c41852082902),(172,p 0xd9ab50d5a468a41842082102)] ?_
  decide +kernel

theorem step158016 : Forces 14 118 14 [1,9,6,0,11,7,12,8,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127244 : Forces 14 118 13 [1,9,6,0,11,7,12,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158015⟩, True.intro⟩, step158016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127245 : Forces 14 118 13 [1,9,6,0,11,7,0,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127246 : Forces 14 118 13 [1,9,6,0,11,7,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78908 : Forces 14 118 12 [1,9,6,0,11,7,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127243⟩, True.intro⟩, True.intro⟩, step127244⟩, True.intro⟩, step127245⟩, True.intro⟩, step127246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127247 : Forces 14 118 13 [1,9,6,0,0,7,11,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127248 : Forces 14 118 13 [1,9,6,12,0,7,11,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step127249 : Forces 14 118 13 [1,9,6,0,12,7,11,8,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step127250 : Forces 14 118 13 [1,9,6,0,0,7,11,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127251 : Forces 14 118 13 [1,9,6,0,0,7,11,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78909 : Forces 14 118 12 [1,9,6,0,0,7,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127248⟩, step127249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127250⟩, True.intro⟩, step127251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78910 : Forces 14 118 12 [1,9,6,0,0,7,0,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78911 : Forces 14 118 12 [1,9,6,0,0,7,0,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40970 : Forces 14 118 11 [1,9,6,0,0,7,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78907⟩, step78908⟩, True.intro⟩, step78909⟩, True.intro⟩, step78910⟩, True.intro⟩, step78911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21893 : Forces 14 118 10 [1,9,6,0,0,7,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40970
  decide +kernel

theorem step21894 : Forces 14 118 10 [1,0,6,9,0,7,0,8,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step21895 : Forces 14 118 10 [1,0,6,0,9,7,0,8,0,4,0,3,2] [] Required := by
  refine priced 9998 [(339,p 0x6cd5a8d9a941528e61272911c831a3082),(169,p 0x6cd5a8d98941528e610728f1883162882),(255,p 0x6cd5a8a94941120e60e728d1483122082),(423,p 0x6cd5a8a94941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step21896 : Forces 14 118 10 [1,0,6,0,0,7,9,8,0,4,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21897 : Forces 14 118 10 [1,0,6,0,0,7,0,8,9,4,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21898 : Forces 14 118 10 [1,0,6,0,0,7,0,8,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f1883162882),(2,p 0x1529282641cc3cd1083122082),(2,p 0x4c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11761 : Forces 14 118 9 [1,0,6,0,0,7,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21893⟩, True.intro⟩, step21894⟩, step21895⟩, True.intro⟩, step21896⟩, True.intro⟩, step21897⟩, True.intro⟩, step21898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11762 : Forces 14 118 9 [1,0,6,0,0,7,0,0,8,4,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step11763 : Forces 14 118 9 [1,0,6,0,0,7,0,0,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4952 : Forces 14 118 8 [1,0,6,0,0,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11757⟩, True.intro⟩, step11758⟩, step11759⟩, True.intro⟩, step11760⟩, step11761⟩, step11762⟩, True.intro⟩, step11763⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
