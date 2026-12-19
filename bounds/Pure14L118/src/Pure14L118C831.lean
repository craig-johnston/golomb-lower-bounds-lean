import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38695 : Forces 14 118 11 [1,7,6,0,0,4,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step38696 : Forces 14 118 11 [1,7,6,10,0,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x6cd5a8daaa9273111ca40c51862883142),(371,p 0x1b356a2aaa241cc3462902946),(1111,p 0xd96b5154d11ce61a2948),(1481,p 0x9a239ce)] ?_
  decide +kernel

theorem step38697 : Forces 14 118 11 [1,7,6,0,10,4,0,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step38698 : Forces 14 118 11 [1,7,6,0,0,4,10,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step73599 : Forces 14 118 12 [1,7,6,0,0,4,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73600 : Forces 14 118 12 [1,7,6,11,0,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step120973 : Forces 14 118 13 [1,7,6,0,11,4,0,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120974 : Forces 14 118 13 [1,7,6,12,11,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step120975 : Forces 14 118 13 [1,7,6,0,11,4,12,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1250,p 0x366ad454a4a068a41842082102),(417,p 0xd9ab5152528162106),(3750,p 0x4a52)] ?_
  decide +kernel

theorem step184116 : Forces 14 118 17 [1,7,6,0,11,4,0,10,12,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step184117 : Forces 14 118 17 [1,7,6,16,11,4,0,10,12,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step184118 : Forces 14 118 17 [1,7,6,0,11,4,16,10,12,9,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step184119 : Forces 14 118 17 [1,7,6,0,11,4,0,10,12,9,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step179216 : Forces 14 118 16 [1,7,6,0,11,4,0,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step184116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184117⟩, True.intro⟩, True.intro⟩, step184118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170625 : Forces 14 118 15 [1,7,6,0,11,4,0,10,12,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179216
  decide +kernel

theorem step154569 : Forces 14 118 14 [1,7,6,0,11,4,0,10,12,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170625
  decide +kernel

theorem step120976 : Forces 14 118 13 [1,7,6,0,11,4,0,10,12,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154569
  decide +kernel

theorem step120977 : Forces 14 118 13 [1,7,6,0,11,4,0,10,0,9,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73601 : Forces 14 118 12 [1,7,6,0,11,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120974⟩, True.intro⟩, True.intro⟩, step120975⟩, True.intro⟩, step120976⟩, True.intro⟩, step120977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120978 : Forces 14 118 13 [1,7,6,0,0,4,11,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step120979 : Forces 14 118 13 [1,7,6,12,0,4,11,10,0,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step120980 : Forces 14 118 13 [1,7,6,0,12,4,11,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1250,p 0x366ad454a4a068a41842082102),(417,p 0xd9ab5152528162106),(3750,p 0x4a52)] ?_
  decide +kernel

theorem step120981 : Forces 14 118 13 [1,7,6,0,0,4,11,10,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step120982 : Forces 14 118 13 [1,7,6,0,0,4,11,10,0,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73602 : Forces 14 118 12 [1,7,6,0,0,4,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120979⟩, step120980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120981⟩, True.intro⟩, step120982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120983 : Forces 14 118 13 [1,7,6,0,0,4,0,10,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step179217 : Forces 14 118 16 [1,7,6,12,0,4,0,10,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step179218 : Forces 14 118 16 [1,7,6,12,15,4,0,10,11,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step179219 : Forces 14 118 16 [1,7,6,12,0,4,15,10,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step179220 : Forces 14 118 16 [1,7,6,12,0,4,0,10,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170626 : Forces 14 118 15 [1,7,6,12,0,4,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step179217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179218⟩, True.intro⟩, step179219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154570 : Forces 14 118 14 [1,7,6,12,0,4,0,10,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170626
  decide +kernel

theorem step120984 : Forces 14 118 13 [1,7,6,12,0,4,0,10,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154570
  decide +kernel

theorem step179221 : Forces 14 118 16 [1,7,6,0,12,4,0,10,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step179222 : Forces 14 118 16 [1,7,6,15,12,4,0,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186054 : Forces 14 118 18 [1,7,6,0,12,4,15,10,11,9,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186055 : Forces 14 118 18 [1,7,6,17,12,4,15,10,11,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step186056 : Forces 14 118 18 [1,7,6,0,12,4,15,10,11,9,17,3,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step184120 : Forces 14 118 17 [1,7,6,0,12,4,15,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step186054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179223 : Forces 14 118 16 [1,7,6,0,12,4,15,10,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step184120
  decide +kernel

theorem step179224 : Forces 14 118 16 [1,7,6,0,12,4,0,10,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170627 : Forces 14 118 15 [1,7,6,0,12,4,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step179221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179222⟩, True.intro⟩, True.intro⟩, step179223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154571 : Forces 14 118 14 [1,7,6,0,12,4,0,10,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170627
  decide +kernel

theorem step120985 : Forces 14 118 13 [1,7,6,0,12,4,0,10,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154571
  decide +kernel

theorem step179225 : Forces 14 118 16 [1,7,6,0,0,4,12,10,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step179226 : Forces 14 118 16 [1,7,6,15,0,4,12,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186057 : Forces 14 118 18 [1,7,6,0,15,4,12,10,11,9,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186058 : Forces 14 118 18 [1,7,6,17,15,4,12,10,11,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step186059 : Forces 14 118 18 [1,7,6,0,15,4,12,10,11,9,17,3,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step184121 : Forces 14 118 17 [1,7,6,0,15,4,12,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step186057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179227 : Forces 14 118 16 [1,7,6,0,15,4,12,10,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184121
  decide +kernel

theorem step179228 : Forces 14 118 16 [1,7,6,0,0,4,12,10,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170628 : Forces 14 118 15 [1,7,6,0,0,4,12,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step179225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179226⟩, step179227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154572 : Forces 14 118 14 [1,7,6,0,0,4,12,10,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170628
  decide +kernel

theorem step120986 : Forces 14 118 13 [1,7,6,0,0,4,12,10,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154572
  decide +kernel

theorem step120987 : Forces 14 118 13 [1,7,6,0,0,4,0,10,11,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step73603 : Forces 14 118 12 [1,7,6,0,0,4,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step120983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120984⟩, step120985⟩, True.intro⟩, step120986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73604 : Forces 14 118 12 [1,7,6,0,0,4,0,10,0,9,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38699 : Forces 14 118 11 [1,7,6,0,0,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73600⟩, step73601⟩, True.intro⟩, step73602⟩, True.intro⟩, step73603⟩, True.intro⟩, step73604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73605 : Forces 14 118 12 [1,7,6,0,0,4,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step120988 : Forces 14 118 13 [1,7,6,11,0,4,0,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step120989 : Forces 14 118 13 [1,7,6,11,12,4,0,0,10,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step120990 : Forces 14 118 13 [1,7,6,11,0,4,12,0,10,9,0,3,2] [] Required := by
  refine priced 10004 [(303,p 0x1b356a1ab49529071483111ca40e51862883142),(152,p 0x1b356a1ab495250712830f1ca40c51862883142),(1969,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step120991 : Forces 14 118 13 [1,7,6,11,0,4,0,12,10,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x1b356a1ab48b5a0a9473111ca40c51862883142),(1072,p 0x1b356a2241cc3462902946),(1785,p 0x39ce)] ?_
  decide +kernel

theorem step120992 : Forces 14 118 13 [1,7,6,11,0,4,0,0,10,9,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step73606 : Forces 14 118 12 [1,7,6,11,0,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step120988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120989⟩, True.intro⟩, step120990⟩, step120991⟩, True.intro⟩, True.intro⟩, step120992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120993 : Forces 14 118 13 [1,7,6,0,11,4,0,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step120994 : Forces 14 118 13 [1,7,6,12,11,4,0,0,10,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step120995 : Forces 14 118 13 [1,7,6,0,11,4,12,0,10,9,0,3,2] [] Required := by
  refine priced 9998 [(588,p 0x1b356a1ab499290714830941478e41862083102),(1765,p 0x18b5884202108)] ?_
  decide +kernel

theorem step184122 : Forces 14 118 17 [1,7,6,0,11,4,0,12,10,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step184123 : Forces 14 118 17 [1,7,6,16,11,4,0,12,10,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step184124 : Forces 14 118 17 [1,7,6,0,11,4,16,12,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step184125 : Forces 14 118 17 [1,7,6,0,11,4,0,12,10,9,16,3,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step179229 : Forces 14 118 16 [1,7,6,0,11,4,0,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step184122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184123⟩, True.intro⟩, True.intro⟩, step184124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170629 : Forces 14 118 15 [1,7,6,0,11,4,0,12,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179229
  decide +kernel

theorem step154573 : Forces 14 118 14 [1,7,6,0,11,4,0,12,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170629
  decide +kernel

theorem step120996 : Forces 14 118 13 [1,7,6,0,11,4,0,12,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154573
  decide +kernel

theorem step120997 : Forces 14 118 13 [1,7,6,0,11,4,0,0,10,9,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73607 : Forces 14 118 12 [1,7,6,0,11,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step120993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120994⟩, True.intro⟩, True.intro⟩, step120995⟩, step120996⟩, True.intro⟩, True.intro⟩, step120997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120998 : Forces 14 118 13 [1,7,6,0,0,4,11,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step120999 : Forces 14 118 13 [1,7,6,12,0,4,11,0,10,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step121000 : Forces 14 118 13 [1,7,6,0,12,4,11,0,10,9,0,3,2] [] Required := by
  refine priced 9998 [(588,p 0x1b356a1ab499290714830941478e41862083102),(1765,p 0x18b5884202108)] ?_
  decide +kernel

theorem step184126 : Forces 14 118 17 [1,7,6,0,0,4,11,12,10,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step184127 : Forces 14 118 17 [1,7,6,16,0,4,11,12,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step184128 : Forces 14 118 17 [1,7,6,0,16,4,11,12,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step184129 : Forces 14 118 17 [1,7,6,0,0,4,11,12,10,9,16,3,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step179230 : Forces 14 118 16 [1,7,6,0,0,4,11,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step184126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184127⟩, step184128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170630 : Forces 14 118 15 [1,7,6,0,0,4,11,12,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179230
  decide +kernel

theorem step154574 : Forces 14 118 14 [1,7,6,0,0,4,11,12,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170630
  decide +kernel

theorem step121001 : Forces 14 118 13 [1,7,6,0,0,4,11,12,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154574
  decide +kernel

theorem step121002 : Forces 14 118 13 [1,7,6,0,0,4,11,0,10,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73608 : Forces 14 118 12 [1,7,6,0,0,4,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step120998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120999⟩, step121000⟩, True.intro⟩, True.intro⟩, step121001⟩, True.intro⟩, True.intro⟩, step121002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121003 : Forces 14 118 13 [1,7,6,0,0,4,0,11,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step179231 : Forces 14 118 16 [1,7,6,12,0,4,0,11,10,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step179232 : Forces 14 118 16 [1,7,6,12,15,4,0,11,10,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step179233 : Forces 14 118 16 [1,7,6,12,0,4,15,11,10,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step179234 : Forces 14 118 16 [1,7,6,12,0,4,0,11,10,9,15,3,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step170631 : Forces 14 118 15 [1,7,6,12,0,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step179231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179232⟩, True.intro⟩, step179233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154575 : Forces 14 118 14 [1,7,6,12,0,4,0,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170631
  decide +kernel

theorem step121004 : Forces 14 118 13 [1,7,6,12,0,4,0,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154575
  decide +kernel

theorem step179235 : Forces 14 118 16 [1,7,6,0,12,4,0,11,10,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step179236 : Forces 14 118 16 [1,7,6,15,12,4,0,11,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step179237 : Forces 14 118 16 [1,7,6,0,12,4,15,11,10,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step179238 : Forces 14 118 16 [1,7,6,0,12,4,0,11,10,9,15,3,2] [] Required := by
  refine priced 10004 [(667,p 0xa94730839478c41862083102),(1333,p 0x3c73982108)] ?_
  decide +kernel

theorem step170632 : Forces 14 118 15 [1,7,6,0,12,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step179235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179236⟩, True.intro⟩, True.intro⟩, step179237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154576 : Forces 14 118 14 [1,7,6,0,12,4,0,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170632
  decide +kernel

theorem step121005 : Forces 14 118 13 [1,7,6,0,12,4,0,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154576
  decide +kernel

theorem step179239 : Forces 14 118 16 [1,7,6,0,0,4,12,11,10,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step179240 : Forces 14 118 16 [1,7,6,15,0,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step179241 : Forces 14 118 16 [1,7,6,0,15,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step179242 : Forces 14 118 16 [1,7,6,0,0,4,12,11,10,9,15,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step170633 : Forces 14 118 15 [1,7,6,0,0,4,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step179239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179240⟩, step179241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154577 : Forces 14 118 14 [1,7,6,0,0,4,12,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170633
  decide +kernel

theorem step121006 : Forces 14 118 13 [1,7,6,0,0,4,12,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154577
  decide +kernel

theorem step121007 : Forces 14 118 13 [1,7,6,0,0,4,0,11,10,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step73609 : Forces 14 118 12 [1,7,6,0,0,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step121003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121004⟩, step121005⟩, True.intro⟩, step121006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73610 : Forces 14 118 12 [1,7,6,0,0,4,0,0,10,9,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38700 : Forces 14 118 11 [1,7,6,0,0,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step73605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73606⟩, step73607⟩, True.intro⟩, step73608⟩, step73609⟩, True.intro⟩, True.intro⟩, step73610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38701 : Forces 14 118 11 [1,7,6,0,0,4,0,0,0,9,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step20767 : Forces 14 118 10 [1,7,6,0,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38696⟩, step38697⟩, True.intro⟩, step38698⟩, step38699⟩, step38700⟩, True.intro⟩, step38701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20768 : Forces 14 118 10 [1,7,6,0,0,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step4703 : Forces 14 118 8 [1,0,6,7,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0x1b6db55324e61e314818a3122082),(833,p 0x1b6d555324e61e314818a3122082),(208,p 0xdaaaa6890730d14a4122082),(209,p 0xdaaaa678e730d14a4122082)] ?_
  decide +kernel

theorem step11037 : Forces 14 118 9 [1,0,6,0,7,4,0,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f1883162882),(2,p 0x1b6d555320e60e728d1083122082),(2,p 0x36aa69a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11038 : Forces 14 118 9 [1,8,6,0,7,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0xdb6daa992730939478c41862083102),(290,p 0xdb6daa990730839468c41852082902),(145,p 0xdb6aaa990730839468c41852082902),(2608,p 0xbaa9a239ce),(435,p 0x4210)] ?_
  decide +kernel

theorem step11039 : Forces 14 118 9 [1,0,6,8,7,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6d754939841ca1ce4162882),(2,p 0x36daaaa641cc1ce5122082),(2,p 0x1b5534d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11040 : Forces 14 118 9 [1,0,6,0,7,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step20769 : Forces 14 118 10 [1,0,6,0,7,4,0,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step121008 : Forces 14 118 13 [1,9,6,0,7,4,0,8,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step121009 : Forces 14 118 13 [1,9,6,12,7,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step121010 : Forces 14 118 13 [1,9,6,0,7,4,12,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step121011 : Forces 14 118 13 [1,9,6,0,7,4,0,8,12,0,0,3,2] [] Required := by
  refine priced 5002 [(87,p 0x36d9aa48d520a94730939488e41862083102),(174,p 0x36d9aa48d520a92730939478c41862083102),(87,p 0x36d9aa48c520a92730939478c41862083102),(304,p 0x3652944473982108)] ?_
  decide +kernel

theorem step154578 : Forces 14 118 14 [1,9,6,0,7,4,0,8,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step154579 : Forces 14 118 14 [1,9,6,13,7,4,0,8,0,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step154580 : Forces 14 118 14 [1,9,6,0,7,4,13,8,0,12,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xd9ab515292812938949868c41842082102),(2,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step154581 : Forces 14 118 14 [1,9,6,0,7,4,0,8,13,12,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48d5a0a94730939478e41862083102),(715,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step154582 : Forces 14 118 14 [1,9,6,0,7,4,0,8,0,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121012 : Forces 14 118 13 [1,9,6,0,7,4,0,8,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step154578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154579⟩, True.intro⟩, True.intro⟩, step154580⟩, True.intro⟩, step154581⟩, True.intro⟩, step154582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121013 : Forces 14 118 13 [1,9,6,0,7,4,0,8,0,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73611 : Forces 14 118 12 [1,9,6,0,7,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step121008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121009⟩, True.intro⟩, True.intro⟩, step121010⟩, True.intro⟩, step121011⟩, step121012⟩, step121013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38702 : Forces 14 118 11 [1,9,6,0,7,4,0,8,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step73611
  decide +kernel

theorem step20770 : Forces 14 118 10 [1,9,6,0,7,4,0,8,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38702
  decide +kernel

theorem step20771 : Forces 14 118 10 [1,0,6,9,7,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20772 : Forces 14 118 10 [1,0,6,0,7,4,9,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20773 : Forces 14 118 10 [1,0,6,0,7,4,0,8,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step20774 : Forces 14 118 10 [1,0,6,0,7,4,0,8,0,9,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20775 : Forces 14 118 10 [1,0,6,0,7,4,0,8,0,0,9,3,2] [] Required := by
  refine priced 9999 [(91,p 0x36d9a941524e612728f1c831a3082),(636,p 0x36d96941324e610728d1883162882),(91,p 0x36a92941120e610728d14830e1882),(182,p 0x36a92941120e60e728d14830e1882),(91,p 0x36a92941120e60e728b14830e1882),(636,p 0x55325282239cc10840e1882)] ?_
  decide +kernel

theorem step11041 : Forces 14 118 9 [1,0,6,0,7,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20770⟩, True.intro⟩, step20771⟩, True.intro⟩, True.intro⟩, step20772⟩, True.intro⟩, step20773⟩, step20774⟩, step20775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11042 : Forces 14 118 9 [1,0,6,0,7,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step11043 : Forces 14 118 9 [1,0,6,0,7,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0xd9ab51b6d528e612728f1c831a3082),(555,p 0xd9ab5154d120e60e728d10830e1882)] ?_
  decide +kernel

theorem step11044 : Forces 14 118 9 [1,0,6,0,7,4,0,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step4704 : Forces 14 118 8 [1,0,6,0,7,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11038⟩, True.intro⟩, step11039⟩, True.intro⟩, True.intro⟩, step11040⟩, step11041⟩, step11042⟩, step11043⟩, step11044⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
