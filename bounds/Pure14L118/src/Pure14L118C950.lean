import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40933 : Forces 14 118 11 [1,7,6,0,0,9,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step40934 : Forces 14 118 11 [1,7,6,10,0,9,0,0,0,4,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0x6cd5a8daea9473111ca40c51862883142),(811,p 0x1b356a2eaa641cc3c62902946),(270,p 0x1b356a2aaa641cc3c62902946),(541,p 0x9a239ce)] ?_
  decide +kernel

theorem step78816 : Forces 14 118 12 [1,7,6,0,10,9,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step78817 : Forces 14 118 12 [1,7,6,11,10,9,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step127122 : Forces 14 118 13 [1,7,6,0,10,9,11,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127123 : Forces 14 118 13 [1,7,6,12,10,9,11,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step180198 : Forces 14 118 16 [1,7,6,0,10,9,11,12,0,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step180199 : Forces 14 118 16 [1,7,6,15,10,9,11,12,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e)] ?_
  decide +kernel

theorem step180200 : Forces 14 118 16 [1,7,6,0,10,9,11,12,15,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step180201 : Forces 14 118 16 [1,7,6,0,10,9,11,12,0,4,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step172360 : Forces 14 118 15 [1,7,6,0,10,9,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step180198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180200⟩, True.intro⟩, step180201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157943 : Forces 14 118 14 [1,7,6,0,10,9,11,12,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172360
  decide +kernel

theorem step127124 : Forces 14 118 13 [1,7,6,0,10,9,11,12,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157943
  decide +kernel

theorem step127125 : Forces 14 118 13 [1,7,6,0,10,9,11,0,12,4,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x1b356a1ab495290710830841468c41852082902),(370,p 0xd9ab50d5a4a92838841868a41842082102),(1852,p 0x4210)] ?_
  decide +kernel

theorem step127126 : Forces 14 118 13 [1,7,6,0,10,9,11,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step78818 : Forces 14 118 12 [1,7,6,0,10,9,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127124⟩, step127125⟩, True.intro⟩, step127126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127127 : Forces 14 118 13 [1,7,6,0,10,9,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127128 : Forces 14 118 13 [1,7,6,12,10,9,0,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step180202 : Forces 14 118 16 [1,7,6,0,10,9,12,11,0,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step180203 : Forces 14 118 16 [1,7,6,15,10,9,12,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step180204 : Forces 14 118 16 [1,7,6,0,10,9,12,11,15,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step180205 : Forces 14 118 16 [1,7,6,0,10,9,12,11,0,4,15,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step172361 : Forces 14 118 15 [1,7,6,0,10,9,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step180202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180204⟩, True.intro⟩, step180205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157944 : Forces 14 118 14 [1,7,6,0,10,9,12,11,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172361
  decide +kernel

theorem step127129 : Forces 14 118 13 [1,7,6,0,10,9,12,11,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157944
  decide +kernel

theorem step127130 : Forces 14 118 13 [1,7,6,0,10,9,0,11,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step127131 : Forces 14 118 13 [1,7,6,0,10,9,0,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step78819 : Forces 14 118 12 [1,7,6,0,10,9,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127128⟩, True.intro⟩, True.intro⟩, step127129⟩, True.intro⟩, step127130⟩, True.intro⟩, step127131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78820 : Forces 14 118 12 [1,7,6,0,10,9,0,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a990730739468a41852082902),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step78821 : Forces 14 118 12 [1,7,6,0,10,9,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40935 : Forces 14 118 11 [1,7,6,0,10,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78817⟩, True.intro⟩, True.intro⟩, step78818⟩, step78819⟩, step78820⟩, True.intro⟩, step78821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78822 : Forces 14 118 12 [1,7,6,0,0,9,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step78823 : Forces 14 118 12 [1,7,6,11,0,9,10,0,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51554941c420c3c62902946)] ?_
  decide +kernel

theorem step127132 : Forces 14 118 13 [1,7,6,0,11,9,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127133 : Forces 14 118 13 [1,7,6,12,11,9,10,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step180206 : Forces 14 118 16 [1,7,6,0,11,9,10,12,0,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step180207 : Forces 14 118 16 [1,7,6,15,11,9,10,12,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a5250)] ?_
  decide +kernel

theorem step180208 : Forces 14 118 16 [1,7,6,0,11,9,10,12,15,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step180209 : Forces 14 118 16 [1,7,6,0,11,9,10,12,0,4,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step172362 : Forces 14 118 15 [1,7,6,0,11,9,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step180206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180208⟩, True.intro⟩, step180209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157945 : Forces 14 118 14 [1,7,6,0,11,9,10,12,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172362
  decide +kernel

theorem step127134 : Forces 14 118 13 [1,7,6,0,11,9,10,12,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157945
  decide +kernel

theorem step180210 : Forces 14 118 16 [1,7,6,0,11,9,10,0,12,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180211 : Forces 14 118 16 [1,7,6,15,11,9,10,0,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c420c)] ?_
  decide +kernel

theorem step186314 : Forces 14 118 18 [1,7,6,0,11,9,10,15,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186315 : Forces 14 118 18 [1,7,6,17,11,9,10,15,12,4,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step186316 : Forces 14 118 18 [1,7,6,0,11,9,10,15,12,4,17,3,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step184575 : Forces 14 118 17 [1,7,6,0,11,9,10,15,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180212 : Forces 14 118 16 [1,7,6,0,11,9,10,15,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184575
  decide +kernel

theorem step180213 : Forces 14 118 16 [1,7,6,0,11,9,10,0,12,4,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step172363 : Forces 14 118 15 [1,7,6,0,11,9,10,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step180210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180212⟩, True.intro⟩, True.intro⟩, step180213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157946 : Forces 14 118 14 [1,7,6,0,11,9,10,0,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172363
  decide +kernel

theorem step127135 : Forces 14 118 13 [1,7,6,0,11,9,10,0,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157946
  decide +kernel

theorem step127136 : Forces 14 118 13 [1,7,6,0,11,9,10,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78824 : Forces 14 118 12 [1,7,6,0,11,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127134⟩, step127135⟩, True.intro⟩, step127136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127137 : Forces 14 118 13 [1,7,6,0,0,9,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127138 : Forces 14 118 13 [1,7,6,12,0,9,10,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c3c62902946),(834,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step127139 : Forces 14 118 13 [1,7,6,0,12,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step127140 : Forces 14 118 13 [1,7,6,0,0,9,10,11,12,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1e58841842082102),(1666,p 0x162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step127141 : Forces 14 118 13 [1,7,6,0,0,9,10,11,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step78825 : Forces 14 118 12 [1,7,6,0,0,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127138⟩, step127139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127140⟩, True.intro⟩, step127141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78826 : Forces 14 118 12 [1,7,6,0,0,9,10,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e21061e68a41842082102),(2,p 0x2108162108)] ?_
  decide +kernel

theorem step78827 : Forces 14 118 12 [1,7,6,0,0,9,10,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40936 : Forces 14 118 11 [1,7,6,0,0,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78823⟩, step78824⟩, True.intro⟩, True.intro⟩, step78825⟩, step78826⟩, True.intro⟩, step78827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78828 : Forces 14 118 12 [1,7,6,0,0,9,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step78829 : Forces 14 118 12 [1,7,6,11,0,9,0,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127142 : Forces 14 118 13 [1,7,6,0,11,9,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127143 : Forces 14 118 13 [1,7,6,12,11,9,0,10,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step180214 : Forces 14 118 16 [1,7,6,0,11,9,12,10,0,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step180215 : Forces 14 118 16 [1,7,6,15,11,9,12,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step184576 : Forces 14 118 17 [1,7,6,0,11,9,12,10,15,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184577 : Forces 14 118 17 [1,7,6,16,11,9,12,10,15,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step184578 : Forces 14 118 17 [1,7,6,0,11,9,12,10,15,4,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180216 : Forces 14 118 16 [1,7,6,0,11,9,12,10,15,4,0,3,2] [] Required := by
  refine splitGap ?_ step184576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180217 : Forces 14 118 16 [1,7,6,0,11,9,12,10,0,4,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step172364 : Forces 14 118 15 [1,7,6,0,11,9,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step180214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180216⟩, True.intro⟩, step180217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157947 : Forces 14 118 14 [1,7,6,0,11,9,12,10,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172364
  decide +kernel

theorem step127144 : Forces 14 118 13 [1,7,6,0,11,9,12,10,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157947
  decide +kernel

theorem step127145 : Forces 14 118 13 [1,7,6,0,11,9,0,10,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step127146 : Forces 14 118 13 [1,7,6,0,11,9,0,10,0,4,12,3,2] [] Required := by
  refine priced 10002 [(154,p 0x6cd4a0a92730839468c41852082902),(615,p 0x54a4a0890730739468a41842082102),(1385,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step78830 : Forces 14 118 12 [1,7,6,0,11,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127143⟩, True.intro⟩, True.intro⟩, step127144⟩, True.intro⟩, step127145⟩, True.intro⟩, step127146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127147 : Forces 14 118 13 [1,7,6,0,0,9,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127148 : Forces 14 118 13 [1,7,6,12,0,9,11,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c3c62902946),(834,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step127149 : Forces 14 118 13 [1,7,6,0,12,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step127150 : Forces 14 118 13 [1,7,6,0,0,9,11,10,12,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1e58841842082102),(1666,p 0x162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step127151 : Forces 14 118 13 [1,7,6,0,0,9,11,10,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step78831 : Forces 14 118 12 [1,7,6,0,0,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127148⟩, step127149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127150⟩, True.intro⟩, step127151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78832 : Forces 14 118 12 [1,7,6,0,0,9,0,10,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41528e62268c41852082902)] ?_
  decide +kernel

theorem step78833 : Forces 14 118 12 [1,7,6,0,0,9,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40937 : Forces 14 118 11 [1,7,6,0,0,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78829⟩, step78830⟩, True.intro⟩, step78831⟩, True.intro⟩, step78832⟩, True.intro⟩, step78833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40938 : Forces 14 118 11 [1,7,6,0,0,9,0,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step40939 : Forces 14 118 11 [1,7,6,0,0,9,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21850 : Forces 14 118 10 [1,7,6,0,0,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40934⟩, step40935⟩, True.intro⟩, step40936⟩, step40937⟩, step40938⟩, True.intro⟩, step40939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40940 : Forces 14 118 11 [1,7,6,0,0,0,9,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step40941 : Forces 14 118 11 [1,7,6,10,0,0,9,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8caa520e44f18a40a51852882942),(715,p 0x1b356a2aa9483913c62902946)] ?_
  decide +kernel

theorem step78834 : Forces 14 118 12 [1,7,6,0,10,0,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78835 : Forces 14 118 12 [1,7,6,11,10,0,9,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step127152 : Forces 14 118 13 [1,7,6,0,10,11,9,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127153 : Forces 14 118 13 [1,7,6,12,10,11,9,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step127154 : Forces 14 118 13 [1,7,6,0,10,11,9,12,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step127155 : Forces 14 118 13 [1,7,6,0,10,11,9,0,12,4,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x1b356a1ab495290710830841468c41852082902),(370,p 0xd9ab50d5a4a92838841868a41842082102),(1852,p 0x4210)] ?_
  decide +kernel

theorem step127156 : Forces 14 118 13 [1,7,6,0,10,11,9,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step78836 : Forces 14 118 12 [1,7,6,0,10,11,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127154⟩, step127155⟩, True.intro⟩, step127156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78837 : Forces 14 118 12 [1,7,6,0,10,0,9,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step78838 : Forces 14 118 12 [1,7,6,0,10,0,9,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step78839 : Forces 14 118 12 [1,7,6,0,10,0,9,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40942 : Forces 14 118 11 [1,7,6,0,10,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78835⟩, True.intro⟩, step78836⟩, True.intro⟩, step78837⟩, step78838⟩, True.intro⟩, step78839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78840 : Forces 14 118 12 [1,7,6,0,0,10,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step78841 : Forces 14 118 12 [1,7,6,11,0,10,9,0,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51554941c420c3c62902946)] ?_
  decide +kernel

theorem step127157 : Forces 14 118 13 [1,7,6,0,11,10,9,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127158 : Forces 14 118 13 [1,7,6,12,11,10,9,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step127159 : Forces 14 118 13 [1,7,6,0,11,10,9,12,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step180218 : Forces 14 118 16 [1,7,6,0,11,10,9,0,12,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180219 : Forces 14 118 16 [1,7,6,15,11,10,9,0,12,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step186317 : Forces 14 118 18 [1,7,6,0,11,10,9,15,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186318 : Forces 14 118 18 [1,7,6,17,11,10,9,15,12,4,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step186319 : Forces 14 118 18 [1,7,6,0,11,10,9,15,12,4,17,3,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step184579 : Forces 14 118 17 [1,7,6,0,11,10,9,15,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180220 : Forces 14 118 16 [1,7,6,0,11,10,9,15,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184579
  decide +kernel

theorem step180221 : Forces 14 118 16 [1,7,6,0,11,10,9,0,12,4,15,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step172365 : Forces 14 118 15 [1,7,6,0,11,10,9,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step180218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180220⟩, True.intro⟩, True.intro⟩, step180221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157948 : Forces 14 118 14 [1,7,6,0,11,10,9,0,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172365
  decide +kernel

theorem step127160 : Forces 14 118 13 [1,7,6,0,11,10,9,0,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157948
  decide +kernel

theorem step127161 : Forces 14 118 13 [1,7,6,0,11,10,9,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step78842 : Forces 14 118 12 [1,7,6,0,11,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127159⟩, step127160⟩, True.intro⟩, step127161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78843 : Forces 14 118 12 [1,7,6,0,0,10,9,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58a41842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step78844 : Forces 14 118 12 [1,7,6,0,0,10,9,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e21061e68a41842082102),(2,p 0x2108162108)] ?_
  decide +kernel

theorem step78845 : Forces 14 118 12 [1,7,6,0,0,10,9,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40943 : Forces 14 118 11 [1,7,6,0,0,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78841⟩, step78842⟩, True.intro⟩, True.intro⟩, step78843⟩, step78844⟩, True.intro⟩, step78845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40944 : Forces 14 118 11 [1,7,6,0,0,0,9,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58a41842082102),(1666,p 0x25291a294a)] ?_
  decide +kernel

theorem step40945 : Forces 14 118 11 [1,7,6,0,0,0,9,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step40946 : Forces 14 118 11 [1,7,6,0,0,0,9,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21851 : Forces 14 118 10 [1,7,6,0,0,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40941⟩, step40942⟩, step40943⟩, True.intro⟩, step40944⟩, step40945⟩, True.intro⟩, step40946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40947 : Forces 14 118 11 [1,7,6,0,0,0,0,9,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step40948 : Forces 14 118 11 [1,7,6,10,0,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 9998 [(1111,p 0x6cd5a8b94941544f18a40a51852882942),(370,p 0xd9ab51529282689a2948),(371,p 0x25291e318c)] ?_
  decide +kernel

theorem step78846 : Forces 14 118 12 [1,7,6,0,10,0,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78847 : Forces 14 118 12 [1,7,6,11,10,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step127162 : Forces 14 118 13 [1,7,6,0,10,11,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127163 : Forces 14 118 13 [1,7,6,12,10,11,0,9,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step127164 : Forces 14 118 13 [1,7,6,0,10,11,12,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step127165 : Forces 14 118 13 [1,7,6,0,10,11,0,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step127166 : Forces 14 118 13 [1,7,6,0,10,11,0,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step78848 : Forces 14 118 12 [1,7,6,0,10,11,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127163⟩, True.intro⟩, True.intro⟩, step127164⟩, True.intro⟩, step127165⟩, True.intro⟩, step127166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78849 : Forces 14 118 12 [1,7,6,0,10,0,11,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step78850 : Forces 14 118 12 [1,7,6,0,10,0,0,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41554831478c41852082902),(454,p 0x366ad4356916b4154c831478c41852082902),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step78851 : Forces 14 118 12 [1,7,6,0,10,0,0,9,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40949 : Forces 14 118 11 [1,7,6,0,10,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78847⟩, True.intro⟩, step78848⟩, step78849⟩, True.intro⟩, step78850⟩, True.intro⟩, step78851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78852 : Forces 14 118 12 [1,7,6,0,0,10,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step78853 : Forces 14 118 12 [1,7,6,11,0,10,0,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127167 : Forces 14 118 13 [1,7,6,0,11,10,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127168 : Forces 14 118 13 [1,7,6,12,11,10,0,9,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step127169 : Forces 14 118 13 [1,7,6,0,11,10,12,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step127170 : Forces 14 118 13 [1,7,6,0,11,10,0,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step127171 : Forces 14 118 13 [1,7,6,0,11,10,0,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step78854 : Forces 14 118 12 [1,7,6,0,11,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127168⟩, True.intro⟩, True.intro⟩, step127169⟩, True.intro⟩, step127170⟩, True.intro⟩, step127171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78855 : Forces 14 118 12 [1,7,6,0,0,10,11,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58a41842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step78856 : Forces 14 118 12 [1,7,6,0,0,10,0,9,11,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad435691ab41528e62268c41852082902),(1667,p 0x1ce7162108)] ?_
  decide +kernel

theorem step78857 : Forces 14 118 12 [1,7,6,0,0,10,0,9,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40950 : Forces 14 118 11 [1,7,6,0,0,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78853⟩, step78854⟩, True.intro⟩, step78855⟩, True.intro⟩, step78856⟩, True.intro⟩, step78857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40951 : Forces 14 118 11 [1,7,6,0,0,0,10,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58a41842082102),(1666,p 0x25291a294a)] ?_
  decide +kernel

theorem step40952 : Forces 14 118 11 [1,7,6,0,0,0,0,9,10,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step40953 : Forces 14 118 11 [1,7,6,0,0,0,0,9,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21852 : Forces 14 118 10 [1,7,6,0,0,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40948⟩, step40949⟩, step40950⟩, step40951⟩, True.intro⟩, step40952⟩, True.intro⟩, step40953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21853 : Forces 14 118 10 [1,7,6,0,0,0,0,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step21854 : Forces 14 118 10 [1,7,6,0,0,0,0,0,0,4,9,3,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step4950 : Forces 14 118 8 [1,0,6,7,0,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(233,p 0x1b356a36aaaa9e39481ca31a3082),(232,p 0x1b356a36aaaa9e39481ca31a2882),(233,p 0x1b356a2eaa689e314814a3122082),(697,p 0x1b356a2aaa689a294814a3122082)] ?_
  decide +kernel

end Pure14L118
