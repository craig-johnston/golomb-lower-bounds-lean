import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10613 : Forces 14 118 9 [1,0,4,0,0,6,0,7,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37226 : Forces 14 118 11 [1,8,4,0,0,6,0,7,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step37227 : Forces 14 118 11 [1,8,4,10,0,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x1b6d729282641cc3462902946),(1034,p 0x1b5d529282641cc3462902946),(345,p 0x1b5d529282239cc3462902946),(690,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step70127 : Forces 14 118 12 [1,8,4,0,10,6,0,7,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step70128 : Forces 14 118 12 [1,8,4,11,10,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step70129 : Forces 14 118 12 [1,8,4,0,10,6,11,7,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d5292814938949868c41852082902),(1,p 0xdb6a94940949c68a41842082102),(1,p 0x1b5552528162106),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step70130 : Forces 14 118 12 [1,8,4,0,10,6,0,7,11,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d96a48a520992730839468c41852082902),(1333,p 0x36a94a4911ce6122106),(667,p 0xc94a50739c2108),(2000,p 0x5294)] ?_
  decide +kernel

theorem step169209 : Forces 14 118 15 [1,8,4,0,10,6,0,7,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step169210 : Forces 14 118 15 [1,8,4,14,10,6,0,7,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178240 : Forces 14 118 16 [1,8,4,0,10,6,14,7,0,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178241 : Forces 14 118 16 [1,8,4,15,10,6,14,7,0,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step185810 : Forces 14 118 18 [1,8,4,0,10,6,14,7,15,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185811 : Forces 14 118 18 [1,8,4,17,10,6,14,7,15,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step185812 : Forces 14 118 18 [1,8,4,0,10,6,14,7,15,11,17,3,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step183660 : Forces 14 118 17 [1,8,4,0,10,6,14,7,15,11,0,3,2] [] Required := by
  refine splitGap ?_ step185810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178242 : Forces 14 118 16 [1,8,4,0,10,6,14,7,15,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183660
  decide +kernel

theorem step178243 : Forces 14 118 16 [1,8,4,0,10,6,14,7,0,11,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step169211 : Forces 14 118 15 [1,8,4,0,10,6,14,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step178240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178242⟩, True.intro⟩, step178243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178244 : Forces 14 118 16 [1,8,4,0,10,6,0,7,14,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178245 : Forces 14 118 16 [1,8,4,15,10,6,0,7,14,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step178246 : Forces 14 118 16 [1,8,4,0,10,6,15,7,14,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step185813 : Forces 14 118 18 [1,8,4,0,10,6,0,7,14,11,15,3,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step185814 : Forces 14 118 18 [1,8,4,17,10,6,0,7,14,11,15,3,2] [] Required := by
  refine collision 2 5 9 13 31 ?_
  decide +kernel

theorem step185815 : Forces 14 118 18 [1,8,4,0,10,6,17,7,14,11,15,3,2] [] Required := by
  refine collision 4 8 8 11 40 ?_
  decide +kernel

theorem step183661 : Forces 14 118 17 [1,8,4,0,10,6,0,7,14,11,15,3,2] [] Required := by
  refine splitGap ?_ step185813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185814⟩, True.intro⟩, True.intro⟩, step185815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178247 : Forces 14 118 16 [1,8,4,0,10,6,0,7,14,11,15,3,2] [] Required := by
  refine advance 4 6 ?_ step183661
  decide +kernel

theorem step169212 : Forces 14 118 15 [1,8,4,0,10,6,0,7,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step178244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178245⟩, True.intro⟩, True.intro⟩, step178246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169213 : Forces 14 118 15 [1,8,4,0,10,6,0,7,0,11,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step151930 : Forces 14 118 14 [1,8,4,0,10,6,0,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step169209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169210⟩, True.intro⟩, True.intro⟩, step169211⟩, True.intro⟩, step169212⟩, True.intro⟩, step169213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116610 : Forces 14 118 13 [1,8,4,0,10,6,0,7,0,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151930
  decide +kernel

theorem step70131 : Forces 14 118 12 [1,8,4,0,10,6,0,7,0,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116610
  decide +kernel

theorem step70132 : Forces 14 118 12 [1,8,4,0,10,6,0,7,0,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step37228 : Forces 14 118 11 [1,8,4,0,10,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70128⟩, True.intro⟩, True.intro⟩, step70129⟩, True.intro⟩, step70130⟩, step70131⟩, step70132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37229 : Forces 14 118 11 [1,8,4,0,0,6,10,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1b55525281a48841842082102),(1666,p 0x1b5494a46922106),(3334,p 0x5494a4294a),(1666,p 0x5294)] ?_
  decide +kernel

theorem step70133 : Forces 14 118 12 [1,8,4,0,0,6,0,7,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step70134 : Forces 14 118 12 [1,8,4,11,0,6,0,7,10,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x6d5294914a4131ce61a2948),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step70135 : Forces 14 118 12 [1,8,4,0,11,6,0,7,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step70136 : Forces 14 118 12 [1,8,4,0,0,6,11,7,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step169214 : Forces 14 118 15 [1,8,4,0,0,6,0,7,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step178248 : Forces 14 118 16 [1,8,4,14,0,6,0,7,10,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step178249 : Forces 14 118 16 [1,8,4,14,15,6,0,7,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step178250 : Forces 14 118 16 [1,8,4,14,0,6,15,7,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step178251 : Forces 14 118 16 [1,8,4,14,0,6,0,7,10,11,15,3,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step169215 : Forces 14 118 15 [1,8,4,14,0,6,0,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step178248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178249⟩, True.intro⟩, step178250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178252 : Forces 14 118 16 [1,8,4,0,14,6,0,7,10,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178253 : Forces 14 118 16 [1,8,4,15,14,6,0,7,10,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step178254 : Forces 14 118 16 [1,8,4,0,14,6,15,7,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step178255 : Forces 14 118 16 [1,8,4,0,14,6,0,7,10,11,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169216 : Forces 14 118 15 [1,8,4,0,14,6,0,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step178252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178253⟩, True.intro⟩, True.intro⟩, step178254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169217 : Forces 14 118 15 [1,8,4,0,0,6,14,7,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step169218 : Forces 14 118 15 [1,8,4,0,0,6,0,7,10,11,14,3,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step151931 : Forces 14 118 14 [1,8,4,0,0,6,0,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step169214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169215⟩, step169216⟩, True.intro⟩, step169217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116611 : Forces 14 118 13 [1,8,4,0,0,6,0,7,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151931
  decide +kernel

theorem step70137 : Forces 14 118 12 [1,8,4,0,0,6,0,7,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116611
  decide +kernel

theorem step70138 : Forces 14 118 12 [1,8,4,0,0,6,0,7,10,0,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x2e52924473986922106),(1,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step37230 : Forces 14 118 11 [1,8,4,0,0,6,0,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70134⟩, step70135⟩, True.intro⟩, step70136⟩, True.intro⟩, True.intro⟩, step70137⟩, step70138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70139 : Forces 14 118 12 [1,8,4,0,0,6,0,7,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70140 : Forces 14 118 12 [1,8,4,11,0,6,0,7,0,10,0,3,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step169219 : Forces 14 118 15 [1,8,4,0,11,6,0,7,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step169220 : Forces 14 118 15 [1,8,4,14,11,6,0,7,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178256 : Forces 14 118 16 [1,8,4,0,11,6,14,7,0,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178257 : Forces 14 118 16 [1,8,4,15,11,6,14,7,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step183662 : Forces 14 118 17 [1,8,4,0,11,6,14,7,15,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183663 : Forces 14 118 17 [1,8,4,16,11,6,14,7,15,10,0,3,2] [] Required := by
  refine collision 0 6 6 10 46 ?_
  decide +kernel

theorem step183664 : Forces 14 118 17 [1,8,4,0,11,6,14,7,15,10,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step178258 : Forces 14 118 16 [1,8,4,0,11,6,14,7,15,10,0,3,2] [] Required := by
  refine splitGap ?_ step183662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178259 : Forces 14 118 16 [1,8,4,0,11,6,14,7,0,10,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step169221 : Forces 14 118 15 [1,8,4,0,11,6,14,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step178256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178258⟩, True.intro⟩, step178259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178260 : Forces 14 118 16 [1,8,4,0,11,6,0,7,14,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178261 : Forces 14 118 16 [1,8,4,15,11,6,0,7,14,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step178262 : Forces 14 118 16 [1,8,4,0,11,6,15,7,14,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step183665 : Forces 14 118 17 [1,8,4,0,11,6,0,7,14,10,15,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step183666 : Forces 14 118 17 [1,8,4,16,11,6,0,7,14,10,15,3,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step183667 : Forces 14 118 17 [1,8,4,0,11,6,16,7,14,10,15,3,2] [] Required := by
  refine priced 5 [(2,p 0x122106),(1,p 0x2108)] ?_
  decide +kernel

theorem step178263 : Forces 14 118 16 [1,8,4,0,11,6,0,7,14,10,15,3,2] [] Required := by
  refine splitGap ?_ step183665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183666⟩, True.intro⟩, True.intro⟩, step183667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169222 : Forces 14 118 15 [1,8,4,0,11,6,0,7,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step178260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178261⟩, True.intro⟩, True.intro⟩, step178262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169223 : Forces 14 118 15 [1,8,4,0,11,6,0,7,0,10,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step151932 : Forces 14 118 14 [1,8,4,0,11,6,0,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step169219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169220⟩, True.intro⟩, True.intro⟩, step169221⟩, True.intro⟩, step169222⟩, True.intro⟩, step169223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116612 : Forces 14 118 13 [1,8,4,0,11,6,0,7,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151932
  decide +kernel

theorem step70141 : Forces 14 118 12 [1,8,4,0,11,6,0,7,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116612
  decide +kernel

theorem step70142 : Forces 14 118 12 [1,8,4,0,0,6,11,7,0,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad454a4a04a4e25262268a41842082102),(1,p 0x6ad65494a06922106)] ?_
  decide +kernel

theorem step169224 : Forces 14 118 15 [1,8,4,0,0,6,0,7,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step169225 : Forces 14 118 15 [1,8,4,14,0,6,0,7,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step178264 : Forces 14 118 16 [1,8,4,0,14,6,0,7,11,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178265 : Forces 14 118 16 [1,8,4,15,14,6,0,7,11,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step178266 : Forces 14 118 16 [1,8,4,0,14,6,15,7,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step178267 : Forces 14 118 16 [1,8,4,0,14,6,0,7,11,10,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169226 : Forces 14 118 15 [1,8,4,0,14,6,0,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step178264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178265⟩, True.intro⟩, True.intro⟩, step178266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169227 : Forces 14 118 15 [1,8,4,0,0,6,14,7,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step169228 : Forces 14 118 15 [1,8,4,0,0,6,0,7,11,10,14,3,2] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step151933 : Forces 14 118 14 [1,8,4,0,0,6,0,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step169224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169225⟩, step169226⟩, True.intro⟩, step169227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116613 : Forces 14 118 13 [1,8,4,0,0,6,0,7,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151933
  decide +kernel

theorem step70143 : Forces 14 118 12 [1,8,4,0,0,6,0,7,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116613
  decide +kernel

theorem step70144 : Forces 14 118 12 [1,8,4,0,0,6,0,7,0,10,11,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xa9494111ce61a58841842082102),(1666,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step37231 : Forces 14 118 11 [1,8,4,0,0,6,0,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70140⟩, step70141⟩, True.intro⟩, step70142⟩, True.intro⟩, step70143⟩, True.intro⟩, step70144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37232 : Forces 14 118 11 [1,8,4,0,0,6,0,7,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step19979 : Forces 14 118 10 [1,8,4,0,0,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37227⟩, step37228⟩, True.intro⟩, step37229⟩, True.intro⟩, step37230⟩, step37231⟩, step37232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10614 : Forces 14 118 9 [1,8,4,0,0,6,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step19979
  decide +kernel

theorem step10615 : Forces 14 118 9 [1,0,4,8,0,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 10004 [(323,p 0xdb6d96941524e622394818a3162882),(483,p 0xdb6a94941320e61e314818a3122082),(162,p 0x6db54a4a0990730f18a4122082),(484,p 0x6d954a4a0990730d18a4122082),(161,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step19980 : Forces 14 118 10 [1,0,4,0,8,6,0,7,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19981 : Forces 14 118 10 [1,9,4,0,8,6,0,7,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step19982 : Forces 14 118 10 [1,0,4,9,8,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19983 : Forces 14 118 10 [1,0,4,0,8,6,9,7,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step19984 : Forces 14 118 10 [1,0,4,0,8,6,0,7,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step37233 : Forces 14 118 11 [1,0,4,0,8,6,0,7,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37234 : Forces 14 118 11 [1,10,4,0,8,6,0,7,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step37235 : Forces 14 118 11 [1,0,4,10,8,6,0,7,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step37236 : Forces 14 118 11 [1,0,4,0,8,6,10,7,0,9,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37237 : Forces 14 118 11 [1,0,4,0,8,6,0,7,10,9,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37238 : Forces 14 118 11 [1,0,4,0,8,6,0,7,0,9,10,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e612728f1c831a3082),(31,p 0xd96941528e612728f1c831a3082),(427,p 0xd94941524e610728d1883162882),(183,p 0xc94941324e610728d1883162882),(183,p 0xa94941320e610728b1483122082),(122,p 0xa94941320e60e728b1483122082),(609,p 0x5494a088e730910830e1882),(61,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step19985 : Forces 14 118 10 [1,0,4,0,8,6,0,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37234⟩, True.intro⟩, step37235⟩, True.intro⟩, True.intro⟩, step37236⟩, True.intro⟩, step37237⟩, True.intro⟩, step37238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19986 : Forces 14 118 10 [1,0,4,0,8,6,0,7,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step10616 : Forces 14 118 9 [1,0,4,0,8,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step19980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19981⟩, True.intro⟩, step19982⟩, True.intro⟩, True.intro⟩, step19983⟩, True.intro⟩, step19984⟩, step19985⟩, step19986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10617 : Forces 14 118 9 [1,0,4,0,0,6,8,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step10618 : Forces 14 118 9 [1,0,4,0,0,6,0,7,8,0,0,3,2] [] Required := by
  refine priced 10003 [(360,p 0xdb66a9235482a51cc4cf1c831a3082),(36,p 0xdb66a9235482a51cc44f18831a3082),(72,p 0xdb66a9235482a51cc44d18831a3082),(36,p 0xdb66a9235482a49cc44d18831a3082),(72,p 0xdb65a9229482649cc34d1483122082),(107,p 0xdb2529229482641cc34d1483122082),(972,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step19987 : Forces 14 118 10 [1,0,4,0,0,6,0,7,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70145 : Forces 14 118 12 [1,9,4,0,0,6,0,7,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70146 : Forces 14 118 12 [1,9,4,11,0,6,0,7,0,8,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a9273111ca40c51862883142),(952,p 0xd9ab51529282a41cc3c62902946),(239,p 0xd9ab51529282241cc3462902946)] ?_
  decide +kernel

theorem step116614 : Forces 14 118 13 [1,9,4,0,11,6,0,7,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116615 : Forces 14 118 13 [1,9,4,12,11,6,0,7,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178268 : Forces 14 118 16 [1,9,4,0,11,6,12,7,0,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178269 : Forces 14 118 16 [1,9,4,15,11,6,12,7,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step183668 : Forces 14 118 17 [1,9,4,0,11,6,12,7,15,8,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183669 : Forces 14 118 17 [1,9,4,16,11,6,12,7,15,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183670 : Forces 14 118 17 [1,9,4,0,11,6,12,7,15,8,16,3,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step178270 : Forces 14 118 16 [1,9,4,0,11,6,12,7,15,8,0,3,2] [] Required := by
  refine splitGap ?_ step183668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178271 : Forces 14 118 16 [1,9,4,0,11,6,12,7,0,8,15,3,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step169229 : Forces 14 118 15 [1,9,4,0,11,6,12,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step178268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178270⟩, True.intro⟩, step178271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151934 : Forces 14 118 14 [1,9,4,0,11,6,12,7,0,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169229
  decide +kernel

theorem step116616 : Forces 14 118 13 [1,9,4,0,11,6,12,7,0,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151934
  decide +kernel

theorem step116617 : Forces 14 118 13 [1,9,4,0,11,6,0,7,12,8,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116618 : Forces 14 118 13 [1,9,4,0,11,6,0,7,0,8,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70147 : Forces 14 118 12 [1,9,4,0,11,6,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116615⟩, True.intro⟩, True.intro⟩, step116616⟩, True.intro⟩, step116617⟩, True.intro⟩, step116618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116619 : Forces 14 118 13 [1,9,4,0,0,6,11,7,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116620 : Forces 14 118 13 [1,9,4,12,0,6,11,7,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab515292814938f18a40a51852882942),(1334,p 0x1b356a2a525025271e3148),(666,p 0xa4a4294a)] ?_
  decide +kernel

theorem step116621 : Forces 14 118 13 [1,9,4,0,12,6,11,7,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step116622 : Forces 14 118 13 [1,9,4,0,0,6,11,7,12,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d692268a41842082102)] ?_
  decide +kernel

theorem step116623 : Forces 14 118 13 [1,9,4,0,0,6,11,7,0,8,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70148 : Forces 14 118 12 [1,9,4,0,0,6,11,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116620⟩, step116621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116622⟩, True.intro⟩, step116623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116624 : Forces 14 118 13 [1,9,4,0,0,6,0,7,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step116625 : Forces 14 118 13 [1,9,4,12,0,6,0,7,11,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step116626 : Forces 14 118 13 [1,9,4,0,12,6,0,7,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step116627 : Forces 14 118 13 [1,9,4,0,0,6,12,7,11,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116628 : Forces 14 118 13 [1,9,4,0,0,6,0,7,11,8,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step70149 : Forces 14 118 12 [1,9,4,0,0,6,0,7,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step116624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116625⟩, step116626⟩, True.intro⟩, step116627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70150 : Forces 14 118 12 [1,9,4,0,0,6,0,7,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37239 : Forces 14 118 11 [1,9,4,0,0,6,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70146⟩, step70147⟩, True.intro⟩, step70148⟩, True.intro⟩, step70149⟩, True.intro⟩, step70150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19988 : Forces 14 118 10 [1,9,4,0,0,6,0,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37239
  decide +kernel

theorem step19989 : Forces 14 118 10 [1,0,4,9,0,6,0,7,0,8,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step37240 : Forces 14 118 11 [1,0,4,0,9,6,0,7,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37241 : Forces 14 118 11 [1,10,4,0,9,6,0,7,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37242 : Forces 14 118 11 [1,0,4,10,9,6,0,7,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37243 : Forces 14 118 11 [1,0,4,0,9,6,10,7,0,8,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37244 : Forces 14 118 11 [1,0,4,0,9,6,0,7,10,8,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37245 : Forces 14 118 11 [1,0,4,0,9,6,0,7,0,8,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step19990 : Forces 14 118 10 [1,0,4,0,9,6,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step37240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37241⟩, True.intro⟩, step37242⟩, True.intro⟩, True.intro⟩, step37243⟩, True.intro⟩, step37244⟩, True.intro⟩, step37245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19991 : Forces 14 118 10 [1,0,4,0,0,6,9,7,0,8,0,3,2] [] Required := by
  refine priced 50 [(4,p 0x6cd5a8a94940a49c4a4c44d1483122082),(1,p 0x366ad454a4a04a4e44d1083122082),(2,p 0x366ad454a4a04a4e3cd1083122082),(1,p 0x3662d454a4a04a4e3cb10830e1882),(1,p 0xd5ac992940d10840e1882)] ?_
  decide +kernel

theorem step19992 : Forces 14 118 10 [1,0,4,0,0,6,0,7,9,8,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step19993 : Forces 14 118 10 [1,0,4,0,0,6,0,7,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step10619 : Forces 14 118 9 [1,0,4,0,0,6,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step19987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19988⟩, True.intro⟩, step19989⟩, step19990⟩, True.intro⟩, step19991⟩, True.intro⟩, step19992⟩, True.intro⟩, step19993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10620 : Forces 14 118 9 [1,0,4,0,0,6,0,7,0,0,8,3,2] [] Required := by
  refine priced 9998 [(265,p 0x6db35282a49cc4d11c831a3082),(45,p 0x6db31282649cc44d1883162882),(88,p 0x6db2d282649cc44d1883162882),(44,p 0x6db2d282649cc44d1883122082),(222,p 0x6d729282649cc3cd1883122082),(44,p 0x6d729282641cc3cd1883122082),(442,p 0x6d525282239cc34910830e1882),(664,p 0x55325282239cc34910830e1882)] ?_
  decide +kernel

theorem step4559 : Forces 14 118 8 [1,0,4,0,0,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10614⟩, True.intro⟩, step10615⟩, step10616⟩, True.intro⟩, step10617⟩, True.intro⟩, step10618⟩, step10619⟩, step10620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10621 : Forces 14 118 9 [1,0,4,0,0,6,0,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f1883162882),(2,p 0x1b6ca524aa641cc3cd1083122082),(2,p 0x1b294a2688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10622 : Forces 14 118 9 [1,8,4,0,0,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x36a94a4933c73986922106),(1,p 0x2ea94a4933c73986922106)] ?_
  decide +kernel

theorem step10623 : Forces 14 118 9 [1,0,4,8,0,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(806,p 0xdb66a925d524e622394818a3162882),(81,p 0xdaa52924d11ce61a314814a3122082),(161,p 0x1b54a5249a239cc18a5122082),(242,p 0x1b54a5249a239cc14a5122082),(162,p 0x6ca5289a239cc14a50e1882)] ?_
  decide +kernel

theorem step10624 : Forces 14 118 9 [1,0,4,0,8,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0xdb66a926d528e612728f1c831a3082),(1111,p 0x6d529492678e730910830e1882)] ?_
  decide +kernel

theorem step19994 : Forces 14 118 10 [1,0,4,0,0,6,8,0,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19995 : Forces 14 118 10 [1,9,4,0,0,6,8,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step19996 : Forces 14 118 10 [1,0,4,9,0,6,8,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step19997 : Forces 14 118 10 [1,0,4,0,9,6,8,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250610828f1883162882),(278,p 0x1b54a524990838b10830e1882),(556,p 0x36a94a49321070e1882)] ?_
  decide +kernel

theorem step19998 : Forces 14 118 10 [1,0,4,0,0,6,8,9,7,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step19999 : Forces 14 118 10 [1,0,4,0,0,6,8,0,7,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20000 : Forces 14 118 10 [1,0,4,0,0,6,8,0,7,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step10625 : Forces 14 118 9 [1,0,4,0,0,6,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step19994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19995⟩, True.intro⟩, step19996⟩, step19997⟩, True.intro⟩, True.intro⟩, step19998⟩, True.intro⟩, step19999⟩, step20000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10626 : Forces 14 118 9 [1,0,4,0,0,6,0,8,7,0,0,3,2] [] Required := by
  refine priced 10003 [(360,p 0xdb66a9235482a51cc4cf1c831a3082),(36,p 0xdb66a9235482a51cc44f18831a3082),(72,p 0xdb66a9235482a51cc44d18831a3082),(36,p 0xdb66a9235482a49cc44d18831a3082),(72,p 0xdb65a9229482649cc34d1483122082),(107,p 0xdb2529229482641cc34d1483122082),(972,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step10627 : Forces 14 118 9 [1,0,4,0,0,6,0,0,7,8,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step10628 : Forces 14 118 9 [1,0,4,0,0,6,0,0,7,0,8,3,2] [] Required := by
  refine priced 10000 [(114,p 0x6cd524baa49cc44f18831a3082),(57,p 0x6cd524aa649cc44f18831a3082),(115,p 0x6cd524aa649cc44f1883162882),(714,p 0x6cd524aa649cc3cd1883122082),(29,p 0xa5289a239cc34910830e1882),(714,p 0x294a2688e730d10840e1882),(28,p 0x294a2688e730b10840e1882)] ?_
  decide +kernel

theorem step4560 : Forces 14 118 8 [1,0,4,0,0,6,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step10621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10622⟩, True.intro⟩, step10623⟩, step10624⟩, True.intro⟩, step10625⟩, step10626⟩, True.intro⟩, step10627⟩, step10628⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
