import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12573 : Forces 14 118 10 [1,5,8,0,0,2,0,0,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e62278c41852082902),(2,p 0x1b6d555320e61e68841842082102),(2,p 0x1b5534d11ce61a2108)] ?_
  decide +kernel

theorem step12574 : Forces 14 118 10 [1,5,8,9,0,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 10001 [(116,p 0xdb6dae99273111ca40c51862883142),(117,p 0xdb6baa990730f18a40c51862883142),(1046,p 0x1b6d555320e61e3148),(116,p 0x1b6d555120e61e3148),(349,p 0x1b5554d120e61a3148)] ?_
  decide +kernel

theorem step12575 : Forces 14 118 10 [1,5,8,0,9,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(769,p 0xdb6caa990730839478c41862083102),(3846,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step12576 : Forces 14 118 10 [1,5,8,0,0,2,9,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(294,p 0xdb6dae520e29062678e41862083102),(588,p 0xdb6baa4a0e25061e68841842082102),(294,p 0xdb6aaa4a0e21061e68841842082102),(589,p 0x1955321081a2108)] ?_
  decide +kernel

theorem step23535 : Forces 14 118 11 [1,5,8,0,0,2,0,9,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step23536 : Forces 14 118 11 [1,5,8,10,0,2,0,9,0,0,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xdb6a94941320e61e3148),(333,p 0xdb6a94941120e61a3148),(1000,p 0xdaaa92941120e61a3148),(333,p 0xdaaa92940f1ce61a3148)] ?_
  decide +kernel

theorem step23537 : Forces 14 118 11 [1,5,8,0,10,2,0,9,0,0,0,4,3] [] Required := by
  refine priced 80 [(1,p 0x6db6cb4a0a92730939478c41862083102),(2,p 0x6db6cb4a0a92730839478c41862083102),(1,p 0x6db5ca4a0a92730839478c41862083102),(1,p 0x6db5ca4a0990730839468c41852082902),(18,p 0x32a92948739c2108),(14,p 0x5494a439ce)] ?_
  decide +kernel

theorem step23538 : Forces 14 118 11 [1,5,8,0,0,2,10,9,0,0,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x36daa525025271e68841842082102),(476,p 0x1b55325281a2108),(952,p 0x1525291a2108)] ?_
  decide +kernel

theorem step44162 : Forces 14 118 12 [1,5,8,0,0,2,0,9,10,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step44163 : Forces 14 118 12 [1,5,8,11,0,2,0,9,10,0,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step44164 : Forces 14 118 12 [1,5,8,0,11,2,0,9,10,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step44165 : Forces 14 118 12 [1,5,8,0,0,2,11,9,10,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step83092 : Forces 14 118 13 [1,5,8,0,0,2,0,9,10,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step83093 : Forces 14 118 13 [1,5,8,12,0,2,0,9,10,11,0,4,3] [] Required := by
  refine priced 9999 [(588,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(1177,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step83094 : Forces 14 118 13 [1,5,8,0,12,2,0,9,10,11,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83095 : Forces 14 118 13 [1,5,8,0,0,2,12,9,10,11,0,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step83096 : Forces 14 118 13 [1,5,8,0,0,2,0,9,10,11,12,4,3] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step44166 : Forces 14 118 12 [1,5,8,0,0,2,0,9,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step83092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83093⟩, step83094⟩, True.intro⟩, step83095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44167 : Forces 14 118 12 [1,5,8,0,0,2,0,9,10,0,11,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1b294914a41320e61e68841842082102),(1428,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step23539 : Forces 14 118 11 [1,5,8,0,0,2,0,9,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step44162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44163⟩, step44164⟩, True.intro⟩, step44165⟩, True.intro⟩, True.intro⟩, step44166⟩, step44167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44168 : Forces 14 118 12 [1,5,8,0,0,2,0,9,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44169 : Forces 14 118 12 [1,5,8,11,0,2,0,9,0,10,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step44170 : Forces 14 118 12 [1,5,8,0,11,2,0,9,0,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step44171 : Forces 14 118 12 [1,5,8,0,0,2,11,9,0,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step83097 : Forces 14 118 13 [1,5,8,0,0,2,0,9,11,10,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step83098 : Forces 14 118 13 [1,5,8,12,0,2,0,9,11,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step83099 : Forces 14 118 13 [1,5,8,0,12,2,0,9,11,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83100 : Forces 14 118 13 [1,5,8,0,0,2,12,9,11,10,0,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step83101 : Forces 14 118 13 [1,5,8,0,0,2,0,9,11,10,12,4,3] [] Required := by
  refine priced 10003 [(227,p 0x1528e62678c41862083102),(228,p 0x1524e62278c41862083102),(454,p 0x1324e61e68841842082102),(227,p 0x890730f34420c2104),(228,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step44172 : Forces 14 118 12 [1,5,8,0,0,2,0,9,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step83097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83098⟩, step83099⟩, True.intro⟩, step83100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44173 : Forces 14 118 12 [1,5,8,0,0,2,0,9,0,10,11,4,3] [] Required := by
  refine priced 10001 [(833,p 0xa94941120e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x4a521ce7162108),(2500,p 0x12948739c294a)] ?_
  decide +kernel

theorem step23540 : Forces 14 118 11 [1,5,8,0,0,2,0,9,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44169⟩, step44170⟩, True.intro⟩, step44171⟩, True.intro⟩, step44172⟩, True.intro⟩, step44173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23541 : Forces 14 118 11 [1,5,8,0,0,2,0,9,0,0,10,4,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step12577 : Forces 14 118 10 [1,5,8,0,0,2,0,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23536⟩, step23537⟩, True.intro⟩, step23538⟩, True.intro⟩, step23539⟩, step23540⟩, step23541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23542 : Forces 14 118 11 [1,5,8,0,0,2,0,0,9,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step23543 : Forces 14 118 11 [1,5,8,10,0,2,0,0,9,0,0,4,3] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0x32a94a4933c7398314a),(1667,p 0x529444739c294a)] ?_
  decide +kernel

theorem step23544 : Forces 14 118 11 [1,5,8,0,10,2,0,0,9,0,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x2e529444739c2108)] ?_
  decide +kernel

theorem step23545 : Forces 14 118 11 [1,5,8,0,0,2,10,0,9,0,0,4,3] [] Required := by
  refine priced 10002 [(952,p 0x6db2d492a4a0e25061e68841842082102),(477,p 0x6d7294926420e21061e68841842082102),(1428,p 0x2e529421081a2108)] ?_
  decide +kernel

theorem step23546 : Forces 14 118 11 [1,5,8,0,0,2,0,10,9,0,0,4,3] [] Required := by
  refine priced 9999 [(588,p 0x6db354918a41528e62278c41862083102),(1177,p 0xdaa52924473986922106)] ?_
  decide +kernel

theorem step23547 : Forces 14 118 11 [1,5,8,0,0,2,0,0,9,10,0,4,3] [] Required := by
  refine priced 10003 [(455,p 0x6cd5a86ad25d528e62278c41862083102),(454,p 0x6cd5a85ad255324e61e68841842082102),(455,p 0x1ab5933c73986922106),(454,p 0x62d64cf1ce61a2108)] ?_
  decide +kernel

theorem step23548 : Forces 14 118 11 [1,5,8,0,0,2,0,0,9,0,10,4,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step12578 : Forces 14 118 10 [1,5,8,0,0,2,0,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step23542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23543⟩, step23544⟩, True.intro⟩, step23545⟩, step23546⟩, True.intro⟩, step23547⟩, step23548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23549 : Forces 14 118 11 [1,5,8,0,0,2,0,0,0,9,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step23550 : Forces 14 118 11 [1,5,8,10,0,2,0,0,0,9,0,4,3] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6a94731320a40c51862883142),(161,p 0x6cd5a8daea94731120a40c51862883142),(161,p 0x6cd5a8daea9273111ca40c51862883142),(645,p 0xd9ab51755320e61e3148),(162,p 0xd9ab51555320e61e3148)] ?_
  decide +kernel

theorem step23551 : Forces 14 118 11 [1,5,8,0,10,2,0,0,0,9,0,4,3] [] Required := by
  refine priced 9999 [(769,p 0x6cd5a8daa992730839478c41862083102),(1026,p 0x316b2689e39cc),(1026,p 0xb5ac9a239ce),(1025,p 0x264210)] ?_
  decide +kernel

theorem step23552 : Forces 14 118 11 [1,5,8,0,0,2,10,0,0,9,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step44174 : Forces 14 118 12 [1,5,8,0,0,2,0,10,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44175 : Forces 14 118 12 [1,5,8,11,0,2,0,10,0,9,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step44176 : Forces 14 118 12 [1,5,8,0,11,2,0,10,0,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step44177 : Forces 14 118 12 [1,5,8,0,0,2,11,10,0,9,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step83102 : Forces 14 118 13 [1,5,8,0,0,2,0,10,11,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step83103 : Forces 14 118 13 [1,5,8,12,0,2,0,10,11,9,0,4,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step83104 : Forces 14 118 13 [1,5,8,0,12,2,0,10,11,9,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83105 : Forces 14 118 13 [1,5,8,0,0,2,12,10,11,9,0,4,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step83106 : Forces 14 118 13 [1,5,8,0,0,2,0,10,11,9,12,4,3] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step44178 : Forces 14 118 12 [1,5,8,0,0,2,0,10,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step83102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83103⟩, step83104⟩, True.intro⟩, step83105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44179 : Forces 14 118 12 [1,5,8,0,0,2,0,10,0,9,11,4,3] [] Required := by
  refine priced 10001 [(833,p 0xa94941120e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x4a521ce7162108),(2500,p 0x12948739c294a)] ?_
  decide +kernel

theorem step23553 : Forces 14 118 11 [1,5,8,0,0,2,0,10,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44175⟩, step44176⟩, True.intro⟩, step44177⟩, True.intro⟩, step44178⟩, True.intro⟩, step44179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44180 : Forces 14 118 12 [1,5,8,0,0,2,0,0,10,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step44181 : Forces 14 118 12 [1,5,8,11,0,2,0,0,10,9,0,4,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step44182 : Forces 14 118 12 [1,5,8,0,11,2,0,0,10,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step44183 : Forces 14 118 12 [1,5,8,0,0,2,11,0,10,9,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step44184 : Forces 14 118 12 [1,5,8,0,0,2,0,11,10,9,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x366ad4356918b41528e62278c41862083102),(1,p 0x1b356a16b49324e61e68841842082102),(1,p 0x18b58f1ce61a2108)] ?_
  decide +kernel

theorem step44185 : Forces 14 118 12 [1,5,8,0,0,2,0,0,10,9,11,4,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e62278c41852082902),(2,p 0x55320e61e68841842082102),(2,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step23554 : Forces 14 118 11 [1,5,8,0,0,2,0,0,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step44180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44181⟩, step44182⟩, True.intro⟩, step44183⟩, step44184⟩, True.intro⟩, True.intro⟩, step44185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23555 : Forces 14 118 11 [1,5,8,0,0,2,0,0,0,9,10,4,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step12579 : Forces 14 118 10 [1,5,8,0,0,2,0,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step23549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23550⟩, step23551⟩, True.intro⟩, step23552⟩, step23553⟩, step23554⟩, True.intro⟩, step23555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12580 : Forces 14 118 10 [1,5,8,0,0,2,0,0,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step5937 : Forces 14 118 9 [1,5,8,0,0,2,0,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12574⟩, step12575⟩, True.intro⟩, step12576⟩, step12577⟩, step12578⟩, step12579⟩, step12580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12581 : Forces 14 118 10 [1,5,0,8,0,2,0,0,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step12582 : Forces 14 118 10 [1,5,9,8,0,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 10001 [(116,p 0xdb6dae99273111ca40c51862883142),(117,p 0xdb6baa990730f18a40c51862883142),(1046,p 0x1b6d555320e61e3148),(116,p 0x1b6d555120e61e3148),(349,p 0x1b5554d120e61a3148)] ?_
  decide +kernel

theorem step12583 : Forces 14 118 10 [1,5,0,8,9,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0xdb6daea92730939441c834618830c2)] ?_
  decide +kernel

theorem step12584 : Forces 14 118 10 [1,5,0,8,0,2,9,0,0,0,0,4,3] [] Required := by
  refine priced 10003 [(175,p 0xdb6dae520e29062641483c618830c2),(176,p 0xdb6daa4a0e250622394834418820c2),(351,p 0xdb6baa4a0e25061e394824418820c2),(351,p 0xdb6aaa4a0e21061e314824418820c2),(351,p 0xdb6aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23556 : Forces 14 118 11 [1,5,0,8,0,2,0,9,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23557 : Forces 14 118 11 [1,5,10,8,0,2,0,9,0,0,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xdb6a94941320e61e3148),(333,p 0xdb6a94941120e61a3148),(1000,p 0xdaaa92941120e61a3148),(333,p 0xdaaa92940f1ce61a3148)] ?_
  decide +kernel

theorem step23558 : Forces 14 118 11 [1,5,0,8,10,2,0,9,0,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x6db6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23559 : Forces 14 118 11 [1,5,0,8,0,2,10,9,0,0,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x6db5ca4a04a4e25261e39482c418820c2)] ?_
  decide +kernel

theorem step44186 : Forces 14 118 12 [1,5,0,8,0,2,0,9,10,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step44187 : Forces 14 118 12 [1,5,11,8,0,2,0,9,10,0,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step44188 : Forces 14 118 12 [1,5,0,8,11,2,0,9,10,0,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step44189 : Forces 14 118 12 [1,5,0,8,0,2,11,9,10,0,0,4,3] [] Required := by
  refine priced 10002 [(357,p 0x36d9aa48c520528e294626414834618830c2),(833,p 0xdb25a9229481e314824418820c2),(120,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step44190 : Forces 14 118 12 [1,5,0,8,0,2,0,9,10,11,0,4,3] [] Required := by
  refine priced 9996 [(180,p 0x366ad435691ab41728e626414834618830c2),(90,p 0x366ad435691ab41524e622414834618830c2),(45,p 0x366ad435691ab41524e622394834618830c2),(90,p 0x366ad4356916b41524e622394834618830c2),(856,p 0xd9ab51320e61e314824418820c2)] ?_
  decide +kernel

theorem step83107 : Forces 14 118 13 [1,5,0,8,0,2,0,9,10,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83108 : Forces 14 118 13 [1,5,12,8,0,2,0,9,10,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step83109 : Forces 14 118 13 [1,5,0,8,12,2,0,9,10,0,11,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83110 : Forces 14 118 13 [1,5,0,8,0,2,12,9,10,0,11,4,3] [] Required := by
  refine priced 10002 [(556,p 0x365a92294822394824418820c2),(555,p 0x1b2d491e394824418820c2),(556,p 0x1b29491e314824418820c2)] ?_
  decide +kernel

theorem step83111 : Forces 14 118 13 [1,5,0,8,0,2,0,9,10,12,11,4,3] [] Required := by
  refine priced 10003 [(185,p 0x1528e626414834618830c2),(371,p 0x1528e622394834618830c2),(370,p 0x1324e61e314824418820c2),(185,p 0x1320e61a294824418820c2)] ?_
  decide +kernel

theorem step44191 : Forces 14 118 12 [1,5,0,8,0,2,0,9,10,0,11,4,3] [] Required := by
  refine splitGap ?_ step83107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83108⟩, True.intro⟩, step83109⟩, True.intro⟩, step83110⟩, True.intro⟩, True.intro⟩, step83111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23560 : Forces 14 118 11 [1,5,0,8,0,2,0,9,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step44186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44187⟩, True.intro⟩, step44188⟩, True.intro⟩, step44189⟩, True.intro⟩, True.intro⟩, step44190⟩, step44191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23561 : Forces 14 118 11 [1,5,0,8,0,2,0,9,0,10,0,4,3] [] Required := by
  refine priced 10003 [(108,p 0x6cd5a8d9a941528e626414834618830c2),(161,p 0x6cd5a8d96941528e622414834618830c2),(161,p 0x6cd5a8d96941524e622394834618830c2),(645,p 0x6cd5a8b94941320e61e314824418820c2),(162,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step44192 : Forces 14 118 12 [1,5,0,8,0,2,0,9,0,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44193 : Forces 14 118 12 [1,5,11,8,0,2,0,9,0,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44194 : Forces 14 118 12 [1,5,0,8,11,2,0,9,0,0,10,4,3] [] Required := by
  refine priced 10004 [(556,p 0x1b6cd4a0a92730939441c834618830c2),(555,p 0xdaa4a504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44195 : Forces 14 118 12 [1,5,0,8,0,2,11,9,0,0,10,4,3] [] Required := by
  refine priced 10003 [(278,p 0x1b6cd4a05a4e292626414834618830c2),(278,p 0x1b5ca4a04a4e252622314824418820c2),(277,p 0xdaa525025271e314824418820c2),(556,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step83112 : Forces 14 118 13 [1,5,0,8,0,2,0,9,11,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83113 : Forces 14 118 13 [1,5,12,8,0,2,0,9,11,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83114 : Forces 14 118 13 [1,5,0,8,12,2,0,9,11,0,10,4,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step83115 : Forces 14 118 13 [1,5,0,8,0,2,12,9,11,0,10,4,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step83116 : Forces 14 118 13 [1,5,0,8,0,2,0,9,11,12,10,4,3] [] Required := by
  refine priced 10003 [(185,p 0x1528e626414834618830c2),(371,p 0x1528e622394834618830c2),(370,p 0x1324e61e314824418820c2),(185,p 0x1320e61a294824418820c2)] ?_
  decide +kernel

theorem step44196 : Forces 14 118 12 [1,5,0,8,0,2,0,9,11,0,10,4,3] [] Required := by
  refine splitGap ?_ step83112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83113⟩, True.intro⟩, step83114⟩, True.intro⟩, step83115⟩, True.intro⟩, True.intro⟩, step83116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44197 : Forces 14 118 12 [1,5,0,8,0,2,0,9,0,11,10,4,3] [] Required := by
  refine priced 9996 [(180,p 0xd9a941728e626414834618830c2),(90,p 0xd9a941524e622414834618830c2),(45,p 0xd9a941524e622394834618830c2),(90,p 0xd96941524e622394834618830c2),(856,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step23562 : Forces 14 118 11 [1,5,0,8,0,2,0,9,0,0,10,4,3] [] Required := by
  refine splitGap ?_ step44192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44193⟩, True.intro⟩, step44194⟩, True.intro⟩, step44195⟩, True.intro⟩, step44196⟩, step44197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12585 : Forces 14 118 10 [1,5,0,8,0,2,0,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23557⟩, True.intro⟩, step23558⟩, True.intro⟩, step23559⟩, True.intro⟩, step23560⟩, step23561⟩, step23562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23563 : Forces 14 118 11 [1,5,0,8,0,2,0,0,9,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step23564 : Forces 14 118 11 [1,5,10,8,0,2,0,0,9,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0xdae52924d120e61a3148)] ?_
  decide +kernel

theorem step23565 : Forces 14 118 11 [1,5,0,8,10,2,0,0,9,0,0,4,3] [] Required := by
  refine priced 10004 [(93,p 0x6db35492ea94730939449c83c618830c2),(187,p 0x6db35492ea92730939441c834618830c2),(468,p 0x6db35492ea92730839439c834518828c2),(187,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step23566 : Forces 14 118 11 [1,5,0,8,0,2,10,0,9,0,0,4,3] [] Required := by
  refine priced 10002 [(278,p 0x6db35492e520e250622394834618830c2),(833,p 0x6db2d492a4a0e25061e394824418820c2),(278,p 0x6d92949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step44198 : Forces 14 118 12 [1,5,0,8,0,2,0,10,9,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step44199 : Forces 14 118 12 [1,5,11,8,0,2,0,10,9,0,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step44200 : Forces 14 118 12 [1,5,0,8,11,2,0,10,9,0,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step44201 : Forces 14 118 12 [1,5,0,8,0,2,11,10,9,0,0,4,3] [] Required := by
  refine priced 10002 [(357,p 0x36d9aa48c520528e294626414834618830c2),(833,p 0xdb25a9229481e314824418820c2),(120,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step44202 : Forces 14 118 12 [1,5,0,8,0,2,0,10,9,11,0,4,3] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83117 : Forces 14 118 13 [1,5,0,8,0,2,0,10,9,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83118 : Forces 14 118 13 [1,5,12,8,0,2,0,10,9,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step83119 : Forces 14 118 13 [1,5,0,8,12,2,0,10,9,0,11,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83120 : Forces 14 118 13 [1,5,0,8,0,2,12,10,9,0,11,4,3] [] Required := by
  refine priced 10002 [(556,p 0x365a92294822394824418820c2),(555,p 0x1b2d491e394824418820c2),(556,p 0x1b29491e314824418820c2)] ?_
  decide +kernel

theorem step83121 : Forces 14 118 13 [1,5,0,8,0,2,0,10,9,12,11,4,3] [] Required := by
  refine priced 10003 [(185,p 0x1528e626414834618830c2),(371,p 0x1528e622394834618830c2),(370,p 0x1324e61e314824418820c2),(185,p 0x1320e61a294824418820c2)] ?_
  decide +kernel

theorem step44203 : Forces 14 118 12 [1,5,0,8,0,2,0,10,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step83117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83118⟩, True.intro⟩, step83119⟩, True.intro⟩, step83120⟩, True.intro⟩, True.intro⟩, step83121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23567 : Forces 14 118 11 [1,5,0,8,0,2,0,10,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step44198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44199⟩, True.intro⟩, step44200⟩, True.intro⟩, step44201⟩, True.intro⟩, True.intro⟩, step44202⟩, step44203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23568 : Forces 14 118 11 [1,5,0,8,0,2,0,0,9,10,0,4,3] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a86ad26d528e626414834618830c2),(161,p 0x6cd5a86ad25d528e622414834618830c2),(161,p 0x6cd5a86ad25d524e622394834618830c2),(645,p 0x6cd5a85ad255320e61e314824418820c2),(162,p 0x366ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step44204 : Forces 14 118 12 [1,5,0,8,0,2,0,0,9,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step44205 : Forces 14 118 12 [1,5,11,8,0,2,0,0,9,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44206 : Forces 14 118 12 [1,5,0,8,11,2,0,0,9,0,10,4,3] [] Required := by
  refine priced 21 [(1,p 0x1b354932a92730939441c834618830c2),(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44207 : Forces 14 118 12 [1,5,0,8,0,2,11,0,9,0,10,4,3] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step83122 : Forces 14 118 13 [1,5,0,8,0,2,0,11,9,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83123 : Forces 14 118 13 [1,5,12,8,0,2,0,11,9,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83124 : Forces 14 118 13 [1,5,0,8,12,2,0,11,9,0,10,4,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step83125 : Forces 14 118 13 [1,5,0,8,0,2,12,11,9,0,10,4,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step83126 : Forces 14 118 13 [1,5,0,8,0,2,0,11,9,12,10,4,3] [] Required := by
  refine priced 10003 [(185,p 0x1528e626414834618830c2),(371,p 0x1528e622394834618830c2),(370,p 0x1324e61e314824418820c2),(185,p 0x1320e61a294824418820c2)] ?_
  decide +kernel

theorem step44208 : Forces 14 118 12 [1,5,0,8,0,2,0,11,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step83122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83123⟩, True.intro⟩, step83124⟩, True.intro⟩, step83125⟩, True.intro⟩, True.intro⟩, step83126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44209 : Forces 14 118 12 [1,5,0,8,0,2,0,0,9,11,10,4,3] [] Required := by
  refine priced 10003 [(114,p 0x6d528e626394834618830c2),(113,p 0x5d528e626394834618830c2),(228,p 0x5d524e622394834618830c2),(454,p 0x55324e61e314824418820c2),(227,p 0x4d120e61e314824418818c2),(228,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23569 : Forces 14 118 11 [1,5,0,8,0,2,0,0,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step44204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44205⟩, True.intro⟩, step44206⟩, True.intro⟩, step44207⟩, step44208⟩, True.intro⟩, step44209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12586 : Forces 14 118 10 [1,5,0,8,0,2,0,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step23563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23564⟩, True.intro⟩, step23565⟩, True.intro⟩, step23566⟩, step23567⟩, True.intro⟩, step23568⟩, step23569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12587 : Forces 14 118 10 [1,5,0,8,0,2,0,0,0,9,0,4,3] [] Required := by
  refine priced 10002 [(192,p 0xd9ab51b65528e62641483c618830c2),(96,p 0xd9ab51b5d528e622414834618830c2),(97,p 0xd9ab51b5d524e622394834618830c2),(769,p 0xd9ab51755320e61e314824418820c2),(96,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step23570 : Forces 14 118 11 [1,5,0,8,0,2,0,0,0,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step23571 : Forces 14 118 11 [1,5,10,8,0,2,0,0,0,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step23572 : Forces 14 118 11 [1,5,0,8,10,2,0,0,0,0,9,4,3] [] Required := by
  refine priced 10000 [(182,p 0x36daea92730839441c83c618830c2),(545,p 0x36daea92730839439c834518828c2),(182,p 0x36daa992730839439c834518828c2),(364,p 0x154d13c739818c6)] ?_
  decide +kernel

theorem step23573 : Forces 14 118 11 [1,5,0,8,0,2,10,0,0,0,9,4,3] [] Required := by
  refine priced 6 [(1,p 0x36ba64a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step44210 : Forces 14 118 12 [1,5,0,8,0,2,0,10,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44211 : Forces 14 118 12 [1,5,11,8,0,2,0,10,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44212 : Forces 14 118 12 [1,5,0,8,11,2,0,10,0,0,9,4,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44213 : Forces 14 118 12 [1,5,0,8,0,2,11,10,0,0,9,4,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step83127 : Forces 14 118 13 [1,5,0,8,0,2,0,10,11,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83128 : Forces 14 118 13 [1,5,12,8,0,2,0,10,11,0,9,4,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step83129 : Forces 14 118 13 [1,5,0,8,12,2,0,10,11,0,9,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83130 : Forces 14 118 13 [1,5,0,8,0,2,12,10,11,0,9,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83131 : Forces 14 118 13 [1,5,0,8,0,2,0,10,11,12,9,4,3] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step44214 : Forces 14 118 12 [1,5,0,8,0,2,0,10,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step83127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83128⟩, True.intro⟩, step83129⟩, True.intro⟩, step83130⟩, True.intro⟩, True.intro⟩, step83131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44215 : Forces 14 118 12 [1,5,0,8,0,2,0,10,0,11,9,4,3] [] Required := by
  refine priced 10002 [(208,p 0xd96941324e622394824418820c2),(1459,p 0xb94941120e61e314824418820c2),(416,p 0x4a523c7398314a),(209,p 0x94a4314a)] ?_
  decide +kernel

theorem step23574 : Forces 14 118 11 [1,5,0,8,0,2,0,10,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44211⟩, True.intro⟩, step44212⟩, True.intro⟩, step44213⟩, True.intro⟩, step44214⟩, step44215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44216 : Forces 14 118 12 [1,5,0,8,0,2,0,0,10,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step44217 : Forces 14 118 12 [1,5,11,8,0,2,0,0,10,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44218 : Forces 14 118 12 [1,5,0,8,11,2,0,0,10,0,9,4,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44219 : Forces 14 118 12 [1,5,0,8,0,2,11,0,10,0,9,4,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step83132 : Forces 14 118 13 [1,5,0,8,0,2,0,11,10,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83133 : Forces 14 118 13 [1,5,12,8,0,2,0,11,10,0,9,4,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step83134 : Forces 14 118 13 [1,5,0,8,12,2,0,11,10,0,9,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83135 : Forces 14 118 13 [1,5,0,8,0,2,12,11,10,0,9,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83136 : Forces 14 118 13 [1,5,0,8,0,2,0,11,10,12,9,4,3] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step44220 : Forces 14 118 12 [1,5,0,8,0,2,0,11,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step83132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83133⟩, True.intro⟩, step83134⟩, True.intro⟩, step83135⟩, True.intro⟩, True.intro⟩, step83136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44221 : Forces 14 118 12 [1,5,0,8,0,2,0,0,10,11,9,4,3] [] Required := by
  refine priced 10003 [(114,p 0x6d528e626394834618830c2),(113,p 0x5d528e626394834618830c2),(228,p 0x5d524e622394834618830c2),(454,p 0x55324e61e314824418820c2),(227,p 0x4d120e61e314824418818c2),(228,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23575 : Forces 14 118 11 [1,5,0,8,0,2,0,0,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step44216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44217⟩, True.intro⟩, step44218⟩, True.intro⟩, step44219⟩, step44220⟩, True.intro⟩, step44221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23576 : Forces 14 118 11 [1,5,0,8,0,2,0,0,0,10,9,4,3] [] Required := by
  refine priced 10004 [(108,p 0x1b6d528e626414834618830c2),(161,p 0x1b5d528e622414834618830c2),(161,p 0x1b5d524e622394834618830c2),(645,p 0x1755320e61e314824418820c2),(162,p 0x1555320e61e314824418820c2)] ?_
  decide +kernel

theorem step12588 : Forces 14 118 10 [1,5,0,8,0,2,0,0,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step23570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23571⟩, True.intro⟩, step23572⟩, True.intro⟩, step23573⟩, step23574⟩, step23575⟩, step23576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5938 : Forces 14 118 9 [1,5,0,8,0,2,0,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12582⟩, True.intro⟩, step12583⟩, True.intro⟩, step12584⟩, step12585⟩, step12586⟩, step12587⟩, step12588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5939 : Forces 14 118 9 [1,5,0,0,8,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 9999 [(204,p 0x1b6db6d528e61272913c618830c2),(51,p 0x1b6db6d528e612728f34618830c2),(306,p 0x1b6db65528e612728f34618830c2),(51,p 0x1b6db5d324e612728f34618830c2),(306,p 0x1b6d54d120e60e728d24318818c2),(409,p 0xdaa9a278e73091c318818c2)] ?_
  decide +kernel

end Pure14L118
