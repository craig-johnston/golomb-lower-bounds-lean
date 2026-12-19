import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11814 : Forces 14 118 9 [1,0,7,0,0,6,0,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41076 : Forces 14 118 11 [1,8,7,0,0,6,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step41077 : Forces 14 118 11 [1,8,7,10,0,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0x6cd5a8daea9473111ca40c51862883142),(811,p 0x1b356a2eaa641cc3c62902946),(270,p 0x1b356a2aaa641cc3c62902946),(541,p 0x9a239ce)] ?_
  decide +kernel

theorem step41078 : Forces 14 118 11 [1,8,7,0,10,6,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step41079 : Forces 14 118 11 [1,8,7,0,0,6,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step79158 : Forces 14 118 12 [1,8,7,0,0,6,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79159 : Forces 14 118 12 [1,8,7,11,0,6,0,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127497 : Forces 14 118 13 [1,8,7,0,11,6,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127498 : Forces 14 118 13 [1,8,7,12,11,6,0,10,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158121 : Forces 14 118 14 [1,8,7,0,11,6,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158122 : Forces 14 118 14 [1,8,7,13,11,6,12,10,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step158123 : Forces 14 118 14 [1,8,7,0,11,6,12,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step158124 : Forces 14 118 14 [1,8,7,0,11,6,12,10,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step127499 : Forces 14 118 13 [1,8,7,0,11,6,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158123⟩, True.intro⟩, step158124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127500 : Forces 14 118 13 [1,8,7,0,11,6,0,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127501 : Forces 14 118 13 [1,8,7,0,11,6,0,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79160 : Forces 14 118 12 [1,8,7,0,11,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127498⟩, True.intro⟩, True.intro⟩, step127499⟩, True.intro⟩, step127500⟩, True.intro⟩, step127501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127502 : Forces 14 118 13 [1,8,7,0,0,6,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127503 : Forces 14 118 13 [1,8,7,12,0,6,11,10,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step158125 : Forces 14 118 14 [1,8,7,0,12,6,11,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158126 : Forces 14 118 14 [1,8,7,13,12,6,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step158127 : Forces 14 118 14 [1,8,7,0,12,6,11,10,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step158128 : Forces 14 118 14 [1,8,7,0,12,6,11,10,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127504 : Forces 14 118 13 [1,8,7,0,12,6,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158127⟩, True.intro⟩, step158128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127505 : Forces 14 118 13 [1,8,7,0,0,6,11,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127506 : Forces 14 118 13 [1,8,7,0,0,6,11,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step79161 : Forces 14 118 12 [1,8,7,0,0,6,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127503⟩, step127504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127505⟩, True.intro⟩, step127506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79162 : Forces 14 118 12 [1,8,7,0,0,6,0,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step79163 : Forces 14 118 12 [1,8,7,0,0,6,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step41080 : Forces 14 118 11 [1,8,7,0,0,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79159⟩, step79160⟩, True.intro⟩, step79161⟩, True.intro⟩, step79162⟩, True.intro⟩, step79163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41081 : Forces 14 118 11 [1,8,7,0,0,6,0,0,10,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad25d528e62278c41852082902),(172,p 0x6cd5a86ad255520e61e68a41842082102)] ?_
  decide +kernel

theorem step41082 : Forces 14 118 11 [1,8,7,0,0,6,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21977 : Forces 14 118 10 [1,8,7,0,0,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41077⟩, step41078⟩, True.intro⟩, step41079⟩, step41080⟩, step41081⟩, True.intro⟩, step41082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11815 : Forces 14 118 9 [1,8,7,0,0,6,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21977
  decide +kernel

theorem step11816 : Forces 14 118 9 [1,0,7,8,0,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(377,p 0xd9ab51b5d528e62239481ca31a3082),(189,p 0xd9ab51b55524e61e314818a3122082),(377,p 0x6cd5a8aaa990730f18a4122082),(378,p 0x6cd5a8aaa890730d18a4122082),(188,p 0x4d11ce70e1082)] ?_
  decide +kernel

theorem step21978 : Forces 14 118 10 [1,0,7,0,8,6,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79164 : Forces 14 118 12 [1,9,7,0,8,6,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step79165 : Forces 14 118 12 [1,9,7,11,8,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step79166 : Forces 14 118 12 [1,9,7,0,8,6,11,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step127507 : Forces 14 118 13 [1,9,7,0,8,6,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127508 : Forces 14 118 13 [1,9,7,12,8,6,0,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158129 : Forces 14 118 14 [1,9,7,0,8,6,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158130 : Forces 14 118 14 [1,9,7,13,8,6,12,11,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step158131 : Forces 14 118 14 [1,9,7,0,8,6,12,11,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158132 : Forces 14 118 14 [1,9,7,0,8,6,12,11,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step127509 : Forces 14 118 13 [1,9,7,0,8,6,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158131⟩, True.intro⟩, step158132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127510 : Forces 14 118 13 [1,9,7,0,8,6,0,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127511 : Forces 14 118 13 [1,9,7,0,8,6,0,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79167 : Forces 14 118 12 [1,9,7,0,8,6,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127508⟩, True.intro⟩, True.intro⟩, step127509⟩, True.intro⟩, step127510⟩, True.intro⟩, step127511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79168 : Forces 14 118 12 [1,9,7,0,8,6,0,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(91,p 0x366ad4356936a94730a39478c41862083102),(727,p 0x366ad435692ea92730839478c41852082902),(273,p 0x6cd5a8aa241cc1ce5162106)] ?_
  decide +kernel

theorem step79169 : Forces 14 118 12 [1,9,7,0,8,6,0,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41083 : Forces 14 118 11 [1,9,7,0,8,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79165⟩, True.intro⟩, True.intro⟩, step79166⟩, step79167⟩, step79168⟩, True.intro⟩, step79169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21979 : Forces 14 118 10 [1,9,7,0,8,6,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41083
  decide +kernel

theorem step21980 : Forces 14 118 10 [1,0,7,9,8,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46d754939841ca1ce4162882),(2,p 0x1b356a2aaa641cc1ce5122082),(2,p 0x1ab5934d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21981 : Forces 14 118 10 [1,0,7,0,8,6,9,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21982 : Forces 14 118 10 [1,0,7,0,8,6,0,9,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step21983 : Forces 14 118 10 [1,0,7,0,8,6,0,0,9,4,0,3,2] [] Required := by
  refine priced 10004 [(192,p 0x6cd5a86ad26d524e610728f1883162882),(577,p 0x6cd5a86ad25d524e610728f1883162882),(193,p 0x6cd5a86ad25d524e610728d1883122082)] ?_
  decide +kernel

theorem step21984 : Forces 14 118 10 [1,0,7,0,8,6,0,0,0,4,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step11817 : Forces 14 118 9 [1,0,7,0,8,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21979⟩, True.intro⟩, step21980⟩, True.intro⟩, True.intro⟩, step21981⟩, step21982⟩, step21983⟩, True.intro⟩, step21984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21985 : Forces 14 118 10 [1,0,7,0,0,6,8,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79170 : Forces 14 118 12 [1,9,7,0,0,6,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step79171 : Forces 14 118 12 [1,9,7,11,0,6,8,0,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51554941c420c3c62902946)] ?_
  decide +kernel

theorem step79172 : Forces 14 118 12 [1,9,7,0,11,6,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step127512 : Forces 14 118 13 [1,9,7,0,0,6,8,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127513 : Forces 14 118 13 [1,9,7,12,0,6,8,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step127514 : Forces 14 118 13 [1,9,7,0,12,6,8,11,0,4,0,3,2] [] Required := by
  refine priced 9999 [(617,p 0xd9ab51b292814938a49878c41852082902),(247,p 0x6cd5a8a94940949c68a41842082102),(494,p 0xd9ab5152928162106)] ?_
  decide +kernel

theorem step127515 : Forces 14 118 13 [1,9,7,0,0,6,8,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127516 : Forces 14 118 13 [1,9,7,0,0,6,8,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79173 : Forces 14 118 12 [1,9,7,0,0,6,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127513⟩, step127514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127515⟩, True.intro⟩, step127516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79174 : Forces 14 118 12 [1,9,7,0,0,6,8,0,11,4,0,3,2] [] Required := by
  refine priced 4999 [(86,p 0x366ad435692e520e29062678c41852082902),(259,p 0x366ad435692e520e25062278c41852082902),(172,p 0x366ad435692a520e25061e68a41842082102)] ?_
  decide +kernel

theorem step79175 : Forces 14 118 12 [1,9,7,0,0,6,8,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41084 : Forces 14 118 11 [1,9,7,0,0,6,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79171⟩, step79172⟩, True.intro⟩, True.intro⟩, step79173⟩, step79174⟩, True.intro⟩, step79175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21986 : Forces 14 118 10 [1,9,7,0,0,6,8,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41084
  decide +kernel

theorem step21987 : Forces 14 118 10 [1,0,7,9,0,6,8,0,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step21988 : Forces 14 118 10 [1,0,7,0,9,6,8,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21989 : Forces 14 118 10 [1,0,7,0,0,6,8,9,0,4,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21990 : Forces 14 118 10 [1,0,7,0,0,6,8,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21991 : Forces 14 118 10 [1,0,7,0,0,6,8,0,0,4,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step11818 : Forces 14 118 9 [1,0,7,0,0,6,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21986⟩, True.intro⟩, step21987⟩, step21988⟩, True.intro⟩, True.intro⟩, step21989⟩, step21990⟩, True.intro⟩, step21991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21992 : Forces 14 118 10 [1,0,7,0,0,6,0,8,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79176 : Forces 14 118 12 [1,9,7,0,0,6,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79177 : Forces 14 118 12 [1,9,7,11,0,6,0,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step79178 : Forces 14 118 12 [1,9,7,0,11,6,0,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step79179 : Forces 14 118 12 [1,9,7,0,0,6,11,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step79180 : Forces 14 118 12 [1,9,7,0,0,6,0,8,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41528e62278c41852082902)] ?_
  decide +kernel

theorem step79181 : Forces 14 118 12 [1,9,7,0,0,6,0,8,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41085 : Forces 14 118 11 [1,9,7,0,0,6,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79177⟩, step79178⟩, True.intro⟩, step79179⟩, True.intro⟩, step79180⟩, True.intro⟩, step79181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21993 : Forces 14 118 10 [1,9,7,0,0,6,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41085
  decide +kernel

theorem step21994 : Forces 14 118 10 [1,0,7,9,0,6,0,8,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step21995 : Forces 14 118 10 [1,0,7,0,9,6,0,8,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step21996 : Forces 14 118 10 [1,0,7,0,0,6,9,8,0,4,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21997 : Forces 14 118 10 [1,0,7,0,0,6,0,8,9,4,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21998 : Forces 14 118 10 [1,0,7,0,0,6,0,8,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f1883162882),(2,p 0x1529282641cc3cd1083122082),(2,p 0x4c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11819 : Forces 14 118 9 [1,0,7,0,0,6,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21993⟩, True.intro⟩, step21994⟩, step21995⟩, True.intro⟩, step21996⟩, True.intro⟩, step21997⟩, True.intro⟩, step21998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11820 : Forces 14 118 9 [1,0,7,0,0,6,0,0,8,4,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step11821 : Forces 14 118 9 [1,0,7,0,0,6,0,0,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4968 : Forces 14 118 8 [1,0,7,0,0,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11815⟩, True.intro⟩, step11816⟩, step11817⟩, True.intro⟩, step11818⟩, step11819⟩, step11820⟩, True.intro⟩, step11821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4969 : Forces 14 118 8 [1,0,0,7,0,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(208,p 0x1b356a36daa51cc44829069a3082),(209,p 0x1b356a36aaa49cc4472906962882),(208,p 0x1b356a36aa649cc3c72906922082),(625,p 0x1b356a2aaa641cc3c62904922082)] ?_
  decide +kernel

theorem step4970 : Forces 14 118 8 [1,0,0,0,7,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x1b356a36daa51cc24e51e79a3082),(1,p 0x1b356a36aaa49cc20e51e6962882),(2,p 0x1b356a2aaa241cc1ce51a48e1882),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step11822 : Forces 14 118 9 [1,0,0,0,0,6,7,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94838941889e6962882),(2,p 0x1b356a2aa92838841879a4922082),(2,p 0x1ab5934c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41086 : Forces 14 118 11 [1,8,0,0,0,6,7,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step79182 : Forces 14 118 12 [1,8,10,0,0,6,7,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step79183 : Forces 14 118 12 [1,8,10,11,0,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 303 [(1,p 0x366ad46d5290714831120a40e51862883142),(14,p 0x366ad46d529071483111ca40c51852882942),(4,p 0xd9ab51b54941c420c3c62902946),(18,p 0x6cd5a8aaa4a0e21061e3148),(4,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step79184 : Forces 14 118 12 [1,8,10,0,11,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366ad46d5290714830841478c41852082902),(513,p 0x6cd5a8aa6420e2106162106)] ?_
  decide +kernel

theorem step79185 : Forces 14 118 12 [1,8,10,0,0,6,7,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step79186 : Forces 14 118 12 [1,8,10,0,0,6,7,0,11,4,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad435692a520e29062278c41852082902),(277,p 0x366ad435692a520e29062268a41842082102),(278,p 0x366ad435692a4a0e21061e68a41842082102)] ?_
  decide +kernel

theorem step79187 : Forces 14 118 12 [1,8,10,0,0,6,7,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step41087 : Forces 14 118 11 [1,8,10,0,0,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79183⟩, step79184⟩, True.intro⟩, True.intro⟩, step79185⟩, step79186⟩, True.intro⟩, step79187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41088 : Forces 14 118 11 [1,8,0,10,0,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e25062239482c418820c2),(222,p 0x6cd5a8aaa4a0e21061e314824418820c2),(444,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step41089 : Forces 14 118 11 [1,8,0,0,10,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(725,p 0x6cd5a8daa520e290610828f34518828c2),(289,p 0x366ad4555210710830d24318818c2),(290,p 0x366ad4553210710830b24318818c2),(145,p 0x842018c6)] ?_
  decide +kernel

theorem step41090 : Forces 14 118 11 [1,8,0,0,0,6,7,10,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step41091 : Forces 14 118 11 [1,8,0,0,0,6,7,0,10,4,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step41092 : Forces 14 118 11 [1,8,0,0,0,6,7,0,0,4,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step21999 : Forces 14 118 10 [1,8,0,0,0,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41087⟩, step41088⟩, step41089⟩, True.intro⟩, True.intro⟩, step41090⟩, step41091⟩, True.intro⟩, step41092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11823 : Forces 14 118 9 [1,8,0,0,0,6,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21999
  decide +kernel

theorem step11824 : Forces 14 118 9 [1,0,8,0,0,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f1883162882),(333,p 0xd9ab51554941c420c3cb1083122082),(333,p 0xd9ab5154c841c420c3cb10830e1882)] ?_
  decide +kernel

theorem step11825 : Forces 14 118 9 [1,0,0,8,0,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c4a0c4472906962882),(1,p 0xd9ab51554941c420c3c62904922082)] ?_
  decide +kernel

theorem step11826 : Forces 14 118 9 [1,0,0,0,8,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 9997 [(294,p 0xd9ab51b6ca41c520c29052279a3082),(392,p 0xd9ab51b54a41c4a0c21051e6962882),(392,p 0x6cd5a8aa6420e21061648e1882),(98,p 0x366ad455121071238e1882),(393,p 0x38a1082)] ?_
  decide +kernel

theorem step11827 : Forces 14 118 9 [1,0,0,0,0,6,7,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11828 : Forces 14 118 9 [1,0,0,0,0,6,7,0,8,4,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11829 : Forces 14 118 9 [1,0,0,0,0,6,7,0,0,4,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step4971 : Forces 14 118 8 [1,0,0,0,0,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11823⟩, step11824⟩, step11825⟩, step11826⟩, True.intro⟩, True.intro⟩, step11827⟩, step11828⟩, True.intro⟩, step11829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11830 : Forces 14 118 9 [1,0,0,0,0,6,0,7,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939889e6962882),(2,p 0x1b356a2a52504c839879a4922082),(2,p 0x356b264a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41093 : Forces 14 118 11 [1,8,0,0,0,6,0,7,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step79188 : Forces 14 118 12 [1,8,10,0,0,6,0,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79189 : Forces 14 118 12 [1,8,10,11,0,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127517 : Forces 14 118 13 [1,8,10,0,11,6,0,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127518 : Forces 14 118 13 [1,8,10,12,11,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step127519 : Forces 14 118 13 [1,8,10,0,11,6,12,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step127520 : Forces 14 118 13 [1,8,10,0,11,6,0,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step127521 : Forces 14 118 13 [1,8,10,0,11,6,0,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79190 : Forces 14 118 12 [1,8,10,0,11,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127518⟩, True.intro⟩, True.intro⟩, step127519⟩, True.intro⟩, step127520⟩, True.intro⟩, step127521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79191 : Forces 14 118 12 [1,8,10,0,0,6,11,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step79192 : Forces 14 118 12 [1,8,10,0,0,6,0,7,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step79193 : Forces 14 118 12 [1,8,10,0,0,6,0,7,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step41094 : Forces 14 118 11 [1,8,10,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79189⟩, step79190⟩, True.intro⟩, step79191⟩, True.intro⟩, step79192⟩, True.intro⟩, step79193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41095 : Forces 14 118 11 [1,8,0,10,0,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step41096 : Forces 14 118 11 [1,8,0,0,10,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8d9a941528e612729134618830c2),(151,p 0x6cd5a8a94941320e610728d2c418820c2),(51,p 0x6cd5a8a94941120e60e728d2c418820c2),(555,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step41097 : Forces 14 118 11 [1,8,0,0,0,6,10,7,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step41098 : Forces 14 118 11 [1,8,0,0,0,6,0,7,10,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x6cd5a86ad235682a51cc4cf34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step41099 : Forces 14 118 11 [1,8,0,0,0,6,0,7,0,4,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step22000 : Forces 14 118 10 [1,8,0,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41094⟩, step41095⟩, step41096⟩, True.intro⟩, step41097⟩, True.intro⟩, step41098⟩, True.intro⟩, step41099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11831 : Forces 14 118 9 [1,8,0,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step22000
  decide +kernel

theorem step22001 : Forces 14 118 10 [1,0,8,0,0,6,0,7,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79194 : Forces 14 118 12 [1,9,8,0,0,6,0,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79195 : Forces 14 118 12 [1,9,8,11,0,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step79196 : Forces 14 118 12 [1,9,8,0,11,6,0,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step79197 : Forces 14 118 12 [1,9,8,0,0,6,11,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step79198 : Forces 14 118 12 [1,9,8,0,0,6,0,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step79199 : Forces 14 118 12 [1,9,8,0,0,6,0,7,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41100 : Forces 14 118 11 [1,9,8,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79195⟩, step79196⟩, True.intro⟩, step79197⟩, True.intro⟩, step79198⟩, True.intro⟩, step79199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22002 : Forces 14 118 10 [1,9,8,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41100
  decide +kernel

theorem step22003 : Forces 14 118 10 [1,0,8,9,0,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step22004 : Forces 14 118 10 [1,0,8,0,9,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step22005 : Forces 14 118 10 [1,0,8,0,0,6,9,7,0,4,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step22006 : Forces 14 118 10 [1,0,8,0,0,6,0,7,9,4,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step22007 : Forces 14 118 10 [1,0,8,0,0,6,0,7,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f1883162882),(2,p 0x1529282641cc3cd1083122082),(2,p 0x4c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11832 : Forces 14 118 9 [1,0,8,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step22001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step22002⟩, True.intro⟩, step22003⟩, step22004⟩, True.intro⟩, step22005⟩, True.intro⟩, step22006⟩, True.intro⟩, step22007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11833 : Forces 14 118 9 [1,0,0,8,0,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab51b35282a51cc4c829069a3082),(28,p 0xd9ab51b35282a49cc4482906962882),(14,p 0xd9ab51b35282649cc3c62906922082),(111,p 0xd9ab51529282641cc3c62905922082),(681,p 0xd9ab51529282641cc3c62904922082),(14,p 0xd9ab51529282641cc3462904922082),(111,p 0xd9ab51529282241cc3462904922082)] ?_
  decide +kernel

theorem step11834 : Forces 14 118 9 [1,0,0,0,8,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11835 : Forces 14 118 9 [1,0,0,0,0,6,8,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11836 : Forces 14 118 9 [1,0,0,0,0,6,0,7,8,4,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11837 : Forces 14 118 9 [1,0,0,0,0,6,0,7,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x365a5054939889e6962882),(2,p 0x2a52504c839879a4922082),(2,p 0x264a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4972 : Forces 14 118 8 [1,0,0,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11831⟩, step11832⟩, step11833⟩, step11834⟩, True.intro⟩, step11835⟩, True.intro⟩, step11836⟩, True.intro⟩, step11837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4973 : Forces 14 118 8 [1,0,0,0,0,6,0,0,7,4,0,3,2] [] Required := by
  refine priced 10006 [(354,p 0x1b356a1ab49b54a39899e69a3082),(303,p 0x1b356a1ab49754939889e6962882),(101,p 0x1b356a1ab49554939879a5922082),(101,p 0x1b356a1ab4954c839879a5922082),(101,p 0x1b356a1ab4954c839879a4922082),(707,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4974 : Forces 14 118 8 [1,0,0,0,0,6,0,0,0,4,7,3,2] [] Required := by
  refine priced 58 [(4,p 0x6d754939889e6962882),(2,p 0x5554c839879a4922082),(2,p 0x4d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4975 : Forces 14 118 8 [1,0,0,0,0,0,6,0,0,4,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d729072689e6962882),(2,p 0x366ad455525072279a4922082),(2,p 0x6ad64d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
