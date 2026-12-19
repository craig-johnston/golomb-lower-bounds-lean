import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10588 : Forces 14 118 9 [1,0,4,0,6,0,0,0,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f1883162882),(2,p 0x1b356a2aaa688e628d1083122082),(2,p 0xd5ac9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10589 : Forces 14 118 9 [1,8,4,0,6,0,0,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab5155513c731458a41842082102),(3333,p 0x2689e318c)] ?_
  decide +kernel

theorem step10590 : Forces 14 118 9 [1,0,4,8,6,0,0,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398818c3162882),(2,p 0x6cd5a8aaa9a2398a18c4122082),(2,p 0x6ad64d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19922 : Forces 14 118 10 [1,0,4,0,6,8,0,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19923 : Forces 14 118 10 [1,9,4,0,6,8,0,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step19924 : Forces 14 118 10 [1,0,4,9,6,8,0,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46d754939841ca1ce4162882),(2,p 0x1b356a2aaa641cc1ce5122082),(2,p 0x1ab5934d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19925 : Forces 14 118 10 [1,0,4,0,6,8,9,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(147,p 0x6cd5a8db2520e290612828f1c831a3082),(441,p 0x6cd5a8dae520e290612828f1c831a3082),(588,p 0x366ad4553210710830b10830e1882),(442,p 0x16b59321080e1882)] ?_
  decide +kernel

theorem step37168 : Forces 14 118 11 [1,0,4,0,6,8,0,9,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37169 : Forces 14 118 11 [1,10,4,0,6,8,0,9,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step37170 : Forces 14 118 11 [1,0,4,10,6,8,0,9,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step37171 : Forces 14 118 11 [1,0,4,0,6,8,10,9,0,7,0,3,2] [] Required := by
  refine priced 9999 [(141,p 0x366ad46cd4a0524e29261492911c831a3082),(704,p 0x1b356a2e5250252712930d1883122082),(563,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37172 : Forces 14 118 11 [1,0,4,0,6,8,0,9,10,7,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37173 : Forces 14 118 11 [1,0,4,0,6,8,0,9,0,7,10,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e612728f1c831a3082),(31,p 0xd96941528e612728f1c831a3082),(427,p 0xd94941524e610728d1883162882),(183,p 0xc94941324e610728d1883162882),(183,p 0xa94941320e610728b1483122082),(122,p 0xa94941320e60e728b1483122082),(609,p 0x5494a088e730910830e1882),(61,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step19926 : Forces 14 118 10 [1,0,4,0,6,8,0,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37169⟩, True.intro⟩, step37170⟩, True.intro⟩, True.intro⟩, step37171⟩, True.intro⟩, step37172⟩, True.intro⟩, step37173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19927 : Forces 14 118 10 [1,0,4,0,6,8,0,0,9,7,0,3,2] [] Required := by
  refine priced 9996 [(156,p 0x6cd5a86ad26d528e614728f1c831a3082),(781,p 0x6cd5a86ad255524e610728d1883162882),(157,p 0x6ad64cf1ce60e1882),(156,p 0x62d644f1ce60e1882),(156,p 0x18b5911ce70e1882)] ?_
  decide +kernel

theorem step19928 : Forces 14 118 10 [1,0,4,0,6,8,0,0,0,7,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step10591 : Forces 14 118 9 [1,0,4,0,6,8,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step19922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19923⟩, True.intro⟩, step19924⟩, True.intro⟩, True.intro⟩, step19925⟩, step19926⟩, step19927⟩, True.intro⟩, step19928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19929 : Forces 14 118 10 [1,0,4,0,6,0,8,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70110 : Forces 14 118 12 [1,9,4,0,6,0,8,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step70111 : Forces 14 118 12 [1,9,4,11,6,0,8,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step116569 : Forces 14 118 13 [1,9,4,0,6,11,8,0,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116570 : Forces 14 118 13 [1,9,4,12,6,11,8,0,0,7,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step178220 : Forces 14 118 16 [1,9,4,0,6,11,8,12,0,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178221 : Forces 14 118 16 [1,9,4,15,6,11,8,12,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step183654 : Forces 14 118 17 [1,9,4,0,6,11,8,12,15,7,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183655 : Forces 14 118 17 [1,9,4,16,6,11,8,12,15,7,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step183656 : Forces 14 118 17 [1,9,4,0,6,11,8,12,15,7,16,3,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step178222 : Forces 14 118 16 [1,9,4,0,6,11,8,12,15,7,0,3,2] [] Required := by
  refine splitGap ?_ step183654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178223 : Forces 14 118 16 [1,9,4,0,6,11,8,12,0,7,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169200 : Forces 14 118 15 [1,9,4,0,6,11,8,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step178220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178222⟩, True.intro⟩, step178223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151912 : Forces 14 118 14 [1,9,4,0,6,11,8,12,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169200
  decide +kernel

theorem step116571 : Forces 14 118 13 [1,9,4,0,6,11,8,12,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151912
  decide +kernel

theorem step116572 : Forces 14 118 13 [1,9,4,0,6,11,8,0,12,7,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step116573 : Forces 14 118 13 [1,9,4,0,6,11,8,0,0,7,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70112 : Forces 14 118 12 [1,9,4,0,6,11,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116571⟩, step116572⟩, True.intro⟩, step116573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116574 : Forces 14 118 13 [1,9,4,0,6,0,8,11,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116575 : Forces 14 118 13 [1,9,4,12,6,0,8,11,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step178224 : Forces 14 118 16 [1,9,4,0,6,12,8,11,0,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178225 : Forces 14 118 16 [1,9,4,15,6,12,8,11,0,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step178226 : Forces 14 118 16 [1,9,4,0,6,12,8,11,15,7,0,3,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step178227 : Forces 14 118 16 [1,9,4,0,6,12,8,11,0,7,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step169201 : Forces 14 118 15 [1,9,4,0,6,12,8,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step178224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178226⟩, True.intro⟩, step178227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151913 : Forces 14 118 14 [1,9,4,0,6,12,8,11,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169201
  decide +kernel

theorem step116576 : Forces 14 118 13 [1,9,4,0,6,12,8,11,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151913
  decide +kernel

theorem step116577 : Forces 14 118 13 [1,9,4,0,6,0,8,11,12,7,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116578 : Forces 14 118 13 [1,9,4,0,6,0,8,11,0,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step70113 : Forces 14 118 12 [1,9,4,0,6,0,8,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116575⟩, True.intro⟩, step116576⟩, True.intro⟩, True.intro⟩, step116577⟩, True.intro⟩, step116578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70114 : Forces 14 118 12 [1,9,4,0,6,0,8,0,11,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e44831468c41852082902),(1,p 0x16b588420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step70115 : Forces 14 118 12 [1,9,4,0,6,0,8,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37174 : Forces 14 118 11 [1,9,4,0,6,0,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step70110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70111⟩, True.intro⟩, step70112⟩, True.intro⟩, step70113⟩, step70114⟩, True.intro⟩, step70115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19930 : Forces 14 118 10 [1,9,4,0,6,0,8,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37174
  decide +kernel

theorem step19931 : Forces 14 118 10 [1,0,4,9,6,0,8,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37175 : Forces 14 118 11 [1,0,4,0,6,9,8,0,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f1883162882),(2,p 0x366ad4555250710830d1083122082),(2,p 0xd5ac9a6420e10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37176 : Forces 14 118 11 [1,10,4,0,6,9,8,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37177 : Forces 14 118 11 [1,0,4,10,6,9,8,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c2105162882),(2,p 0x6cd5a8aaa4a0e2106122082),(2,p 0x6ad64d321070e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37178 : Forces 14 118 11 [1,0,4,0,6,9,8,10,0,7,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37179 : Forces 14 118 11 [1,0,4,0,6,9,8,0,10,7,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step37180 : Forces 14 118 11 [1,0,4,0,6,9,8,0,0,7,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step19932 : Forces 14 118 10 [1,0,4,0,6,9,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37176⟩, True.intro⟩, step37177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37178⟩, step37179⟩, True.intro⟩, step37180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37181 : Forces 14 118 11 [1,0,4,0,6,0,8,9,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f1883162882),(2,p 0x6cd5a8a94940949c88e628d1083122082),(2,p 0x1ab59325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116579 : Forces 14 118 13 [1,10,4,0,6,0,8,9,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116580 : Forces 14 118 13 [1,10,4,12,6,0,8,9,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step151914 : Forces 14 118 14 [1,10,4,0,6,12,8,9,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151915 : Forces 14 118 14 [1,10,4,13,6,12,8,9,0,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step151916 : Forces 14 118 14 [1,10,4,0,6,12,8,9,13,7,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step151917 : Forces 14 118 14 [1,10,4,0,6,12,8,9,0,7,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step116581 : Forces 14 118 13 [1,10,4,0,6,12,8,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151916⟩, True.intro⟩, step151917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116582 : Forces 14 118 13 [1,10,4,0,6,0,8,9,12,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116583 : Forces 14 118 13 [1,10,4,0,6,0,8,9,0,7,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70116 : Forces 14 118 12 [1,10,4,0,6,0,8,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116580⟩, True.intro⟩, step116581⟩, True.intro⟩, True.intro⟩, step116582⟩, True.intro⟩, step116583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37182 : Forces 14 118 11 [1,10,4,0,6,0,8,9,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70116
  decide +kernel

theorem step37183 : Forces 14 118 11 [1,0,4,10,6,0,8,9,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398818c3162882),(2,p 0x1b356a2a5250252722398a18c4122082),(2,p 0xd5ac992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37184 : Forces 14 118 11 [1,0,4,0,6,10,8,9,0,7,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37185 : Forces 14 118 11 [1,0,4,0,6,0,8,9,10,7,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step37186 : Forces 14 118 11 [1,0,4,0,6,0,8,9,0,7,10,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step19933 : Forces 14 118 10 [1,0,4,0,6,0,8,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37182⟩, True.intro⟩, step37183⟩, True.intro⟩, step37184⟩, True.intro⟩, True.intro⟩, step37185⟩, True.intro⟩, step37186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19934 : Forces 14 118 10 [1,0,4,0,6,0,8,0,9,7,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step19935 : Forces 14 118 10 [1,0,4,0,6,0,8,0,0,7,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6ca41ca92628f1c831a3082),(31,p 0x1b5ca41ca92628f1c831a3082),(427,p 0x1b54a41c990628d1883162882),(183,p 0x1954941c990628d1883162882),(183,p 0x1554941c890628b1483122082),(122,p 0x1554941c88e628b1483122082),(609,p 0x154c841c78c628910830e1882),(61,p 0x26421018c60e1882)] ?_
  decide +kernel

theorem step10592 : Forces 14 118 9 [1,0,4,0,6,0,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step19929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19930⟩, True.intro⟩, step19931⟩, True.intro⟩, step19932⟩, True.intro⟩, step19933⟩, step19934⟩, True.intro⟩, step19935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19936 : Forces 14 118 10 [1,0,4,0,6,0,0,8,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70117 : Forces 14 118 12 [1,9,4,0,6,0,0,8,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step70118 : Forces 14 118 12 [1,9,4,11,6,0,0,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step116584 : Forces 14 118 13 [1,9,4,0,6,11,0,8,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116585 : Forces 14 118 13 [1,9,4,12,6,11,0,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178228 : Forces 14 118 16 [1,9,4,0,6,11,12,8,0,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178229 : Forces 14 118 16 [1,9,4,15,6,11,12,8,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step178230 : Forces 14 118 16 [1,9,4,0,6,11,12,8,15,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step178231 : Forces 14 118 16 [1,9,4,0,6,11,12,8,0,7,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169202 : Forces 14 118 15 [1,9,4,0,6,11,12,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step178228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178230⟩, True.intro⟩, step178231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151918 : Forces 14 118 14 [1,9,4,0,6,11,12,8,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169202
  decide +kernel

theorem step116586 : Forces 14 118 13 [1,9,4,0,6,11,12,8,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151918
  decide +kernel

theorem step116587 : Forces 14 118 13 [1,9,4,0,6,11,0,8,12,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step116588 : Forces 14 118 13 [1,9,4,0,6,11,0,8,0,7,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70119 : Forces 14 118 12 [1,9,4,0,6,11,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116585⟩, True.intro⟩, True.intro⟩, step116586⟩, True.intro⟩, step116587⟩, True.intro⟩, step116588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116589 : Forces 14 118 13 [1,9,4,0,6,0,11,8,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116590 : Forces 14 118 13 [1,9,4,12,6,0,11,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step178232 : Forces 14 118 16 [1,9,4,0,6,12,11,8,0,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178233 : Forces 14 118 16 [1,9,4,15,6,12,11,8,0,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step178234 : Forces 14 118 16 [1,9,4,0,6,12,11,8,15,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step178235 : Forces 14 118 16 [1,9,4,0,6,12,11,8,0,7,15,3,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step169203 : Forces 14 118 15 [1,9,4,0,6,12,11,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step178232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178234⟩, True.intro⟩, step178235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151919 : Forces 14 118 14 [1,9,4,0,6,12,11,8,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169203
  decide +kernel

theorem step116591 : Forces 14 118 13 [1,9,4,0,6,12,11,8,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151919
  decide +kernel

theorem step116592 : Forces 14 118 13 [1,9,4,0,6,0,11,8,12,7,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116593 : Forces 14 118 13 [1,9,4,0,6,0,11,8,0,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step70120 : Forces 14 118 12 [1,9,4,0,6,0,11,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116590⟩, True.intro⟩, step116591⟩, True.intro⟩, True.intro⟩, step116592⟩, True.intro⟩, step116593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70121 : Forces 14 118 12 [1,9,4,0,6,0,0,8,11,7,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step70122 : Forces 14 118 12 [1,9,4,0,6,0,0,8,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37187 : Forces 14 118 11 [1,9,4,0,6,0,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step70117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70118⟩, True.intro⟩, step70119⟩, step70120⟩, True.intro⟩, step70121⟩, True.intro⟩, step70122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19937 : Forces 14 118 10 [1,9,4,0,6,0,0,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37187
  decide +kernel

theorem step19938 : Forces 14 118 10 [1,0,4,9,6,0,0,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37188 : Forces 14 118 11 [1,0,4,0,6,9,0,8,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37189 : Forces 14 118 11 [1,10,4,0,6,9,0,8,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37190 : Forces 14 118 11 [1,0,4,10,6,9,0,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37191 : Forces 14 118 11 [1,0,4,0,6,9,10,8,0,7,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37192 : Forces 14 118 11 [1,0,4,0,6,9,0,8,10,7,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37193 : Forces 14 118 11 [1,0,4,0,6,9,0,8,0,7,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step19939 : Forces 14 118 10 [1,0,4,0,6,9,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37189⟩, True.intro⟩, step37190⟩, True.intro⟩, True.intro⟩, step37191⟩, True.intro⟩, step37192⟩, True.intro⟩, step37193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37194 : Forces 14 118 11 [1,0,4,0,6,0,9,8,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f1883162882),(2,p 0x6cd5a8a94940949c88e628d1083122082),(2,p 0x1ab59325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116594 : Forces 14 118 13 [1,10,4,0,6,0,9,8,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116595 : Forces 14 118 13 [1,10,4,12,6,0,9,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step151920 : Forces 14 118 14 [1,10,4,0,6,12,9,8,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151921 : Forces 14 118 14 [1,10,4,13,6,12,9,8,0,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step151922 : Forces 14 118 14 [1,10,4,0,6,12,9,8,13,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step151923 : Forces 14 118 14 [1,10,4,0,6,12,9,8,0,7,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step116596 : Forces 14 118 13 [1,10,4,0,6,12,9,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151922⟩, True.intro⟩, step151923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116597 : Forces 14 118 13 [1,10,4,0,6,0,9,8,12,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116598 : Forces 14 118 13 [1,10,4,0,6,0,9,8,0,7,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70123 : Forces 14 118 12 [1,10,4,0,6,0,9,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116595⟩, True.intro⟩, step116596⟩, True.intro⟩, True.intro⟩, step116597⟩, True.intro⟩, step116598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37195 : Forces 14 118 11 [1,10,4,0,6,0,9,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70123
  decide +kernel

theorem step37196 : Forces 14 118 11 [1,0,4,10,6,0,9,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398818c3162882),(2,p 0x1b356a2a5250252722398a18c4122082),(2,p 0xd5ac992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37197 : Forces 14 118 11 [1,0,4,0,6,10,9,8,0,7,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37198 : Forces 14 118 11 [1,0,4,0,6,0,9,8,10,7,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step37199 : Forces 14 118 11 [1,0,4,0,6,0,9,8,0,7,10,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step19940 : Forces 14 118 10 [1,0,4,0,6,0,9,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37195⟩, True.intro⟩, step37196⟩, True.intro⟩, step37197⟩, True.intro⟩, True.intro⟩, step37198⟩, True.intro⟩, step37199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19941 : Forces 14 118 10 [1,0,4,0,6,0,0,8,9,7,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step19942 : Forces 14 118 10 [1,0,4,0,6,0,0,8,0,7,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aa92628f1c831a3082),(31,p 0x1b2d282aa92628f1c831a3082),(427,p 0x1b29282a990628d1883162882),(183,p 0x19292826990628d1883162882),(183,p 0x15292826890628b1483122082),(122,p 0x1529282688e628b1483122082),(609,p 0x1525282278c628910830e1882),(61,p 0x12948f18c60e1882)] ?_
  decide +kernel

theorem step10593 : Forces 14 118 9 [1,0,4,0,6,0,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step19936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19937⟩, True.intro⟩, step19938⟩, True.intro⟩, step19939⟩, step19940⟩, True.intro⟩, step19941⟩, True.intro⟩, step19942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10594 : Forces 14 118 9 [1,0,4,0,6,0,0,0,8,7,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step10595 : Forces 14 118 9 [1,0,4,0,6,0,0,0,0,7,8,3,2] [] Required := by
  refine priced 10002 [(30,p 0x36daaa92628f1c831a3082),(31,p 0x36baaa92628f1c831a3082),(427,p 0x36aaa990628d1883162882),(183,p 0x32aa6990628d1883162882),(183,p 0x2aaa6890628b1483122082),(122,p 0x2aaa688e628b1483122082),(609,p 0x2a9a278c628910830e1882),(61,p 0x1344f18c60e1882)] ?_
  decide +kernel

theorem step4552 : Forces 14 118 8 [1,0,4,0,6,0,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step10588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10589⟩, True.intro⟩, step10590⟩, True.intro⟩, step10591⟩, step10592⟩, step10593⟩, step10594⟩, True.intro⟩, step10595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4553 : Forces 14 118 8 [1,0,4,0,6,0,0,0,0,0,7,3,2] [] Required := by
  refine priced 9998 [(79,p 0xdb6daa990628d1883162882),(635,p 0xdb6aa6990628d1883162882),(238,p 0xdaa9a688e628b14830e1882),(318,p 0xdaa9a678c628b14830e1882),(79,p 0xaa69a278c628b10830e1882),(397,p 0x2a9a689e318a10840e1882),(79,p 0x4d11ce70a1082)] ?_
  decide +kernel

theorem step4554 : Forces 14 118 8 [1,0,4,0,0,6,0,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f1883162882),(2,p 0x36daaaa641cc3cd1083122082),(2,p 0xdaa9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19943 : Forces 14 118 10 [1,7,4,0,0,6,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e62278c41852082902),(2,p 0x1b6d555320e61e68841842082102),(2,p 0x1b5534d11ce61a2108)] ?_
  decide +kernel

theorem step19944 : Forces 14 118 10 [1,7,4,9,0,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(30,p 0xdb6db6a9473131ca40e51862883142),(31,p 0xdb6daea9473131ca40e51862883142),(427,p 0xdb6daaa92731118a40c51852882942),(183,p 0xdb6caa992731118a40c51852882942),(183,p 0x36daaaa641cc4452902946),(122,p 0x36daaaa641cc3c52902946),(365,p 0x6d7553447398314a),(244,p 0x6d5553447398314a),(61,p 0x55344739c294a)] ?_
  decide +kernel

theorem step19945 : Forces 14 118 10 [1,7,4,0,9,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0xdb6daa992730839478c41862083102),(278,p 0xdb6daa990730839478c41862083102),(277,p 0xdb6aaa990730839468c41852082902),(3334,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step19946 : Forces 14 118 10 [1,7,4,0,0,6,9,0,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b5554c841c6922106),(1,p 0x6d54c84206922106),(2,p 0x5d54c84205922106),(2,p 0x154c8420294a)] ?_
  decide +kernel

theorem step37200 : Forces 14 118 11 [1,7,4,0,0,6,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step37201 : Forces 14 118 11 [1,7,4,10,0,6,0,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(30,p 0x6db6cd4a0a9473131ca40e51862883142),(31,p 0x6db6cb4a0a9473131ca40e51862883142),(427,p 0x6db6ca4a0a92731118a40c51852882942),(183,p 0x6db64a4a0992731118a40c51852882942),(183,p 0x1b6d529282641cc4452902946),(122,p 0x1b6d529282641cc3c52902946),(365,p 0x36baa4a50447398314a),(244,p 0x36aaa4a50447398314a),(61,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step37202 : Forces 14 118 11 [1,7,4,0,10,6,0,9,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db5ca4a0990730839468c41852082902),(3,p 0x175494a439ce)] ?_
  decide +kernel

theorem step37203 : Forces 14 118 11 [1,7,4,0,0,6,10,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1b55525281a48841842082102),(1666,p 0x1b5494a46922106),(3334,p 0x5494a4294a),(1666,p 0x5294)] ?_
  decide +kernel

theorem step37204 : Forces 14 118 11 [1,7,4,0,0,6,0,9,10,0,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x36a94a4911ce61a58841842082102),(2222,p 0xdaa52923c73986922106),(2223,p 0x14a50739c294a),(1111,p 0x5294)] ?_
  decide +kernel

theorem step151924 : Forces 14 118 14 [1,7,4,0,0,6,0,9,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step151925 : Forces 14 118 14 [1,7,4,13,0,6,0,9,0,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282241cc3c62902946),(1,p 0x6cb5a8a92941120e61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step151926 : Forces 14 118 14 [1,7,4,0,13,6,0,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x366ad454a4a0890730739468a41842082102),(1428,p 0x16b5894a439ce),(1429,p 0x94a439ce)] ?_
  decide +kernel

theorem step151927 : Forces 14 118 14 [1,7,4,0,0,6,13,9,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58a41842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step169204 : Forces 14 118 15 [1,7,4,0,0,6,0,9,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step169205 : Forces 14 118 15 [1,7,4,14,0,6,0,9,13,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51120e61a2948),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step178236 : Forces 14 118 16 [1,7,4,0,14,6,0,9,13,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178237 : Forces 14 118 16 [1,7,4,15,14,6,0,9,13,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad44c839839ca)] ?_
  decide +kernel

theorem step183657 : Forces 14 118 17 [1,7,4,0,14,6,15,9,13,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183658 : Forces 14 118 17 [1,7,4,16,14,6,15,9,13,10,0,3,2] [] Required := by
  refine collision 1 6 6 10 47 ?_
  decide +kernel

theorem step183659 : Forces 14 118 17 [1,7,4,0,14,6,15,9,13,10,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step178238 : Forces 14 118 16 [1,7,4,0,14,6,15,9,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step183657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178239 : Forces 14 118 16 [1,7,4,0,14,6,0,9,13,10,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169206 : Forces 14 118 15 [1,7,4,0,14,6,0,9,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step178236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178237⟩, True.intro⟩, True.intro⟩, step178238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169207 : Forces 14 118 15 [1,7,4,0,0,6,14,9,13,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step169208 : Forces 14 118 15 [1,7,4,0,0,6,0,9,13,10,14,3,2] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step151928 : Forces 14 118 14 [1,7,4,0,0,6,0,9,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step169204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169205⟩, step169206⟩, True.intro⟩, step169207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151929 : Forces 14 118 14 [1,7,4,0,0,6,0,9,0,10,13,3,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61e58841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step116599 : Forces 14 118 13 [1,7,4,0,0,6,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step151924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151925⟩, step151926⟩, True.intro⟩, step151927⟩, True.intro⟩, step151928⟩, True.intro⟩, step151929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70124 : Forces 14 118 12 [1,7,4,0,0,6,0,9,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step116599
  decide +kernel

theorem step37205 : Forces 14 118 11 [1,7,4,0,0,6,0,9,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step70124
  decide +kernel

theorem step37206 : Forces 14 118 11 [1,7,4,0,0,6,0,9,0,0,10,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a9294111ce61a58841842082102),(1904,p 0x2a99294111ce61a2108),(953,p 0x1525291a2108)] ?_
  decide +kernel

theorem step19947 : Forces 14 118 10 [1,7,4,0,0,6,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37201⟩, step37202⟩, True.intro⟩, step37203⟩, True.intro⟩, step37204⟩, step37205⟩, step37206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19948 : Forces 14 118 10 [1,7,4,0,0,6,0,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x36a94a4933c73986922106),(3334,p 0x14a5111ce7162108)] ?_
  decide +kernel

theorem step37207 : Forces 14 118 11 [1,7,4,0,0,6,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step37208 : Forces 14 118 11 [1,7,4,10,0,6,0,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(30,p 0x6cd5a8db6a9473131ca40e51862883142),(31,p 0x6cd5a8daea9473131ca40e51862883142),(427,p 0x6cd5a8daaa92731118a40c51852882942),(183,p 0x6cd5a8caa992731118a40c51852882942),(183,p 0x1b356a2aaa641cc4452902946),(122,p 0x1b356a2aaa641cc3c52902946),(365,p 0x365ad4553447398314a),(244,p 0x6ad6553447398314a),(61,p 0x1344739c294a)] ?_
  decide +kernel

theorem step37209 : Forces 14 118 11 [1,7,4,0,10,6,0,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daa990730739468c41852082902),(666,p 0x6cd5a8aa6890730739458841842082102),(2667,p 0x9a239ce)] ?_
  decide +kernel

theorem step37210 : Forces 14 118 11 [1,7,4,0,0,6,10,0,0,9,0,3,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51544841c6922106),(2,p 0x132108162108)] ?_
  decide +kernel

theorem step37211 : Forces 14 118 11 [1,7,4,0,0,6,0,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941120e61e68a41842082102),(834,p 0x6cd5a8a94941120e61a58841842082102),(2500,p 0x12948739c294a),(833,p 0x4a52)] ?_
  decide +kernel

theorem step37212 : Forces 14 118 11 [1,7,4,0,0,6,0,0,10,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad255324e61e68c41852082902),(834,p 0x1ab5933c73986922106),(833,p 0x44739c294a),(1667,p 0x2239ce)] ?_
  decide +kernel

theorem step37213 : Forces 14 118 11 [1,7,4,0,0,6,0,0,0,9,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x14a4933c73986922106)] ?_
  decide +kernel

theorem step19949 : Forces 14 118 10 [1,7,4,0,0,6,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37208⟩, step37209⟩, True.intro⟩, step37210⟩, step37211⟩, step37212⟩, True.intro⟩, step37213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19950 : Forces 14 118 10 [1,7,4,0,0,6,0,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step10596 : Forces 14 118 9 [1,7,4,0,0,6,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step19943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19944⟩, step19945⟩, True.intro⟩, step19946⟩, step19947⟩, step19948⟩, step19949⟩, step19950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4555 : Forces 14 118 8 [1,7,4,0,0,6,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step10596
  decide +kernel

theorem step4556 : Forces 14 118 8 [1,0,4,7,0,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(581,p 0x1b6db5d524e622394818a3162882),(466,p 0xdb6aaa990730f18a4122082),(348,p 0xdaaaa688e730d14a4122082),(117,p 0x36aa69a239cc18a50e1882)] ?_
  decide +kernel

end Pure14L118
