import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9904 : Forces 14 118 9 [1,0,7,0,5,0,0,3,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35947 : Forces 14 118 11 [1,8,7,0,5,0,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step35948 : Forces 14 118 11 [1,8,7,10,5,0,0,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step35949 : Forces 14 118 11 [1,8,7,0,5,10,0,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step68208 : Forces 14 118 12 [1,8,7,0,5,0,10,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step68209 : Forces 14 118 12 [1,8,7,11,5,0,10,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step68210 : Forces 14 118 12 [1,8,7,0,5,11,10,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step68211 : Forces 14 118 12 [1,8,7,0,5,0,10,3,11,0,0,4,2] [] Required := by
  refine priced 101 [(3,p 0x36d9aa48d520528e4c931478c41852082902),(7,p 0x36d96a48a520528e4c831468a41852082902),(5,p 0x3652943463142108),(1,p 0x17294a1a318a)] ?_
  decide +kernel

theorem step68212 : Forces 14 118 12 [1,8,7,0,5,0,10,3,0,11,0,4,2] [] Required := by
  refine priced 10003 [(227,p 0x366ad46cd4a0524e54931478c41852082902),(57,p 0x366ad46cc4a0524e4c831468a41852082902),(171,p 0x366ad45ca4a0524e4c831468a41852082902),(909,p 0x366ad454a4a04a4e44831458a41842082102)] ?_
  decide +kernel

theorem step68213 : Forces 14 118 12 [1,8,7,0,5,0,10,3,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step35950 : Forces 14 118 11 [1,8,7,0,5,0,10,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68209⟩, True.intro⟩, step68210⟩, True.intro⟩, True.intro⟩, step68211⟩, step68212⟩, step68213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35951 : Forces 14 118 11 [1,8,7,0,5,0,0,3,10,0,0,4,2] [] Required := by
  refine priced 10004 [(435,p 0x6db354918a4154c931478c41852082902),(435,p 0x6db314916a4154c931468c41852082902),(217,p 0x36529444d18c5162106),(217,p 0xd94a5113463142108)] ?_
  decide +kernel

theorem step68214 : Forces 14 118 12 [1,8,7,0,5,0,0,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step68215 : Forces 14 118 12 [1,8,7,11,5,0,0,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step68216 : Forces 14 118 12 [1,8,7,0,5,11,0,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step114648 : Forces 14 118 13 [1,8,7,0,5,0,11,3,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step114649 : Forces 14 118 13 [1,8,7,12,5,0,11,3,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step114650 : Forces 14 118 13 [1,8,7,0,5,12,11,3,0,10,0,4,2] [] Required := by
  refine priced 9998 [(333,p 0x1b356a366a50292714930949488c41862083102),(584,p 0x6cd5a8a94940949c68a41842082102),(416,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step114651 : Forces 14 118 13 [1,8,7,0,5,0,11,3,12,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step114652 : Forces 14 118 13 [1,8,7,0,5,0,11,3,0,10,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step68217 : Forces 14 118 12 [1,8,7,0,5,0,11,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step114648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114649⟩, True.intro⟩, step114650⟩, True.intro⟩, True.intro⟩, step114651⟩, True.intro⟩, step114652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68218 : Forces 14 118 12 [1,8,7,0,5,0,0,3,11,10,0,4,2] [] Required := by
  refine priced 10005 [(81,p 0x366ad435691ab41554931478c41862083102),(326,p 0x366ad435691ab41554931468c41852082902),(569,p 0x366ad4316916b4154c831468c41852082902),(162,p 0x22318c)] ?_
  decide +kernel

theorem step68219 : Forces 14 118 12 [1,8,7,0,5,0,0,3,0,10,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step35952 : Forces 14 118 11 [1,8,7,0,5,0,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68215⟩, True.intro⟩, step68216⟩, step68217⟩, True.intro⟩, step68218⟩, True.intro⟩, step68219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35953 : Forces 14 118 11 [1,8,7,0,5,0,0,3,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step19030 : Forces 14 118 10 [1,8,7,0,5,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35948⟩, True.intro⟩, step35949⟩, step35950⟩, True.intro⟩, step35951⟩, step35952⟩, step35953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9905 : Forces 14 118 9 [1,8,7,0,5,0,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step19030
  decide +kernel

theorem step9906 : Forces 14 118 9 [1,0,7,8,5,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step9907 : Forces 14 118 9 [1,0,7,0,5,8,0,3,0,0,0,4,2] [] Required := by
  refine priced 10003 [(247,p 0xdb6d9a941528e612729118831a3082),(247,p 0xdb6d9a941524e612729118831a3082),(123,p 0xdb6a94941320e610728d1483122082),(371,p 0xdb6a94941120e610728d14830e1882),(370,p 0x6d54c94a041ce10840e1882)] ?_
  decide +kernel

theorem step9908 : Forces 14 118 9 [1,0,7,0,5,0,8,3,0,0,0,4,2] [] Required := by
  refine priced 33 [(1,p 0xdb6d98940a49c992628f1883162882),(1,p 0xdb6b94940a49c990628d1483162882),(2,p 0xdb6a94940949c890628b1483122082),(1,p 0x1b55325281a318a10840e1882)] ?_
  decide +kernel

theorem step9909 : Forces 14 118 9 [1,0,7,0,5,0,0,3,8,0,0,4,2] [] Required := by
  refine priced 10003 [(345,p 0xdb66a9235482a992628f18831a3082),(345,p 0xdb66a9231482a992628d1883162882),(689,p 0x6d529492678c628b10830e1882)] ?_
  decide +kernel

theorem step9910 : Forces 14 118 9 [1,0,7,0,5,0,0,3,0,8,0,4,2] [] Required := by
  refine priced 10002 [(96,p 0xd9ab51b35282ea9462911c831a3082),(358,p 0xd9ab51b35282a990628d1883162882),(688,p 0xd9ab515292826890628d1483122082),(55,p 0xd9ab515292826890628b10830e1882)] ?_
  decide +kernel

theorem step9911 : Forces 14 118 9 [1,0,7,0,5,0,0,3,0,0,8,4,2] [] Required := by
  refine priced 10001 [(299,p 0x6db35282a992628f1883162882),(180,p 0x6db35282a990628d1883162882),(30,p 0x6d72d2826890628d1883162882),(30,p 0x6d5292826890628b1483122082),(120,p 0x6d5292822890628b14830e1882),(1317,p 0x5d325282278c628b10830e1882)] ?_
  decide +kernel

theorem step4204 : Forces 14 118 8 [1,0,7,0,5,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9905⟩, True.intro⟩, step9906⟩, True.intro⟩, step9907⟩, step9908⟩, True.intro⟩, step9909⟩, step9910⟩, step9911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4205 : Forces 14 118 8 [1,0,0,7,5,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x1b6db35282a99262883106962882),(222,p 0x1b6d529282689062883106962882),(222,p 0x1b6d529282688c62863105962882),(111,p 0xd94a50839c48a1082)] ?_
  decide +kernel

theorem step4206 : Forces 14 118 8 [1,0,0,0,5,7,0,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(543,p 0x1b6db35282a49cc24e52269a3082),(226,p 0x1b6d529282641cc20e51a5922082),(181,p 0x1b6d529282241cc20e51648e1882),(272,p 0xdaa99294111ce61238e1882),(226,p 0x5ca52838a1082),(136,p 0x38a1082)] ?_
  decide +kernel

theorem step9912 : Forces 14 118 9 [1,0,0,0,5,0,7,3,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step68220 : Forces 14 118 12 [1,8,0,0,5,0,7,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114653 : Forces 14 118 13 [1,8,11,0,5,0,7,3,0,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step114654 : Forces 14 118 13 [1,8,11,12,5,0,7,3,0,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step114655 : Forces 14 118 13 [1,8,11,0,5,12,7,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step114656 : Forces 14 118 13 [1,8,11,0,5,0,7,3,12,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x36d9aa48d5205a8e4c931488c41852082902),(1,p 0x36d98a48b520528e4c931478a41852082902),(1,p 0x3652943c63142908)] ?_
  decide +kernel

theorem step114657 : Forces 14 118 13 [1,8,11,0,5,0,7,3,0,12,0,4,2] [] Required := by
  refine priced 10006 [(83,p 0x366ad46cd4a06a4e54a31489041862083102),(248,p 0x366ad46cd4a05a4e4c931488c41852082902),(82,p 0x366ad45ca4a0524e44831468a41852082902),(827,p 0x366ad454a4a04a4e44831458a41842082102)] ?_
  decide +kernel

theorem step114658 : Forces 14 118 13 [1,8,11,0,5,0,7,3,0,0,12,4,2] [] Required := by
  refine priced 40 [(1,p 0x1b6cd4a05a4e4c931488c41852082902),(4,p 0x1b54a4a04a4e44831458a41842082102),(1,p 0x154c94a04a4e3c63142908),(1,p 0x2a99294063182908)] ?_
  decide +kernel

theorem step68221 : Forces 14 118 12 [1,8,11,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step114653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114654⟩, True.intro⟩, step114655⟩, True.intro⟩, True.intro⟩, step114656⟩, step114657⟩, step114658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68222 : Forces 14 118 12 [1,8,0,11,5,0,7,3,0,0,0,4,2] [] Required := by
  refine priced 10003 [(395,p 0x6db6cd4a05a4e4c9314418834518828c2),(131,p 0x6db64b4a0524e4c9314418834518828c2),(527,p 0x6db54a4a04a4e44831431882c518828c2)] ?_
  decide +kernel

theorem step68223 : Forces 14 118 12 [1,8,0,0,5,11,7,3,0,0,0,4,2] [] Required := by
  refine priced 9994 [(183,p 0x6db6cd4a06a4e2d2614929344818840c2),(826,p 0x1b6d5292812938d24418820c2),(367,p 0x1b5d5292812938b24318818c2),(92,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step68224 : Forces 14 118 12 [1,8,0,0,5,0,7,3,11,0,0,4,2] [] Required := by
  refine priced 10001 [(96,p 0x6db35491aa40b51ca9262933c618830c2),(478,p 0x6db35491aa40b51c992629134518828c2),(96,p 0x36a94a48a52088c628b24418820c2),(670,p 0x1b54a52478c628b24318818c2),(239,p 0x17294a0c63091c318818c2)] ?_
  decide +kernel

theorem step68225 : Forces 14 118 12 [1,8,0,0,5,0,7,3,0,11,0,4,2] [] Required := by
  refine priced 10000 [(234,p 0x6cd5a8d9a940c49c992629134518828c2),(313,p 0x6cd5a8a94940a49c890628d2c518828c2),(312,p 0x6cd5a8a94940a49c890628d2c418820c2),(157,p 0x6cd5a8a94940a49c890628b2c418820c2),(312,p 0x6cd5a8a94940949c890628b2c318818c2)] ?_
  decide +kernel

theorem step68226 : Forces 14 118 12 [1,8,0,0,5,0,7,3,0,0,11,4,2] [] Required := by
  refine priced 10006 [(426,p 0x36d9a940b49c992629134518828c2),(638,p 0x36a94940949c890628d2c418820c2),(213,p 0x154c94a068c628b1c318818c2)] ?_
  decide +kernel

theorem step35954 : Forces 14 118 11 [1,8,0,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68221⟩, step68222⟩, True.intro⟩, step68223⟩, True.intro⟩, True.intro⟩, step68224⟩, step68225⟩, step68226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19031 : Forces 14 118 10 [1,8,0,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step35954
  decide +kernel

theorem step9913 : Forces 14 118 9 [1,8,0,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step19031
  decide +kernel

theorem step9914 : Forces 14 118 9 [1,0,8,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine priced 33 [(1,p 0xdb6d98940a49c992628f1883162882),(1,p 0xdb6b94940a49c990628d1483162882),(2,p 0xdb6a94940949c890628b1483122082),(1,p 0x1b55325281a318a10840e1882)] ?_
  decide +kernel

theorem step9915 : Forces 14 118 9 [1,0,0,8,5,0,7,3,0,0,0,4,2] [] Required := by
  refine priced 9998 [(98,p 0xdb6d9a940b49ca92628931089a3082),(686,p 0xdb6d96940a49c99062873106962882),(196,p 0xdb6a92940949c89062863105962882),(981,p 0xa1082)] ?_
  decide +kernel

theorem step9916 : Forces 14 118 9 [1,0,0,0,5,8,7,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e25261e6962882),(2,p 0x36daa525025271a4922082),(2,p 0x1b55325281238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step9917 : Forces 14 118 9 [1,0,0,0,5,0,7,3,8,0,0,4,2] [] Required := by
  refine priced 10004 [(870,p 0xdb66a922d4814a39320c51e6962882),(434,p 0xd94a50f18c51238e1882),(653,p 0xa1082)] ?_
  decide +kernel

theorem step9918 : Forces 14 118 9 [1,0,0,0,5,0,7,3,0,8,0,4,2] [] Required := by
  refine priced 10000 [(303,p 0xd9ab51b35281a939524c5226962882),(606,p 0xd9ab515292812939120c51a5962882),(303,p 0xd9ab515292812939120c51648e1882),(303,p 0x38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step9919 : Forces 14 118 9 [1,0,0,0,5,0,7,3,0,0,8,4,2] [] Required := by
  refine priced 10005 [(417,p 0x6db352818939324c5226962882),(625,p 0x6d5252812939120c51a5922082),(416,p 0xaa64a5018c61238a1082),(209,p 0x529418c61238a1082),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step4207 : Forces 14 118 8 [1,0,0,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9913⟩, step9914⟩, step9915⟩, True.intro⟩, step9916⟩, True.intro⟩, True.intro⟩, step9917⟩, step9918⟩, step9919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4208 : Forces 14 118 8 [1,0,0,0,5,0,0,3,7,0,0,4,2] [] Required := by
  refine priced 10001 [(141,p 0x1b6cd5246a9055324c51e6962882),(563,p 0x1b6cd5245a9055324c51e6962882),(141,p 0x1b6cd5245a9055324c51a6962882),(423,p 0x36529444d18c51638e1882)] ?_
  decide +kernel

theorem step4209 : Forces 14 118 8 [1,0,0,0,5,0,0,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(345,p 0x1b356a366a5055324c51e6962882),(115,p 0x1b356a366a5055320c51a6962882),(689,p 0x1b356a2a52504d120c51a5922082),(58,p 0x1b356a2a525045120c51658e1882),(287,p 0x38a1082)] ?_
  decide +kernel

theorem step4210 : Forces 14 118 8 [1,0,0,0,5,0,0,3,0,0,7,4,2] [] Required := by
  refine priced 10001 [(440,p 0xdb66a5055324c5226962882),(150,p 0xdae52504d120c51a5962882),(101,p 0xdaa4a504d120c51a58e1882),(100,p 0xdaa4a504511cc51658e1882),(993,p 0xba64a5044d18c51638e1882),(12,p 0xaa64a5044d18c51638e1882),(227,p 0x2a4a5244d18c51638a1082)] ?_
  decide +kernel

theorem step4211 : Forces 14 118 8 [1,0,0,0,0,5,0,3,0,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5054939889e6962882),(2,p 0x36daa52504c839879a4922082),(2,p 0x36aa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
