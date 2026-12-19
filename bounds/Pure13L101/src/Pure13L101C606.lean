import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29978 : Forces 13 101 9 [1,0,7,0,0,3,0,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step117566 : Forces 13 101 11 [1,8,7,0,0,3,0,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step117567 : Forces 13 101 11 [1,8,7,10,0,3,0,0,5,0,2,4] [] Required := by
  refine priced 10003 [(476,p 0x64c524ca649cc3c62903146),(953,p 0x64c5249a649cc3c62903146)] ?_
  decide +kernel

theorem step187518 : Forces 13 101 12 [1,8,7,0,10,3,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step187519 : Forces 13 101 12 [1,8,7,11,10,3,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step275590 : Forces 13 101 13 [1,8,7,0,10,3,11,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275591 : Forces 13 101 13 [1,8,7,12,10,3,11,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step450569 : Forces 13 101 19 [1,8,7,0,10,3,11,12,5,0,2,4] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450570 : Forces 13 101 19 [1,8,7,18,10,3,11,12,5,0,2,4] [] Required := by
  refine collision 3 5 6 9 28 ?_
  decide +kernel

theorem step450571 : Forces 13 101 19 [1,8,7,0,10,3,11,12,5,18,2,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step449486 : Forces 13 101 18 [1,8,7,0,10,3,11,12,5,0,2,4] [] Required := by
  refine splitGap ?_ step450569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445435 : Forces 13 101 17 [1,8,7,0,10,3,11,12,5,0,2,4] [] Required := by
  refine advance 7 9 ?_ step449486
  decide +kernel

theorem step434824 : Forces 13 101 16 [1,8,7,0,10,3,11,12,5,0,2,4] [] Required := by
  refine advance 0 3 ?_ step445435
  decide +kernel

theorem step410072 : Forces 13 101 15 [1,8,7,0,10,3,11,12,5,0,2,4] [] Required := by
  refine advance 1 3 ?_ step434824
  decide +kernel

theorem step361280 : Forces 13 101 14 [1,8,7,0,10,3,11,12,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step410072
  decide +kernel

theorem step275592 : Forces 13 101 13 [1,8,7,0,10,3,11,12,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step361280
  decide +kernel

theorem step275593 : Forces 13 101 13 [1,8,7,0,10,3,11,0,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187520 : Forces 13 101 12 [1,8,7,0,10,3,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275592⟩, True.intro⟩, step275593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187521 : Forces 13 101 12 [1,8,7,0,10,3,0,11,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187522 : Forces 13 101 12 [1,8,7,0,10,3,0,0,5,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117568 : Forces 13 101 11 [1,8,7,0,10,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187519⟩, True.intro⟩, True.intro⟩, step187520⟩, step187521⟩, True.intro⟩, step187522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187523 : Forces 13 101 12 [1,8,7,0,0,3,10,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step187524 : Forces 13 101 12 [1,8,7,11,0,3,10,0,5,0,2,4] [] Required := by
  refine priced 10003 [(417,p 0x3262924c941c4a0c4472903146),(833,p 0x193149264a0e25061e3148),(417,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step275594 : Forces 13 101 13 [1,8,7,0,11,3,10,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275595 : Forces 13 101 13 [1,8,7,12,11,3,10,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step450572 : Forces 13 101 19 [1,8,7,0,11,3,10,12,5,0,2,4] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450573 : Forces 13 101 19 [1,8,7,18,11,3,10,12,5,0,2,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step450574 : Forces 13 101 19 [1,8,7,0,11,3,10,12,5,18,2,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step449487 : Forces 13 101 18 [1,8,7,0,11,3,10,12,5,0,2,4] [] Required := by
  refine splitGap ?_ step450572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445436 : Forces 13 101 17 [1,8,7,0,11,3,10,12,5,0,2,4] [] Required := by
  refine advance 7 9 ?_ step449487
  decide +kernel

theorem step434825 : Forces 13 101 16 [1,8,7,0,11,3,10,12,5,0,2,4] [] Required := by
  refine advance 0 3 ?_ step445436
  decide +kernel

theorem step410073 : Forces 13 101 15 [1,8,7,0,11,3,10,12,5,0,2,4] [] Required := by
  refine advance 1 3 ?_ step434825
  decide +kernel

theorem step361281 : Forces 13 101 14 [1,8,7,0,11,3,10,12,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step410073
  decide +kernel

theorem step275596 : Forces 13 101 13 [1,8,7,0,11,3,10,12,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step361281
  decide +kernel

theorem step275597 : Forces 13 101 13 [1,8,7,0,11,3,10,0,5,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187525 : Forces 13 101 12 [1,8,7,0,11,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275596⟩, True.intro⟩, step275597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187526 : Forces 13 101 12 [1,8,7,0,0,3,10,11,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187527 : Forces 13 101 12 [1,8,7,0,0,3,10,0,5,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117569 : Forces 13 101 11 [1,8,7,0,0,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187524⟩, step187525⟩, True.intro⟩, True.intro⟩, step187526⟩, True.intro⟩, step187527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117570 : Forces 13 101 11 [1,8,7,0,0,3,0,10,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step117571 : Forces 13 101 11 [1,8,7,0,0,3,0,0,5,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step63691 : Forces 13 101 10 [1,8,7,0,0,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117567⟩, step117568⟩, True.intro⟩, step117569⟩, step117570⟩, True.intro⟩, step117571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29979 : Forces 13 101 9 [1,8,7,0,0,3,0,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63691
  decide +kernel

theorem step29980 : Forces 13 101 9 [1,0,7,8,0,3,0,0,5,0,2,4] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step63692 : Forces 13 101 10 [1,0,7,0,8,3,0,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step275598 : Forces 13 101 13 [1,9,7,0,8,3,0,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step275599 : Forces 13 101 13 [1,9,7,12,8,3,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step361282 : Forces 13 101 14 [1,9,7,0,8,3,12,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361283 : Forces 13 101 14 [1,9,7,13,8,3,12,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step410074 : Forces 13 101 15 [1,9,7,0,8,3,12,13,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410075 : Forces 13 101 15 [1,9,7,14,8,3,12,13,5,0,2,4] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step410076 : Forces 13 101 15 [1,9,7,0,8,3,12,13,5,14,2,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step361284 : Forces 13 101 14 [1,9,7,0,8,3,12,13,5,0,2,4] [] Required := by
  refine splitGap ?_ step410074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361285 : Forces 13 101 14 [1,9,7,0,8,3,12,0,5,13,2,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step275600 : Forces 13 101 13 [1,9,7,0,8,3,12,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361284⟩, True.intro⟩, step361285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275601 : Forces 13 101 13 [1,9,7,0,8,3,0,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275602 : Forces 13 101 13 [1,9,7,0,8,3,0,0,5,12,2,4] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step187528 : Forces 13 101 12 [1,9,7,0,8,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275599⟩, True.intro⟩, True.intro⟩, step275600⟩, step275601⟩, True.intro⟩, step275602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117572 : Forces 13 101 11 [1,9,7,0,8,3,0,0,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step187528
  decide +kernel

theorem step63693 : Forces 13 101 10 [1,9,7,0,8,3,0,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117572
  decide +kernel

theorem step63694 : Forces 13 101 10 [1,0,7,9,8,3,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step63695 : Forces 13 101 10 [1,0,7,0,8,3,9,0,5,0,2,4] [] Required := by
  refine priced 9998 [(937,p 0x1931492a4a0e250610828f1883122082),(313,p 0xc98a493210710830b10830e1882),(312,p 0xc96a493210710830910830e1882),(938,p 0xa1082)] ?_
  decide +kernel

theorem step63696 : Forces 13 101 10 [1,0,7,0,8,3,0,9,5,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63697 : Forces 13 101 10 [1,0,7,0,8,3,0,0,5,9,2,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29981 : Forces 13 101 9 [1,0,7,0,8,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63693⟩, True.intro⟩, step63694⟩, True.intro⟩, True.intro⟩, step63695⟩, step63696⟩, True.intro⟩, step63697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29982 : Forces 13 101 9 [1,0,7,0,0,3,8,0,5,0,2,4] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3cd1483122082),(556,p 0x3262924c941c4a0c3cd10830e1882),(555,p 0x14a50a1082)] ?_
  decide +kernel

theorem step29983 : Forces 13 101 9 [1,0,7,0,0,3,0,8,5,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d1883122082)] ?_
  decide +kernel

theorem step29984 : Forces 13 101 9 [1,0,7,0,0,3,0,0,5,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step13796 : Forces 13 101 8 [1,0,7,0,0,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step29978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29979⟩, True.intro⟩, step29980⟩, step29981⟩, True.intro⟩, step29982⟩, step29983⟩, True.intro⟩, step29984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13797 : Forces 13 101 8 [1,0,0,7,0,3,0,0,5,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x64c524ca649cc3c72906922082),(417,p 0x64c5249a649cc3c72906922082)] ?_
  decide +kernel

theorem step29985 : Forces 13 101 9 [1,0,0,0,7,3,0,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step187529 : Forces 13 101 12 [1,8,0,0,7,3,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step275603 : Forces 13 101 13 [1,8,11,0,7,3,0,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step275604 : Forces 13 101 13 [1,8,11,12,7,3,0,0,5,0,2,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step361286 : Forces 13 101 14 [1,8,11,0,7,3,12,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361287 : Forces 13 101 14 [1,8,11,13,7,3,12,0,5,0,2,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step410077 : Forces 13 101 15 [1,8,11,0,7,3,12,13,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410078 : Forces 13 101 15 [1,8,11,14,7,3,12,13,5,0,2,4] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step410079 : Forces 13 101 15 [1,8,11,0,7,3,12,13,5,14,2,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step361288 : Forces 13 101 14 [1,8,11,0,7,3,12,13,5,0,2,4] [] Required := by
  refine splitGap ?_ step410077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361289 : Forces 13 101 14 [1,8,11,0,7,3,12,0,5,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step275605 : Forces 13 101 13 [1,8,11,0,7,3,12,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361288⟩, True.intro⟩, step361289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361290 : Forces 13 101 14 [1,8,11,0,7,3,0,12,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361291 : Forces 13 101 14 [1,8,11,13,7,3,0,12,5,0,2,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step361292 : Forces 13 101 14 [1,8,11,0,7,3,13,12,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52078c41842082102)] ?_
  decide +kernel

theorem step361293 : Forces 13 101 14 [1,8,11,0,7,3,0,12,5,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step275606 : Forces 13 101 13 [1,8,11,0,7,3,0,12,5,0,2,4] [] Required := by
  refine splitGap ?_ step361290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361291⟩, True.intro⟩, True.intro⟩, step361292⟩, True.intro⟩, True.intro⟩, step361293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275607 : Forces 13 101 13 [1,8,11,0,7,3,0,0,5,12,2,4] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step187530 : Forces 13 101 12 [1,8,11,0,7,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275604⟩, True.intro⟩, True.intro⟩, step275605⟩, step275606⟩, True.intro⟩, step275607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187531 : Forces 13 101 12 [1,8,0,11,7,3,0,0,5,0,2,4] [] Required := by
  refine priced 10002 [(326,p 0x19314932992730939439c834618830c2),(109,p 0x19314932992730939439c834418820c2),(435,p 0x1931492e992730839439c834418820c2),(434,p 0xc98a49344739839ca24318818c2)] ?_
  decide +kernel

theorem step275608 : Forces 13 101 13 [1,8,0,0,7,3,11,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step275609 : Forces 13 101 13 [1,8,12,0,7,3,11,0,5,0,2,4] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step275610 : Forces 13 101 13 [1,8,0,12,7,3,11,0,5,0,2,4] [] Required := by
  refine priced 101 [(1,p 0xc98a499310716830941442083c618830c2),(9,p 0x64c524a928389418420a34418820c2),(4,p 0x19314926420e24318818c2)] ?_
  decide +kernel

theorem step275611 : Forces 13 101 13 [1,8,0,0,7,3,11,12,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2)] ?_
  decide +kernel

theorem step275612 : Forces 13 101 13 [1,8,0,0,7,3,11,0,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187532 : Forces 13 101 12 [1,8,0,0,7,3,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275609⟩, step275610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275611⟩, True.intro⟩, step275612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187533 : Forces 13 101 12 [1,8,0,0,7,3,0,11,5,0,2,4] [] Required := by
  refine priced 10000 [(278,p 0x19314918a41324e612728f34518828c2),(278,p 0x19314918a41324e612728f34418820c2),(555,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step187534 : Forces 13 101 12 [1,8,0,0,7,3,0,0,5,11,2,4] [] Required := by
  refine priced 16 [(1,p 0x65324e610728f34518828c2),(1,p 0x4d11ce60e728d1c318818c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step117573 : Forces 13 101 11 [1,8,0,0,7,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187530⟩, step187531⟩, True.intro⟩, True.intro⟩, step187532⟩, step187533⟩, True.intro⟩, step187534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63698 : Forces 13 101 10 [1,8,0,0,7,3,0,0,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step117573
  decide +kernel

theorem step29986 : Forces 13 101 9 [1,8,0,0,7,3,0,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63698
  decide +kernel

theorem step63699 : Forces 13 101 10 [1,0,8,0,7,3,0,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step63700 : Forces 13 101 10 [1,9,8,0,7,3,0,0,5,0,2,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step63701 : Forces 13 101 10 [1,0,8,9,7,3,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step63702 : Forces 13 101 10 [1,0,8,0,7,3,9,0,5,0,2,4] [] Required := by
  refine priced 10001 [(385,p 0x193149324a0e250612828f18831a3082),(128,p 0x193149324a0e250612828f1883162882),(897,p 0xc98a493210710830d10830e1882),(769,p 0x21080a1082)] ?_
  decide +kernel

theorem step63703 : Forces 13 101 10 [1,0,8,0,7,3,0,9,5,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63704 : Forces 13 101 10 [1,0,8,0,7,3,0,0,5,9,2,4] [] Required := by
  refine priced 10001 [(385,p 0x65324e612728f18831a3082),(128,p 0x65324e612728f1883162882),(897,p 0x4d120e60e728d10830e1882),(385,p 0x111ce70a1082),(384,p 0x21080a1082)] ?_
  decide +kernel

theorem step29987 : Forces 13 101 9 [1,0,8,0,7,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63700⟩, True.intro⟩, step63701⟩, True.intro⟩, True.intro⟩, step63702⟩, step63703⟩, True.intro⟩, step63704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29988 : Forces 13 101 9 [1,0,0,8,7,3,0,0,5,0,2,4] [] Required := by
  refine priced 10002 [(247,p 0x32629265924e612728739069a3082),(123,p 0x32629265324e612728739069a3082),(247,p 0x32629265324e61272873906962882),(618,p 0x1931492698e730739458e1882)] ?_
  decide +kernel

theorem step29989 : Forces 13 101 9 [1,0,0,0,7,3,8,0,5,0,2,4] [] Required := by
  refine priced 10006 [(190,p 0x32629264c41c620c2d052679e3882),(239,p 0x32629264c41c5a0c25052679e3882),(571,p 0xc98a49321071a48e1882),(1286,p 0x38a1082)] ?_
  decide +kernel

theorem step29990 : Forces 13 101 9 [1,0,0,0,7,3,0,8,5,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x32629231482e49cc24e5226962882),(638,p 0x32629231482649cc24e51a6962882),(213,p 0x32629231482641cc20e51a58e1882),(425,p 0x38a1082)] ?_
  decide +kernel

theorem step29991 : Forces 13 101 9 [1,0,0,0,7,3,0,0,5,8,2,4] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step13798 : Forces 13 101 8 [1,0,0,0,7,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step29985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29986⟩, step29987⟩, step29988⟩, True.intro⟩, True.intro⟩, step29989⟩, step29990⟩, True.intro⟩, step29991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13799 : Forces 13 101 8 [1,0,0,0,0,3,7,0,5,0,2,4] [] Required := by
  refine priced 10002 [(417,p 0x64c524992838941879e5922082),(833,p 0x64c524992838941879a4922082),(417,p 0x64c524992838941879a48e1882),(416,p 0x629438a1082)] ?_
  decide +kernel

theorem step13800 : Forces 13 101 8 [1,0,0,0,0,3,0,7,5,0,2,4] [] Required := by
  refine priced 10001 [(278,p 0x64c52462904c93989a269a3082),(833,p 0x64c52462904c939889a5922082),(278,p 0x1ce71238a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step13801 : Forces 13 101 8 [1,0,0,0,0,3,0,0,5,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step2659 : Forces 13 101 6 [1,0,0,0,0,3,0,0,0,5,2,4] [] Required := by
  refine priced 10002 [(238,p 0x6594c839889a6922082),(714,p 0x65744839879a5922082),(477,p 0x65544839879a48e1882),(238,p 0x113c739869238a1082),(952,p 0x113c739859238a1082)] ?_
  decide +kernel

theorem step868 : Forces 13 101 5 [1,0,0,0,0,0,3,0,0,0,2,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c59965925072689e5962882),(1,p 0xc98c59965325072279a4922082),(1,p 0xc98c5994d321071e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6584 : Forces 13 101 7 [1,4,0,0,0,0,3,0,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839344f2c518828c2),(1,p 0x64c62ccb299283913cd24418820c2),(1,p 0x64c62cca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step6585 : Forces 13 101 7 [1,4,6,0,0,0,3,0,0,0,2,0] [] Required := by
  refine priced 10001 [(526,p 0x3263166594c941c89e68a41842082102),(527,p 0x3263166594c941c89e68841842082102),(526,p 0x3263166574c841c89e58841842082102),(526,p 0x3263165d344841c6962108),(527,p 0xc98c59321081a294a),(526,p 0x3263164c8420294a),(526,p 0xc98c588420294a)] ?_
  decide +kernel

theorem step6586 : Forces 13 101 7 [1,4,0,6,0,0,3,0,0,0,2,0] [] Required := by
  refine priced 10002 [(392,p 0x3263166595cb41c9a239482c518828c2),(196,p 0x3263166595c941c8a239482c518828c2),(196,p 0x3263166594c941c89e314824418820c2),(589,p 0x3263166574c941c89e314824418820c2),(196,p 0x64c62c5a9421081a294a)] ?_
  decide +kernel

theorem step6587 : Forces 13 101 7 [1,4,0,0,6,0,3,0,0,0,2,0] [] Required := by
  refine priced 10001 [(108,p 0x3263166595cb41c990628f2c518828c2),(645,p 0x3263166595ca41c990628f2c518828c2),(107,p 0x32631665954941c890628f2c518828c2),(323,p 0x3263166574c841c78e628b24318818c2),(107,p 0x32631665344841c78e628b1c318818c2),(215,p 0x3263165d344841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6588 : Forces 13 101 7 [1,4,0,0,0,6,3,0,0,0,2,0] [] Required := by
  refine priced 10000 [(196,p 0x32631665964c41c620c4d13c718838c2),(980,p 0x3263166594c941c420c3cd24418820c2),(393,p 0x3263166534c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step6589 : Forces 13 101 7 [1,4,0,0,0,0,3,6,0,0,2,0] [] Required := by
  refine priced 13 [(1,p 0x326316659312816939345134518828c2),(1,p 0x64c62cb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step6590 : Forces 13 101 7 [1,4,0,0,0,0,3,0,6,0,2,0] [] Required := by
  refine priced 10001 [(60,p 0x32631664c524c9683934cf34518828c2),(362,p 0x32631664c524b9683934cf34518828c2),(60,p 0x32631664c524b96839344d2c518828c2),(60,p 0x32631664c524a9283913cd24418820c2),(663,p 0x32631664c52499283913cd24418820c2),(60,p 0x32631664c52499283913cb24418820c2),(60,p 0x32631664c524992838f3cb24318818c2),(302,p 0xc98c58529418c6)] ?_
  decide +kernel

theorem step6591 : Forces 13 101 7 [1,4,0,0,0,0,3,0,0,6,2,0] [] Required := by
  refine priced 10001 [(758,p 0x326316318a32b9283913cd2c418820c2),(151,p 0x326316318a32a9283913cb24418820c2),(152,p 0x326316318a2e890838f34b24318818c2),(681,p 0x326316318a2e890838f34b1c318818c2),(228,p 0x326316318a26890838f34b1c318818c2),(151,p 0x326316318a26890838d2cb1c318818c2),(1364,p 0xc98c5884206962108)] ?_
  decide +kernel

theorem step13802 : Forces 13 101 8 [1,4,0,0,0,0,3,0,0,0,2,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13803 : Forces 13 101 8 [1,4,7,0,0,0,3,0,0,0,2,6] [] Required := by
  refine priced 10002 [(1429,p 0x6594c941c89e58a41842082102),(1428,p 0x55344841c7962108)] ?_
  decide +kernel

theorem step63705 : Forces 13 101 10 [1,4,0,7,0,0,3,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step63706 : Forces 13 101 10 [1,4,9,7,0,0,3,0,0,0,2,6] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step117574 : Forces 13 101 11 [1,4,0,7,9,0,3,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step117575 : Forces 13 101 11 [1,4,10,7,9,0,3,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117576 : Forces 13 101 11 [1,4,0,7,9,10,3,0,0,0,2,6] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step117577 : Forces 13 101 11 [1,4,0,7,9,0,3,10,0,0,2,6] [] Required := by
  refine priced 10001 [(556,p 0x1964b4a05a4e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step117578 : Forces 13 101 11 [1,4,0,7,9,0,3,0,10,0,2,6] [] Required := by
  refine priced 16 [(1,p 0x1931492e5a0e4c831439882c518828c2),(1,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step187535 : Forces 13 101 12 [1,4,0,7,9,0,3,0,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187536 : Forces 13 101 12 [1,4,11,7,9,0,3,0,0,10,2,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step187537 : Forces 13 101 12 [1,4,0,7,9,11,3,0,0,10,2,6] [] Required := by
  refine priced 10002 [(1429,p 0x194c941c420c24418820c2),(1428,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step187538 : Forces 13 101 12 [1,4,0,7,9,0,3,11,0,10,2,6] [] Required := by
  refine priced 10001 [(667,p 0x64b4a05a4e44831439882c518828c2),(333,p 0x64a4a04a4e44831439882c518828c2),(1000,p 0x12948731818c6)] ?_
  decide +kernel

theorem step187539 : Forces 13 101 12 [1,4,0,7,9,0,3,0,11,10,2,6] [] Required := by
  refine priced 16 [(1,p 0x2e5a0e4c831439882c518828c2),(1,p 0x264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step117579 : Forces 13 101 11 [1,4,0,7,9,0,3,0,0,10,2,6] [] Required := by
  refine splitGap ?_ step187535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187536⟩, True.intro⟩, True.intro⟩, step187537⟩, True.intro⟩, step187538⟩, step187539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63707 : Forces 13 101 10 [1,4,0,7,9,0,3,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step117574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117575⟩, True.intro⟩, True.intro⟩, step117576⟩, True.intro⟩, step117577⟩, step117578⟩, step117579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63708 : Forces 13 101 10 [1,4,0,7,0,9,3,0,0,0,2,6] [] Required := by
  refine priced 10002 [(270,p 0x32cae520e25062239482c418820c2),(271,p 0x32ca64a0e21061e394824418820c2),(540,p 0x32ba64a0e21061e394824418820c2),(541,p 0x32ba64a0e21061e314824418820c2),(270,p 0x5d344841c294a)] ?_
  decide +kernel

theorem step117580 : Forces 13 101 11 [1,4,0,7,0,0,3,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step117581 : Forces 13 101 11 [1,4,10,7,0,0,3,9,0,0,2,6] [] Required := by
  refine priced 50 [(1,p 0x1964c4a05a4e4cf1ca40a51852882942),(2,p 0x65725281293913452902946),(7,p 0x65325281293913452902946),(2,p 0x32992940949c8962948),(1,p 0x5c94a4294a)] ?_
  decide +kernel

theorem step187540 : Forces 13 101 12 [1,4,0,7,10,0,3,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step187541 : Forces 13 101 12 [1,4,11,7,10,0,3,9,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step187542 : Forces 13 101 12 [1,4,0,7,10,11,3,9,0,0,2,6] [] Required := by
  refine priced 10000 [(690,p 0x32c98940b49c4a4c3c518828c2),(344,p 0x195c94a04a4e2c418820c2),(345,p 0x5a94)] ?_
  decide +kernel

theorem step187543 : Forces 13 101 12 [1,4,0,7,10,0,3,9,11,0,2,6] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520628e4c931441883c518828c2),(257,p 0xc98a48c5205a8e4c8314398834518828c2),(513,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step410080 : Forces 13 101 15 [1,4,0,7,10,0,3,9,0,11,2,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step410081 : Forces 13 101 15 [1,4,14,7,10,0,3,9,0,11,2,6] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step410082 : Forces 13 101 15 [1,4,0,7,10,14,3,9,0,11,2,6] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step410083 : Forces 13 101 15 [1,4,0,7,10,0,3,9,14,11,2,6] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step361294 : Forces 13 101 14 [1,4,0,7,10,0,3,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step410080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410081⟩, True.intro⟩, True.intro⟩, step410082⟩, True.intro⟩, True.intro⟩, step410083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275613 : Forces 13 101 13 [1,4,0,7,10,0,3,9,0,11,2,6] [] Required := by
  refine advance 9 11 ?_ step361294
  decide +kernel

theorem step187544 : Forces 13 101 12 [1,4,0,7,10,0,3,9,0,11,2,6] [] Required := by
  refine advance 6 8 ?_ step275613
  decide +kernel

theorem step117582 : Forces 13 101 11 [1,4,0,7,10,0,3,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step187540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187541⟩, True.intro⟩, True.intro⟩, step187542⟩, True.intro⟩, True.intro⟩, step187543⟩, step187544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117583 : Forces 13 101 11 [1,4,0,7,0,10,3,9,0,0,2,6] [] Required := by
  refine priced 10004 [(455,p 0x1964b4a05a4e25262241482c518828c2),(909,p 0xcae4a5025271e314824418820c2),(454,p 0xb92948529418c6)] ?_
  decide +kernel

theorem step117584 : Forces 13 101 11 [1,4,0,7,0,0,3,9,10,0,2,6] [] Required := by
  refine priced 10000 [(667,p 0x19314916a40b51c9a239482c518828c2),(666,p 0x64b52489e314824418820c2)] ?_
  decide +kernel

theorem step117585 : Forces 13 101 11 [1,4,0,7,0,0,3,9,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63709 : Forces 13 101 10 [1,4,0,7,0,0,3,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step117580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117581⟩, True.intro⟩, step117582⟩, step117583⟩, True.intro⟩, True.intro⟩, step117584⟩, step117585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63710 : Forces 13 101 10 [1,4,0,7,0,0,3,0,9,0,2,6] [] Required := by
  refine priced 10001 [(541,p 0x3262925cb41c9a239482c518828c2),(90,p 0x3262924c941c89e39482c518828c2),(180,p 0x3262924c941c89e394824418820c2),(270,p 0x3262924c941c89e314824418820c2),(270,p 0x325a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step117586 : Forces 13 101 11 [1,4,0,7,0,0,3,0,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step117587 : Forces 13 101 11 [1,4,10,7,0,0,3,0,0,9,2,6] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step117588 : Forces 13 101 11 [1,4,0,7,10,0,3,0,0,9,2,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step117589 : Forces 13 101 11 [1,4,0,7,0,10,3,0,0,9,2,6] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step117590 : Forces 13 101 11 [1,4,0,7,0,0,3,10,0,9,2,6] [] Required := by
  refine priced 10004 [(690,p 0xc98940b49c9a239482c518828c2),(1034,p 0x94a479629481c318818c2),(690,p 0x4a523c529418c6),(345,p 0x1a294a)] ?_
  decide +kernel

theorem step117591 : Forces 13 101 11 [1,4,0,7,0,0,3,0,10,9,2,6] [] Required := by
  refine priced 9999 [(126,p 0x64c41c9a239482c518828c2),(63,p 0x64c41c9a239482c418820c2),(125,p 0x64b41c89e31482c418820c2),(1258,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step63711 : Forces 13 101 10 [1,4,0,7,0,0,3,0,0,9,2,6] [] Required := by
  refine splitGap ?_ step117586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117587⟩, True.intro⟩, step117588⟩, step117589⟩, True.intro⟩, step117590⟩, step117591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29992 : Forces 13 101 9 [1,4,0,7,0,0,3,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step63705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63706⟩, True.intro⟩, step63707⟩, step63708⟩, True.intro⟩, step63709⟩, step63710⟩, step63711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13804 : Forces 13 101 8 [1,4,0,7,0,0,3,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29992
  decide +kernel

end Pure13L101
