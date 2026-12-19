import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9252 : Forces 14 118 9 [1,0,5,0,0,3,0,7,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34680 : Forces 14 118 11 [1,8,5,0,0,3,0,7,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step34681 : Forces 14 118 11 [1,8,5,10,0,3,0,7,0,0,0,4,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34682 : Forces 14 118 11 [1,8,5,0,10,3,0,7,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step34683 : Forces 14 118 11 [1,8,5,0,0,3,10,7,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step34684 : Forces 14 118 11 [1,8,5,0,0,3,0,7,10,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x6db35491aa41528e62678c41862083102),(1,p 0x6db2d4914a41324e61e68c41842082102),(2,p 0xdaa52924473986922106)] ?_
  decide +kernel

theorem step66116 : Forces 14 118 12 [1,8,5,0,0,3,0,7,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66117 : Forces 14 118 12 [1,8,5,11,0,3,0,7,0,10,0,4,2] [] Required := by
  refine priced 73 [(3,p 0x366ad46cb4a0a9473111ca40c51862883142),(1,p 0x6cd5a8b94941320e61e3148),(5,p 0x6cd5a8a94941320e61e3148),(1,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step66118 : Forces 14 118 12 [1,8,5,0,11,3,0,7,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step66119 : Forces 14 118 12 [1,8,5,0,0,3,11,7,0,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step112796 : Forces 14 118 13 [1,8,5,0,0,3,0,7,11,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112797 : Forces 14 118 13 [1,8,5,12,0,3,0,7,11,10,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(666,p 0x365ad4448398314a)] ?_
  decide +kernel

theorem step112798 : Forces 14 118 13 [1,8,5,0,12,3,0,7,11,10,0,4,2] [] Required := by
  refine priced 10005 [(758,p 0x1b356a1ab48d5a0a94730939478c41862083102),(151,p 0x365ad43c73982108),(303,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step112799 : Forces 14 118 13 [1,8,5,0,0,3,12,7,11,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x366ad42d691e68841842082102),(2,p 0x2d6b1a2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step112800 : Forces 14 118 13 [1,8,5,0,0,3,0,7,11,10,12,4,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step66120 : Forces 14 118 12 [1,8,5,0,0,3,0,7,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step112796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112797⟩, step112798⟩, True.intro⟩, step112799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66121 : Forces 14 118 12 [1,8,5,0,0,3,0,7,0,10,11,4,2] [] Required := by
  refine priced 10004 [(385,p 0xd9a941528e62268c41862083102),(769,p 0xa94941120e61e68841842082102),(769,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step34685 : Forces 14 118 11 [1,8,5,0,0,3,0,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step66116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66117⟩, step66118⟩, True.intro⟩, step66119⟩, True.intro⟩, step66120⟩, True.intro⟩, step66121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34686 : Forces 14 118 11 [1,8,5,0,0,3,0,7,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18432 : Forces 14 118 10 [1,8,5,0,0,3,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34681⟩, step34682⟩, True.intro⟩, step34683⟩, True.intro⟩, step34684⟩, step34685⟩, step34686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9253 : Forces 14 118 9 [1,8,5,0,0,3,0,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18432
  decide +kernel

theorem step9254 : Forces 14 118 9 [1,0,5,8,0,3,0,7,0,0,0,4,2] [] Required := by
  refine priced 10000 [(342,p 0xdb6d96941524e622394818a3162882),(103,p 0xdb6b94941320e61e314818a3122082),(308,p 0xdb6a94941320e61e314818a3122082),(274,p 0x6db54a4a0990730f18a4122082),(103,p 0x6db54a4a0990730d18a4122082),(206,p 0x6d754a4a0990730d18a4122082),(102,p 0x6d754a4a0890730d18a4122082),(172,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step9255 : Forces 14 118 9 [1,0,5,0,8,3,0,7,0,0,0,4,2] [] Required := by
  refine priced 10000 [(368,p 0xdb6d9a941528e61272911c831a3082),(73,p 0xdb6d9a941528e612728f18831a3082),(441,p 0xdb6b94941320e610728d1883122082),(442,p 0x36a92948f1ce60e1882),(294,p 0x5d525290e1882)] ?_
  decide +kernel

theorem step9256 : Forces 14 118 9 [1,0,5,0,0,3,8,7,0,0,0,4,2] [] Required := by
  refine priced 10000 [(191,p 0xdb6d9a940d49c624c5532483224082),(875,p 0x6db54a4a04a4e3cd1083122082),(27,p 0x6d55494a04a4e34910830e1882),(464,p 0xdaa992940d10840e1882),(28,p 0xbaa992940d10840e1882)] ?_
  decide +kernel

theorem step9257 : Forces 14 118 9 [1,0,5,0,0,3,0,7,8,0,0,4,2] [] Required := by
  refine priced 10002 [(497,p 0xdb66a9235482a51cc4cf18831a3082),(228,p 0xdb65a9229482649cc34d1883122082),(20,p 0x6d729492241cc34d1483122082),(601,p 0x6d529492241cc34910830e1882),(186,p 0x6ca52839ce34910830e1882)] ?_
  decide +kernel

theorem step18433 : Forces 14 118 10 [1,0,5,0,0,3,0,7,0,8,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step66122 : Forces 14 118 12 [1,9,5,0,0,3,0,7,0,8,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66123 : Forces 14 118 12 [1,9,5,11,0,3,0,7,0,8,0,4,2] [] Required := by
  refine priced 73 [(3,p 0x366ad46cb4a0a9473111ca40c51862883142),(1,p 0x6cd5a8b94941320e61e3148),(5,p 0x6cd5a8a94941320e61e3148),(1,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step66124 : Forces 14 118 12 [1,9,5,0,11,3,0,7,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step66125 : Forces 14 118 12 [1,9,5,0,0,3,11,7,0,8,0,4,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step66126 : Forces 14 118 12 [1,9,5,0,0,3,0,7,11,8,0,4,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e62678c41862083102),(527,p 0x1b356a16b49324e61e68841842082102)] ?_
  decide +kernel

theorem step66127 : Forces 14 118 12 [1,9,5,0,0,3,0,7,0,8,11,4,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step34687 : Forces 14 118 11 [1,9,5,0,0,3,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step66122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66123⟩, step66124⟩, True.intro⟩, step66125⟩, True.intro⟩, step66126⟩, True.intro⟩, step66127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18434 : Forces 14 118 10 [1,9,5,0,0,3,0,7,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34687
  decide +kernel

theorem step18435 : Forces 14 118 10 [1,0,5,9,0,3,0,7,0,8,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622394818a3162882),(1,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step18436 : Forces 14 118 10 [1,0,5,0,9,3,0,7,0,8,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a8d9a941528e612728f1c831a3082),(1,p 0x6cd5a8b94941320e610728d1883122082),(1,p 0x6cd5a8a94941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step18437 : Forces 14 118 10 [1,0,5,0,0,3,9,7,0,8,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d1483122082),(834,p 0x366ad454a4a04a4e3cb1083122082)] ?_
  decide +kernel

theorem step18438 : Forces 14 118 10 [1,0,5,0,0,3,0,7,9,8,0,4,2] [] Required := by
  refine priced 10002 [(506,p 0x6cd5a86ad235682e51cc4cf1c831a3082),(127,p 0x6cd5a86ad235682a51cc44d1883122082),(63,p 0x6cd5a86ad22d682a51cc44d1883122082),(127,p 0x6cd5a86ad22d682a49cc3cd1883122082)] ?_
  decide +kernel

theorem step18439 : Forces 14 118 10 [1,0,5,0,0,3,0,7,0,8,9,4,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step9258 : Forces 14 118 9 [1,0,5,0,0,3,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step18433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18434⟩, True.intro⟩, step18435⟩, step18436⟩, True.intro⟩, step18437⟩, True.intro⟩, step18438⟩, True.intro⟩, step18439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9259 : Forces 14 118 9 [1,0,5,0,0,3,0,7,0,0,8,4,2] [] Required := by
  refine priced 10003 [(470,p 0x6db2d282649cc44d1883122082),(303,p 0x6d729282649cc3cd1883122082),(56,p 0x6d529282649cc3cd1883122082),(304,p 0x6d529282241cc3cd1883122082),(27,p 0x6d525282241cc34910830e1882),(111,p 0x5d325282239cc34910830e1882),(552,p 0x154c94a088e730d10840e1882),(111,p 0x55325280e738d10840e1882)] ?_
  decide +kernel

theorem step3860 : Forces 14 118 8 [1,0,5,0,0,3,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9253⟩, True.intro⟩, step9254⟩, step9255⟩, True.intro⟩, step9256⟩, True.intro⟩, step9257⟩, step9258⟩, step9259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3861 : Forces 14 118 8 [1,0,5,0,0,3,0,0,7,0,0,4,2] [] Required := by
  refine priced 10003 [(345,p 0x1b6cd524caa51cc4cf1c831a3082),(115,p 0x1b6cd524aaa51cc44d1883122082),(345,p 0x1b6cb524aa649cc3cd1483122082),(57,p 0x1b54a5249a241cc34910830e1882),(862,p 0x1b54a52499e39cc34910830e1882)] ?_
  decide +kernel

theorem step9260 : Forces 14 118 9 [1,0,5,0,0,3,0,0,0,7,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34688 : Forces 14 118 11 [1,8,5,0,0,3,0,0,0,7,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step34689 : Forces 14 118 11 [1,8,5,10,0,3,0,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(230,p 0x6cd5a8daea9473111ca40c51862883142),(115,p 0x6cd5a8baa990730f18a40c51862883142),(1034,p 0xd9ab51555320e61e3148),(115,p 0xd9ab51555120e61e3148)] ?_
  decide +kernel

theorem step34690 : Forces 14 118 11 [1,8,5,0,10,3,0,0,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step34691 : Forces 14 118 11 [1,8,5,0,0,3,10,0,0,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step66128 : Forces 14 118 12 [1,8,5,0,0,3,0,10,0,7,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66129 : Forces 14 118 12 [1,8,5,11,0,3,0,10,0,7,0,4,2] [] Required := by
  refine priced 73 [(3,p 0x366ad46cb4a0a9473111ca40c51862883142),(1,p 0x6cd5a8b94941320e61e3148),(5,p 0x6cd5a8a94941320e61e3148),(1,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step66130 : Forces 14 118 12 [1,8,5,0,11,3,0,10,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step66131 : Forces 14 118 12 [1,8,5,0,0,3,11,10,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step112801 : Forces 14 118 13 [1,8,5,0,0,3,0,10,11,7,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112802 : Forces 14 118 13 [1,8,5,12,0,3,0,10,11,7,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(666,p 0x365ad4448398314a)] ?_
  decide +kernel

theorem step112803 : Forces 14 118 13 [1,8,5,0,12,3,0,10,11,7,0,4,2] [] Required := by
  refine priced 10005 [(758,p 0x1b356a1ab48d5a0a94730939478c41862083102),(151,p 0x365ad43c73982108),(303,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step112804 : Forces 14 118 13 [1,8,5,0,0,3,12,10,11,7,0,4,2] [] Required := by
  refine priced 9997 [(345,p 0x6cd5a86ad231682278c41862083102),(689,p 0x366ad435692268c41842082102)] ?_
  decide +kernel

theorem step112805 : Forces 14 118 13 [1,8,5,0,0,3,0,10,11,7,12,4,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step66132 : Forces 14 118 12 [1,8,5,0,0,3,0,10,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step112801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112802⟩, step112803⟩, True.intro⟩, step112804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66133 : Forces 14 118 12 [1,8,5,0,0,3,0,10,0,7,11,4,2] [] Required := by
  refine priced 10004 [(385,p 0xd9a941528e62268c41862083102),(769,p 0xa94941120e61e68841842082102),(769,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step34692 : Forces 14 118 11 [1,8,5,0,0,3,0,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step66128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66129⟩, step66130⟩, True.intro⟩, step66131⟩, True.intro⟩, step66132⟩, True.intro⟩, step66133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66134 : Forces 14 118 12 [1,8,5,0,0,3,0,0,10,7,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step66135 : Forces 14 118 12 [1,8,5,11,0,3,0,0,10,7,0,4,2] [] Required := by
  refine priced 10000 [(519,p 0x366ad435692ea9473111ca40c51862883142),(130,p 0x6cd5a86ad255324e61e3148),(390,p 0x6cd5a85ad255324e61e3148),(130,p 0x6cd5a85ad255120e61e3148)] ?_
  decide +kernel

theorem step66136 : Forces 14 118 12 [1,8,5,0,11,3,0,0,10,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step66137 : Forces 14 118 12 [1,8,5,0,0,3,11,0,10,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step66138 : Forces 14 118 12 [1,8,5,0,0,3,0,11,10,7,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x366ad435691ab41528e62278c41862083102),(1,p 0x1b356a1ab49528e62268c41842082102)] ?_
  decide +kernel

theorem step66139 : Forces 14 118 12 [1,8,5,0,0,3,0,0,10,7,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step34693 : Forces 14 118 11 [1,8,5,0,0,3,0,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step66134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66135⟩, step66136⟩, True.intro⟩, step66137⟩, step66138⟩, True.intro⟩, True.intro⟩, step66139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34694 : Forces 14 118 11 [1,8,5,0,0,3,0,0,0,7,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18440 : Forces 14 118 10 [1,8,5,0,0,3,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step34688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34689⟩, step34690⟩, True.intro⟩, step34691⟩, step34692⟩, step34693⟩, True.intro⟩, step34694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9261 : Forces 14 118 9 [1,8,5,0,0,3,0,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18440
  decide +kernel

theorem step9262 : Forces 14 118 9 [1,0,5,8,0,3,0,0,0,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394818a3162882),(1,p 0x6cd5a8aaa990730f18a4122082)] ?_
  decide +kernel

theorem step9263 : Forces 14 118 9 [1,0,5,0,8,3,0,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(371,p 0xd9ab51b6d528e612728f1c831a3082),(515,p 0xd9ab51755120e610728d1883122082),(228,p 0xd9ab51555120e60e728b10830e1882),(372,p 0x16b59544f1ce60e1882),(200,p 0x5ad64d11ce70e1882)] ?_
  decide +kernel

theorem step9264 : Forces 14 118 9 [1,0,5,0,0,3,8,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(333,p 0xd9ab51b5ca41c520c44f1c831a3082),(334,p 0xd9ab51b54a41c520c44f1883122082),(166,p 0xd9ab51554941c420c3cd1083122082),(167,p 0xd9ab5154c841c420c3c91083122082),(333,p 0xd98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step18441 : Forces 14 118 10 [1,0,5,0,0,3,0,8,0,7,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step66140 : Forces 14 118 12 [1,9,5,0,0,3,0,8,0,7,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66141 : Forces 14 118 12 [1,9,5,11,0,3,0,8,0,7,0,4,2] [] Required := by
  refine priced 73 [(3,p 0x366ad46cb4a0a9473111ca40c51862883142),(1,p 0x6cd5a8b94941320e61e3148),(5,p 0x6cd5a8a94941320e61e3148),(1,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step66142 : Forces 14 118 12 [1,9,5,0,11,3,0,8,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step66143 : Forces 14 118 12 [1,9,5,0,0,3,11,8,0,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step66144 : Forces 14 118 12 [1,9,5,0,0,3,0,8,11,7,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x366ad435691ab41528e62278c41862083102),(1,p 0x1b356a1ab49528e62268c41842082102)] ?_
  decide +kernel

theorem step66145 : Forces 14 118 12 [1,9,5,0,0,3,0,8,0,7,11,4,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step34695 : Forces 14 118 11 [1,9,5,0,0,3,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step66140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66141⟩, step66142⟩, True.intro⟩, step66143⟩, True.intro⟩, step66144⟩, True.intro⟩, step66145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18442 : Forces 14 118 10 [1,9,5,0,0,3,0,8,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34695
  decide +kernel

theorem step18443 : Forces 14 118 10 [1,0,5,9,0,3,0,8,0,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622394818a3162882),(1,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step18444 : Forces 14 118 10 [1,0,5,0,9,3,0,8,0,7,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a8d9a941528e612728f1c831a3082),(1,p 0x6cd5a8b94941320e610728d1883122082),(1,p 0x6cd5a8a94941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step18445 : Forces 14 118 10 [1,0,5,0,0,3,9,8,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d1483122082),(834,p 0x366ad454a4a04a4e3cb1083122082)] ?_
  decide +kernel

theorem step18446 : Forces 14 118 10 [1,0,5,0,0,3,0,8,9,7,0,4,2] [] Required := by
  refine priced 10002 [(506,p 0x6cd5a86ad235682e51cc4cf1c831a3082),(127,p 0x6cd5a86ad235682a51cc44d1883122082),(63,p 0x6cd5a86ad22d682a51cc44d1883122082),(127,p 0x6cd5a86ad22d682a49cc3cd1883122082)] ?_
  decide +kernel

theorem step18447 : Forces 14 118 10 [1,0,5,0,0,3,0,8,0,7,9,4,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step9265 : Forces 14 118 9 [1,0,5,0,0,3,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step18441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18442⟩, True.intro⟩, step18443⟩, step18444⟩, True.intro⟩, step18445⟩, True.intro⟩, step18446⟩, True.intro⟩, step18447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9266 : Forces 14 118 9 [1,0,5,0,0,3,0,0,8,7,0,4,2] [] Required := by
  refine priced 9998 [(230,p 0xd9ab50d5a4daa51cc54f1c831a3082),(127,p 0xd9ab50d5a4baa51cc44f1c831a3082),(357,p 0xd9ab50d5a4aaa51cc3cd1883122082),(306,p 0xd9ab50d5a4aa641cc3cd1483122082),(102,p 0x89e39cc18a50e1882)] ?_
  decide +kernel

theorem step9267 : Forces 14 118 9 [1,0,5,0,0,3,0,0,0,7,8,4,2] [] Required := by
  refine priced 10002 [(30,p 0x36daa51cc4cf1c831a3082),(31,p 0x36baa51cc4cf1c831a3082),(427,p 0x36aaa49cc44d1883162882),(183,p 0x32aa649cc44d1883162882),(183,p 0x2aaa641cc44b1483122082),(122,p 0x2aaa641cc3cb1483122082),(609,p 0x2a9a239cc34910830e1882),(61,p 0x9a239ce14a50e1882)] ?_
  decide +kernel

theorem step3862 : Forces 14 118 8 [1,0,5,0,0,3,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step9260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9261⟩, True.intro⟩, step9262⟩, step9263⟩, True.intro⟩, step9264⟩, step9265⟩, step9266⟩, True.intro⟩, step9267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3863 : Forces 14 118 8 [1,0,5,0,0,3,0,0,0,0,7,4,2] [] Required := by
  refine priced 10001 [(385,p 0xdb6aa649cc44d1883122082),(384,p 0xdb6aa649cc3cd1883122082),(385,p 0xdae9a241cc3cd1883122082),(769,p 0x2a9a688e730d10840e1882)] ?_
  decide +kernel

end Pure14L118
