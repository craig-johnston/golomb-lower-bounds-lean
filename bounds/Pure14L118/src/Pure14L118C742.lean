import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10597 : Forces 14 118 9 [1,0,4,0,7,6,0,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f1883162882),(2,p 0x1b6d555320e60e728d1083122082),(2,p 0x36aa69a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10598 : Forces 14 118 9 [1,8,4,0,7,6,0,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step10599 : Forces 14 118 9 [1,0,4,8,7,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6d754939841ca1ce4162882),(2,p 0x36daaaa641cc1ce5122082),(2,p 0x1b5534d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10600 : Forces 14 118 9 [1,0,4,0,7,6,8,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step19951 : Forces 14 118 10 [1,0,4,0,7,6,0,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19952 : Forces 14 118 10 [1,9,4,0,7,6,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step19953 : Forces 14 118 10 [1,0,4,9,7,6,0,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step19954 : Forces 14 118 10 [1,0,4,0,7,6,9,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step19955 : Forces 14 118 10 [1,0,4,0,7,6,0,8,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step37214 : Forces 14 118 11 [1,0,4,0,7,6,0,8,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116600 : Forces 14 118 13 [1,10,4,0,7,6,0,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116601 : Forces 14 118 13 [1,10,4,12,7,6,0,8,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116602 : Forces 14 118 13 [1,10,4,0,7,6,12,8,0,9,0,3,2] [] Required := by
  refine priced 10000 [(256,p 0x1b356a366a50292714930949488e41862083102),(770,p 0x6cd5a8a94940949c68c41842082102),(2307,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step116603 : Forces 14 118 13 [1,10,4,0,7,6,0,8,12,9,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a0a94730939478c41862083102),(385,p 0xc5ac39ce),(384,p 0x39ce)] ?_
  decide +kernel

theorem step116604 : Forces 14 118 13 [1,10,4,0,7,6,0,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step70125 : Forces 14 118 12 [1,10,4,0,7,6,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step116600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116601⟩, True.intro⟩, True.intro⟩, step116602⟩, True.intro⟩, step116603⟩, True.intro⟩, step116604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37215 : Forces 14 118 11 [1,10,4,0,7,6,0,8,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70125
  decide +kernel

theorem step37216 : Forces 14 118 11 [1,0,4,10,7,6,0,8,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37217 : Forces 14 118 11 [1,0,4,0,7,6,10,8,0,9,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37218 : Forces 14 118 11 [1,0,4,0,7,6,0,8,10,9,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37219 : Forces 14 118 11 [1,0,4,0,7,6,0,8,0,9,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step19956 : Forces 14 118 10 [1,0,4,0,7,6,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37215⟩, True.intro⟩, step37216⟩, True.intro⟩, True.intro⟩, step37217⟩, True.intro⟩, step37218⟩, True.intro⟩, step37219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19957 : Forces 14 118 10 [1,0,4,0,7,6,0,8,0,0,9,3,2] [] Required := by
  refine priced 9999 [(91,p 0x36d9a941524e612728f1c831a3082),(636,p 0x36d96941324e610728d1883162882),(91,p 0x36a92941120e610728d14830e1882),(182,p 0x36a92941120e60e728d14830e1882),(91,p 0x36a92941120e60e728b14830e1882),(636,p 0x55325282239cc10840e1882)] ?_
  decide +kernel

theorem step10601 : Forces 14 118 9 [1,0,4,0,7,6,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step19951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19952⟩, True.intro⟩, step19953⟩, True.intro⟩, True.intro⟩, step19954⟩, True.intro⟩, step19955⟩, step19956⟩, step19957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10602 : Forces 14 118 9 [1,0,4,0,7,6,0,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(162,p 0xdb66a926d528e612728f1c831a3082),(65,p 0xdb66a926d524e612728f1c831a3082),(163,p 0xdb66a9265524e612728f1c831a3082),(422,p 0xdb66a9255324e610728d1883162882),(324,p 0x36a94a49344739839ca10840e1882),(130,p 0xcaa52924cf1ce60e1882),(98,p 0xc94a5131ce70e1882),(130,p 0xc94a5111ce70e1882)] ?_
  decide +kernel

theorem step19958 : Forces 14 118 10 [1,0,4,0,7,6,0,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19959 : Forces 14 118 10 [1,9,4,0,7,6,0,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step19960 : Forces 14 118 10 [1,0,4,9,7,6,0,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step19961 : Forces 14 118 10 [1,0,4,0,7,6,9,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(147,p 0x6cd5a8db2520e290612828f1c831a3082),(441,p 0x6cd5a8dae520e290612828f1c831a3082),(588,p 0x366ad4553210710830b10830e1882),(442,p 0x16b59321080e1882)] ?_
  decide +kernel

theorem step37220 : Forces 14 118 11 [1,0,4,0,7,6,0,9,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116605 : Forces 14 118 13 [1,10,4,0,7,6,0,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116606 : Forces 14 118 13 [1,10,4,12,7,6,0,9,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116607 : Forces 14 118 13 [1,10,4,0,7,6,12,9,0,8,0,3,2] [] Required := by
  refine priced 10000 [(256,p 0x1b356a366a50292714930949488e41862083102),(770,p 0x6cd5a8a94940949c68c41842082102),(2307,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step116608 : Forces 14 118 13 [1,10,4,0,7,6,0,9,12,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step116609 : Forces 14 118 13 [1,10,4,0,7,6,0,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step70126 : Forces 14 118 12 [1,10,4,0,7,6,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116606⟩, True.intro⟩, True.intro⟩, step116607⟩, True.intro⟩, step116608⟩, True.intro⟩, step116609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37221 : Forces 14 118 11 [1,10,4,0,7,6,0,9,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70126
  decide +kernel

theorem step37222 : Forces 14 118 11 [1,0,4,10,7,6,0,9,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37223 : Forces 14 118 11 [1,0,4,0,7,6,10,9,0,8,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37224 : Forces 14 118 11 [1,0,4,0,7,6,0,9,10,8,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37225 : Forces 14 118 11 [1,0,4,0,7,6,0,9,0,8,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step19962 : Forces 14 118 10 [1,0,4,0,7,6,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step37220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37221⟩, True.intro⟩, step37222⟩, True.intro⟩, True.intro⟩, step37223⟩, True.intro⟩, step37224⟩, True.intro⟩, step37225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19963 : Forces 14 118 10 [1,0,4,0,7,6,0,0,9,8,0,3,2] [] Required := by
  refine priced 9996 [(156,p 0x6cd5a86ad26d528e614728f1c831a3082),(781,p 0x6cd5a86ad255524e610728d1883162882),(157,p 0x6ad64cf1ce60e1882),(156,p 0x62d644f1ce60e1882),(156,p 0x18b5911ce70e1882)] ?_
  decide +kernel

theorem step19964 : Forces 14 118 10 [1,0,4,0,7,6,0,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6d528e612728f1c831a3082),(31,p 0x1b5d528e612728f1c831a3082),(427,p 0x1b55524e610728d1883162882),(183,p 0x1955324e610728d1883162882),(183,p 0x1555320e610728b1483122082),(122,p 0x1555320e60e728b1483122082),(609,p 0xaa688e730910830e1882),(61,p 0x4d11ce70e1882)] ?_
  decide +kernel

theorem step10603 : Forces 14 118 9 [1,0,4,0,7,6,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step19958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19959⟩, True.intro⟩, step19960⟩, True.intro⟩, True.intro⟩, step19961⟩, step19962⟩, step19963⟩, True.intro⟩, step19964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10604 : Forces 14 118 9 [1,0,4,0,7,6,0,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step4557 : Forces 14 118 8 [1,0,4,0,7,6,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10598⟩, True.intro⟩, step10599⟩, True.intro⟩, True.intro⟩, step10600⟩, step10601⟩, step10602⟩, step10603⟩, step10604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10605 : Forces 14 118 9 [1,0,4,0,0,6,7,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f1883162882),(2,p 0x1b6d554941c420c3cd1083122082),(2,p 0x36aa6990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10606 : Forces 14 118 9 [1,8,4,0,0,6,7,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step10607 : Forces 14 118 9 [1,0,4,8,0,6,7,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0xdb6daa520e25062239481ca3162882),(357,p 0xdb6baa4a0e25061e394818a3122082),(893,p 0x6db555250710830f18a4122082),(89,p 0x6d5553250710830d14a4122082),(89,p 0xdaaa90840d14a4122082)] ?_
  decide +kernel

theorem step10608 : Forces 14 118 9 [1,0,4,0,8,6,7,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step10609 : Forces 14 118 9 [1,0,4,0,0,6,7,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step19965 : Forces 14 118 10 [1,0,4,0,0,6,7,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19966 : Forces 14 118 10 [1,9,4,0,0,6,7,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step19967 : Forces 14 118 10 [1,0,4,9,0,6,7,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step19968 : Forces 14 118 10 [1,0,4,0,9,6,7,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250610828f1883162882),(278,p 0x1b54a524990838b10830e1882),(556,p 0x36a94a49321070e1882)] ?_
  decide +kernel

theorem step19969 : Forces 14 118 10 [1,0,4,0,0,6,7,9,8,0,0,3,2] [] Required := by
  refine priced 10002 [(30,p 0x6db35491aa40a51c528c4cf1c831a3082),(31,p 0x6db354916a40a51c528c4cf1c831a3082),(427,p 0x36d9aa48a520528e44d1883162882),(183,p 0x1b6cc524529044d1883162882),(183,p 0x1b6ca524529044b1483122082),(122,p 0x1b6ca52452903cb1483122082),(365,p 0xdae529234910830e1882),(244,p 0xdaa529234910830e1882),(61,p 0x529414a50e1882)] ?_
  decide +kernel

theorem step19970 : Forces 14 118 10 [1,0,4,0,0,6,7,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step19971 : Forces 14 118 10 [1,0,4,0,0,6,7,0,8,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step10610 : Forces 14 118 9 [1,0,4,0,0,6,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step19965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19966⟩, True.intro⟩, step19967⟩, step19968⟩, True.intro⟩, True.intro⟩, step19969⟩, True.intro⟩, step19970⟩, step19971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19972 : Forces 14 118 10 [1,0,4,0,0,6,7,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19973 : Forces 14 118 10 [1,9,4,0,0,6,7,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step19974 : Forces 14 118 10 [1,0,4,9,0,6,7,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step19975 : Forces 14 118 10 [1,0,4,0,9,6,7,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(147,p 0x6cd5a8db2520e290612828f1c831a3082),(441,p 0x6cd5a8dae520e290612828f1c831a3082),(588,p 0x366ad4553210710830b10830e1882),(442,p 0x16b59321080e1882)] ?_
  decide +kernel

theorem step19976 : Forces 14 118 10 [1,0,4,0,0,6,7,9,0,8,0,3,2] [] Required := by
  refine priced 50 [(4,p 0x6cd5a8a94940a49c4a4c44d1483122082),(1,p 0x366ad454a4a04a4e44d1083122082),(2,p 0x366ad454a4a04a4e3cd1083122082),(1,p 0x3662d454a4a04a4e3cb10830e1882),(1,p 0xd5ac992940d10840e1882)] ?_
  decide +kernel

theorem step19977 : Forces 14 118 10 [1,0,4,0,0,6,7,0,9,8,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step19978 : Forces 14 118 10 [1,0,4,0,0,6,7,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6ca41c520c4cf1c831a3082),(31,p 0x1b5ca41c520c4cf1c831a3082),(427,p 0x1b54a41c4a0c44d1883162882),(183,p 0x1954941c4a0c44d1883162882),(183,p 0x1554941c420c44b1483122082),(122,p 0x1554941c420c3cb1483122082),(609,p 0xaa6420e34910830e1882),(61,p 0x26421014a50e1882)] ?_
  decide +kernel

theorem step10611 : Forces 14 118 9 [1,0,4,0,0,6,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step19972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19973⟩, True.intro⟩, step19974⟩, step19975⟩, True.intro⟩, True.intro⟩, step19976⟩, step19977⟩, True.intro⟩, step19978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10612 : Forces 14 118 9 [1,0,4,0,0,6,7,0,0,0,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step4558 : Forces 14 118 8 [1,0,4,0,0,6,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10606⟩, True.intro⟩, step10607⟩, step10608⟩, True.intro⟩, True.intro⟩, step10609⟩, step10610⟩, step10611⟩, step10612⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
