import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11229 : Forces 14 118 9 [1,0,6,0,7,0,4,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39352 : Forces 14 118 11 [1,8,6,0,7,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step39353 : Forces 14 118 11 [1,8,6,10,7,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step39354 : Forces 14 118 11 [1,8,6,0,7,10,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step39355 : Forces 14 118 11 [1,8,6,0,7,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step75132 : Forces 14 118 12 [1,8,6,0,7,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75133 : Forces 14 118 12 [1,8,6,11,7,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step75134 : Forces 14 118 12 [1,8,6,0,7,11,4,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step75135 : Forces 14 118 12 [1,8,6,0,7,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step122726 : Forces 14 118 13 [1,8,6,0,7,0,4,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122727 : Forces 14 118 13 [1,8,6,12,7,0,4,0,10,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step155498 : Forces 14 118 14 [1,8,6,0,7,12,4,0,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155499 : Forces 14 118 14 [1,8,6,13,7,12,4,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step155500 : Forces 14 118 14 [1,8,6,0,7,12,4,13,10,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step155501 : Forces 14 118 14 [1,8,6,0,7,12,4,0,10,11,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step122728 : Forces 14 118 13 [1,8,6,0,7,12,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step155498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155500⟩, True.intro⟩, True.intro⟩, step155501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155502 : Forces 14 118 14 [1,8,6,0,7,0,4,12,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155503 : Forces 14 118 14 [1,8,6,13,7,0,4,12,10,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step186694 : Forces 14 118 19 [1,8,6,0,7,13,4,12,10,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186695 : Forces 14 118 19 [1,8,6,18,7,13,4,12,10,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step186696 : Forces 14 118 19 [1,8,6,0,7,13,4,12,10,11,18,3,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step186128 : Forces 14 118 18 [1,8,6,0,7,13,4,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step186694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184263 : Forces 14 118 17 [1,8,6,0,7,13,4,12,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186128
  decide +kernel

theorem step179577 : Forces 14 118 16 [1,8,6,0,7,13,4,12,10,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184263
  decide +kernel

theorem step171203 : Forces 14 118 15 [1,8,6,0,7,13,4,12,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179577
  decide +kernel

theorem step155504 : Forces 14 118 14 [1,8,6,0,7,13,4,12,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171203
  decide +kernel

theorem step155505 : Forces 14 118 14 [1,8,6,0,7,0,4,12,10,11,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step122729 : Forces 14 118 13 [1,8,6,0,7,0,4,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step155502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155503⟩, True.intro⟩, step155504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122730 : Forces 14 118 13 [1,8,6,0,7,0,4,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75136 : Forces 14 118 12 [1,8,6,0,7,0,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step122726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122727⟩, True.intro⟩, step122728⟩, True.intro⟩, step122729⟩, True.intro⟩, True.intro⟩, step122730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75137 : Forces 14 118 12 [1,8,6,0,7,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39356 : Forces 14 118 11 [1,8,6,0,7,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75133⟩, True.intro⟩, step75134⟩, True.intro⟩, step75135⟩, True.intro⟩, step75136⟩, step75137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75138 : Forces 14 118 12 [1,8,6,0,7,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75139 : Forces 14 118 12 [1,8,6,11,7,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step75140 : Forces 14 118 12 [1,8,6,0,7,11,4,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step75141 : Forces 14 118 12 [1,8,6,0,7,0,4,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step122731 : Forces 14 118 13 [1,8,6,0,7,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122732 : Forces 14 118 13 [1,8,6,12,7,0,4,0,11,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step155506 : Forces 14 118 14 [1,8,6,0,7,12,4,0,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155507 : Forces 14 118 14 [1,8,6,13,7,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step186697 : Forces 14 118 19 [1,8,6,0,7,12,4,13,11,10,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186698 : Forces 14 118 19 [1,8,6,18,7,12,4,13,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step186699 : Forces 14 118 19 [1,8,6,0,7,12,4,13,11,10,18,3,2] [] Required := by
  refine collision 4 7 10 13 23 ?_
  decide +kernel

theorem step186129 : Forces 14 118 18 [1,8,6,0,7,12,4,13,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step186697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184264 : Forces 14 118 17 [1,8,6,0,7,12,4,13,11,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186129
  decide +kernel

theorem step179578 : Forces 14 118 16 [1,8,6,0,7,12,4,13,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184264
  decide +kernel

theorem step171204 : Forces 14 118 15 [1,8,6,0,7,12,4,13,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179578
  decide +kernel

theorem step155508 : Forces 14 118 14 [1,8,6,0,7,12,4,13,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171204
  decide +kernel

theorem step155509 : Forces 14 118 14 [1,8,6,0,7,12,4,0,11,10,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step122733 : Forces 14 118 13 [1,8,6,0,7,12,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step155506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155508⟩, True.intro⟩, True.intro⟩, step155509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155510 : Forces 14 118 14 [1,8,6,0,7,0,4,12,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155511 : Forces 14 118 14 [1,8,6,13,7,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step186700 : Forces 14 118 19 [1,8,6,0,7,13,4,12,11,10,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186701 : Forces 14 118 19 [1,8,6,18,7,13,4,12,11,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step186702 : Forces 14 118 19 [1,8,6,0,7,13,4,12,11,10,18,3,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step186130 : Forces 14 118 18 [1,8,6,0,7,13,4,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step186700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184265 : Forces 14 118 17 [1,8,6,0,7,13,4,12,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186130
  decide +kernel

theorem step179579 : Forces 14 118 16 [1,8,6,0,7,13,4,12,11,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184265
  decide +kernel

theorem step171205 : Forces 14 118 15 [1,8,6,0,7,13,4,12,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179579
  decide +kernel

theorem step155512 : Forces 14 118 14 [1,8,6,0,7,13,4,12,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171205
  decide +kernel

theorem step155513 : Forces 14 118 14 [1,8,6,0,7,0,4,12,11,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step122734 : Forces 14 118 13 [1,8,6,0,7,0,4,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step155510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155511⟩, True.intro⟩, step155512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122735 : Forces 14 118 13 [1,8,6,0,7,0,4,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75142 : Forces 14 118 12 [1,8,6,0,7,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step122731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122732⟩, True.intro⟩, step122733⟩, True.intro⟩, step122734⟩, True.intro⟩, True.intro⟩, step122735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75143 : Forces 14 118 12 [1,8,6,0,7,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39357 : Forces 14 118 11 [1,8,6,0,7,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75139⟩, True.intro⟩, step75140⟩, True.intro⟩, step75141⟩, step75142⟩, True.intro⟩, step75143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39358 : Forces 14 118 11 [1,8,6,0,7,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21092 : Forces 14 118 10 [1,8,6,0,7,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39353⟩, True.intro⟩, step39354⟩, True.intro⟩, step39355⟩, step39356⟩, step39357⟩, step39358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11230 : Forces 14 118 9 [1,8,6,0,7,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21092
  decide +kernel

theorem step11231 : Forces 14 118 9 [1,0,6,8,7,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11232 : Forces 14 118 9 [1,0,6,0,7,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step21093 : Forces 14 118 10 [1,0,6,0,7,0,4,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21094 : Forces 14 118 10 [1,9,6,0,7,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x6db54a4a0524e44831458a41842082102),(666,p 0x6db54a4a04a4e44831458a41842082102),(667,p 0x1b555252812938f18c5162106)] ?_
  decide +kernel

theorem step21095 : Forces 14 118 10 [1,0,6,9,7,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21096 : Forces 14 118 10 [1,0,6,0,7,9,4,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21097 : Forces 14 118 10 [1,0,6,0,7,0,4,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21098 : Forces 14 118 10 [1,0,6,0,7,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step21099 : Forces 14 118 10 [1,0,6,0,7,0,4,8,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step11233 : Forces 14 118 9 [1,0,6,0,7,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21094⟩, True.intro⟩, step21095⟩, True.intro⟩, step21096⟩, True.intro⟩, True.intro⟩, step21097⟩, step21098⟩, step21099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21100 : Forces 14 118 10 [1,0,6,0,7,0,4,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75144 : Forces 14 118 12 [1,9,6,0,7,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75145 : Forces 14 118 12 [1,9,6,11,7,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step75146 : Forces 14 118 12 [1,9,6,0,7,11,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step75147 : Forces 14 118 12 [1,9,6,0,7,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step122736 : Forces 14 118 13 [1,9,6,0,7,0,4,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122737 : Forces 14 118 13 [1,9,6,12,7,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step122738 : Forces 14 118 13 [1,9,6,0,7,12,4,0,8,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step122739 : Forces 14 118 13 [1,9,6,0,7,0,4,12,8,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122740 : Forces 14 118 13 [1,9,6,0,7,0,4,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75148 : Forces 14 118 12 [1,9,6,0,7,0,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step122736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122737⟩, True.intro⟩, step122738⟩, True.intro⟩, step122739⟩, True.intro⟩, True.intro⟩, step122740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75149 : Forces 14 118 12 [1,9,6,0,7,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39359 : Forces 14 118 11 [1,9,6,0,7,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step75144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75145⟩, True.intro⟩, step75146⟩, True.intro⟩, step75147⟩, True.intro⟩, step75148⟩, step75149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21101 : Forces 14 118 10 [1,9,6,0,7,0,4,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39359
  decide +kernel

theorem step21102 : Forces 14 118 10 [1,0,6,9,7,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21103 : Forces 14 118 10 [1,0,6,0,7,9,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21104 : Forces 14 118 10 [1,0,6,0,7,0,4,9,8,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21105 : Forces 14 118 10 [1,0,6,0,7,0,4,0,8,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21106 : Forces 14 118 10 [1,0,6,0,7,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step11234 : Forces 14 118 9 [1,0,6,0,7,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step21100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21101⟩, True.intro⟩, step21102⟩, True.intro⟩, step21103⟩, True.intro⟩, step21104⟩, True.intro⟩, step21105⟩, step21106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21107 : Forces 14 118 10 [1,0,6,0,7,0,4,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75150 : Forces 14 118 12 [1,9,6,0,7,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75151 : Forces 14 118 12 [1,9,6,11,7,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step75152 : Forces 14 118 12 [1,9,6,0,7,11,4,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step75153 : Forces 14 118 12 [1,9,6,0,7,0,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step122741 : Forces 14 118 13 [1,9,6,0,7,0,4,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122742 : Forces 14 118 13 [1,9,6,12,7,0,4,0,11,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step122743 : Forces 14 118 13 [1,9,6,0,7,12,4,0,11,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step122744 : Forces 14 118 13 [1,9,6,0,7,0,4,12,11,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122745 : Forces 14 118 13 [1,9,6,0,7,0,4,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75154 : Forces 14 118 12 [1,9,6,0,7,0,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step122741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122742⟩, True.intro⟩, step122743⟩, True.intro⟩, step122744⟩, True.intro⟩, True.intro⟩, step122745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75155 : Forces 14 118 12 [1,9,6,0,7,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39360 : Forces 14 118 11 [1,9,6,0,7,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75151⟩, True.intro⟩, step75152⟩, True.intro⟩, step75153⟩, step75154⟩, True.intro⟩, step75155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21108 : Forces 14 118 10 [1,9,6,0,7,0,4,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39360
  decide +kernel

theorem step21109 : Forces 14 118 10 [1,0,6,9,7,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21110 : Forces 14 118 10 [1,0,6,0,7,9,4,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8daa520e290612828f1c83162882),(666,p 0x366ad4553210710830b10830e1882)] ?_
  decide +kernel

theorem step21111 : Forces 14 118 10 [1,0,6,0,7,0,4,9,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step21112 : Forces 14 118 10 [1,0,6,0,7,0,4,0,9,8,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21113 : Forces 14 118 10 [1,0,6,0,7,0,4,0,0,8,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11235 : Forces 14 118 9 [1,0,6,0,7,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step21107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21108⟩, True.intro⟩, step21109⟩, True.intro⟩, step21110⟩, True.intro⟩, step21111⟩, step21112⟩, True.intro⟩, step21113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11236 : Forces 14 118 9 [1,0,6,0,7,0,4,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db5ca41c990628f1883162882),(681,p 0x6d54c941c78e628b14830e1882),(682,p 0x5d34c841c78c628b10830e1882),(227,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step4768 : Forces 14 118 8 [1,0,6,0,7,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11230⟩, True.intro⟩, step11231⟩, True.intro⟩, step11232⟩, True.intro⟩, step11233⟩, step11234⟩, step11235⟩, step11236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11237 : Forces 14 118 9 [1,0,6,0,0,7,4,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f1883162882),(2,p 0x1b6d554941c420c3cd1083122082),(2,p 0x36aa6990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39361 : Forces 14 118 11 [1,8,6,0,0,7,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step39362 : Forces 14 118 11 [1,8,6,10,0,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(208,p 0x1b6d554941c420c3c62902946),(834,p 0x1b6d54c941c420c3c62902946),(208,p 0xdb6aa64a0e21061e3148),(625,p 0xdaaaa64a0e21061e2948),(208,p 0x1b55344841c294a),(2084,p 0x2a4a52)] ?_
  decide +kernel

theorem step39363 : Forces 14 118 11 [1,8,6,0,10,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x6db6d5290714830941488e41872083902),(1818,p 0x1b55544841c2108),(454,p 0x1755344841c2108),(455,p 0x2a4a52)] ?_
  decide +kernel

theorem step39364 : Forces 14 118 11 [1,8,6,0,0,7,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step122746 : Forces 14 118 13 [1,8,6,0,0,7,4,0,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step122747 : Forces 14 118 13 [1,8,6,12,0,7,4,0,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb652924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step122748 : Forces 14 118 13 [1,8,6,0,12,7,4,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(606,p 0x36d9aa495290714830941478e41862083102),(152,p 0x1b54a52499083884182108),(1363,p 0xdaa529244841c2108)] ?_
  decide +kernel

theorem step122749 : Forces 14 118 13 [1,8,6,0,0,7,4,12,10,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5247922106)] ?_
  decide +kernel

theorem step155514 : Forces 14 118 14 [1,8,6,0,0,7,4,0,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step155515 : Forces 14 118 14 [1,8,6,13,0,7,4,0,10,12,0,3,2] [] Required := by
  refine priced 9997 [(370,p 0x1b356a1ab49529071283111ca40e51852882942),(1111,p 0x1b356a264a0e21061e2948),(1112,p 0x8420294a)] ?_
  decide +kernel

theorem step155516 : Forces 14 118 14 [1,8,6,0,13,7,4,0,10,12,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x1b356a1ab495290712830841478e41852082902),(1666,p 0x1ab5912107122106),(1667,p 0x4210)] ?_
  decide +kernel

theorem step155517 : Forces 14 118 14 [1,8,6,0,0,7,4,13,10,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1e68841842082102),(1,p 0xd5ac7922106),(1,p 0x162108)] ?_
  decide +kernel

theorem step155518 : Forces 14 118 14 [1,8,6,0,0,7,4,0,10,12,13,3,2] [] Required := by
  refine priced 8 [(1,p 0x26420e21061e58841842082102),(1,p 0x4c841c6922106),(1,p 0x21081a2108)] ?_
  decide +kernel

theorem step122750 : Forces 14 118 13 [1,8,6,0,0,7,4,0,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step155514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155515⟩, step155516⟩, True.intro⟩, True.intro⟩, step155517⟩, True.intro⟩, True.intro⟩, step155518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122751 : Forces 14 118 13 [1,8,6,0,0,7,4,0,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75156 : Forces 14 118 12 [1,8,6,0,0,7,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step122746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122747⟩, step122748⟩, True.intro⟩, True.intro⟩, step122749⟩, True.intro⟩, step122750⟩, step122751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39365 : Forces 14 118 11 [1,8,6,0,0,7,4,0,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step75156
  decide +kernel

theorem step122752 : Forces 14 118 13 [1,8,6,0,0,7,4,0,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step122753 : Forces 14 118 13 [1,8,6,12,0,7,4,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ab51554941c4a0c3c72902946),(834,p 0x6cd5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step122754 : Forces 14 118 13 [1,8,6,0,12,7,4,0,0,10,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad46d5290712830841478e41852082902),(833,p 0xd5acaa2420e2106122106)] ?_
  decide +kernel

theorem step122755 : Forces 14 118 13 [1,8,6,0,0,7,4,12,0,10,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad454a4a04a4e25262268a41842082102),(666,p 0x1b356a2a525025271e68841842082102),(667,p 0x6ad65494a07922106)] ?_
  decide +kernel

theorem step155519 : Forces 14 118 14 [1,8,6,0,0,7,4,0,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step155520 : Forces 14 118 14 [1,8,6,13,0,7,4,0,12,10,0,3,2] [] Required := by
  refine priced 9997 [(370,p 0x1b356a1ab49529071283111ca40e51852882942),(1111,p 0x1b356a264a0e21061e2948),(1112,p 0x8420294a)] ?_
  decide +kernel

theorem step155521 : Forces 14 118 14 [1,8,6,0,13,7,4,0,12,10,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x1b356a1ab495290712830841478e41852082902),(1666,p 0x1ab5912107122106),(1667,p 0x4210)] ?_
  decide +kernel

theorem step155522 : Forces 14 118 14 [1,8,6,0,0,7,4,13,12,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1e68841842082102),(1,p 0xd5ac7922106),(1,p 0x162108)] ?_
  decide +kernel

theorem step155523 : Forces 14 118 14 [1,8,6,0,0,7,4,0,12,10,13,3,2] [] Required := by
  refine priced 8 [(1,p 0x26420e21061e58841842082102),(1,p 0x4c841c6922106),(1,p 0x21081a2108)] ?_
  decide +kernel

theorem step122756 : Forces 14 118 13 [1,8,6,0,0,7,4,0,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step155519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155520⟩, step155521⟩, True.intro⟩, True.intro⟩, step155522⟩, True.intro⟩, True.intro⟩, step155523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122757 : Forces 14 118 13 [1,8,6,0,0,7,4,0,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75157 : Forces 14 118 12 [1,8,6,0,0,7,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step122752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122753⟩, step122754⟩, True.intro⟩, True.intro⟩, step122755⟩, step122756⟩, True.intro⟩, step122757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39366 : Forces 14 118 11 [1,8,6,0,0,7,4,0,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step75157
  decide +kernel

theorem step39367 : Forces 14 118 11 [1,8,6,0,0,7,4,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21114 : Forces 14 118 10 [1,8,6,0,0,7,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39362⟩, step39363⟩, True.intro⟩, True.intro⟩, step39364⟩, step39365⟩, step39366⟩, step39367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11238 : Forces 14 118 9 [1,8,6,0,0,7,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21114
  decide +kernel

theorem step11239 : Forces 14 118 9 [1,0,6,8,0,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0xdb6daa520e25062239481ca3162882),(357,p 0xdb6baa4a0e25061e394818a3122082),(893,p 0x6db555250710830f18a4122082),(89,p 0x6d5553250710830d14a4122082),(89,p 0xdaaa90840d14a4122082)] ?_
  decide +kernel

theorem step11240 : Forces 14 118 9 [1,0,6,0,8,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step11241 : Forces 14 118 9 [1,0,6,0,0,7,4,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step21115 : Forces 14 118 10 [1,0,6,0,0,7,4,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step122758 : Forces 14 118 13 [1,9,6,0,0,7,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step122759 : Forces 14 118 13 [1,9,6,12,0,7,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x36d9aa49529071283111ca40e51852882942),(555,p 0x6d52949264a0e21061e2948),(1111,p 0xdaa529244841c294a)] ?_
  decide +kernel

theorem step122760 : Forces 14 118 13 [1,9,6,0,12,7,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(606,p 0x36d9aa495290714830941478e41862083102),(152,p 0x1b54a52499083884182108),(1363,p 0xdaa529244841c2108)] ?_
  decide +kernel

theorem step122761 : Forces 14 118 13 [1,9,6,0,0,7,4,12,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155524 : Forces 14 118 14 [1,9,6,0,0,7,4,0,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step155525 : Forces 14 118 14 [1,9,6,13,0,7,4,0,8,12,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a1ab49529071483111ca40e51852882942),(312,p 0x6cd5a86ad254a41c4a0c3c72903146),(625,p 0x6cd5a85ad254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step155526 : Forces 14 118 14 [1,9,6,0,13,7,4,0,8,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step155527 : Forces 14 118 14 [1,9,6,0,0,7,4,13,8,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1e68841842082102),(1,p 0xd5ac7922106),(1,p 0x162108)] ?_
  decide +kernel

theorem step155528 : Forces 14 118 14 [1,9,6,0,0,7,4,0,8,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122762 : Forces 14 118 13 [1,9,6,0,0,7,4,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step155524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155525⟩, step155526⟩, True.intro⟩, True.intro⟩, step155527⟩, True.intro⟩, True.intro⟩, step155528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122763 : Forces 14 118 13 [1,9,6,0,0,7,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75158 : Forces 14 118 12 [1,9,6,0,0,7,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122759⟩, step122760⟩, True.intro⟩, True.intro⟩, step122761⟩, True.intro⟩, step122762⟩, step122763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39368 : Forces 14 118 11 [1,9,6,0,0,7,4,0,8,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step75158
  decide +kernel

theorem step21116 : Forces 14 118 10 [1,9,6,0,0,7,4,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39368
  decide +kernel

theorem step21117 : Forces 14 118 10 [1,0,6,9,0,7,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step21118 : Forces 14 118 10 [1,0,6,0,9,7,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21119 : Forces 14 118 10 [1,0,6,0,0,7,4,9,8,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step21120 : Forces 14 118 10 [1,0,6,0,0,7,4,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21121 : Forces 14 118 10 [1,0,6,0,0,7,4,0,8,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step11242 : Forces 14 118 9 [1,0,6,0,0,7,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step21115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21116⟩, True.intro⟩, step21117⟩, step21118⟩, True.intro⟩, True.intro⟩, step21119⟩, True.intro⟩, step21120⟩, step21121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21122 : Forces 14 118 10 [1,0,6,0,0,7,4,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step122764 : Forces 14 118 13 [1,9,6,0,0,7,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step122765 : Forces 14 118 13 [1,9,6,12,0,7,4,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x366ad46d529071483111ca40e51862883142),(222,p 0xd9ab51554941c420c3c62902946),(889,p 0x6cd5a8aaa4a0e21061e3148),(223,p 0x6cd5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step122766 : Forces 14 118 13 [1,9,6,0,12,7,4,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad46d5290714830841478e41852082902),(357,p 0x6cd5a8aa6420e2106122106),(358,p 0x6cb5a8aa6420e2106122106)] ?_
  decide +kernel

theorem step122767 : Forces 14 118 13 [1,9,6,0,0,7,4,12,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155529 : Forces 14 118 14 [1,9,6,0,0,7,4,0,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step155530 : Forces 14 118 14 [1,9,6,13,0,7,4,0,12,8,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a1ab49529071483111ca40e51852882942),(312,p 0x6cd5a86ad254a41c4a0c3c72903146),(625,p 0x6cd5a85ad254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step155531 : Forces 14 118 14 [1,9,6,0,13,7,4,0,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step155532 : Forces 14 118 14 [1,9,6,0,0,7,4,13,12,8,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x366ad435692278e41852082902),(3,p 0x366ad431692268a41842082102)] ?_
  decide +kernel

theorem step155533 : Forces 14 118 14 [1,9,6,0,0,7,4,0,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122768 : Forces 14 118 13 [1,9,6,0,0,7,4,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step155529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155530⟩, step155531⟩, True.intro⟩, True.intro⟩, step155532⟩, True.intro⟩, True.intro⟩, step155533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122769 : Forces 14 118 13 [1,9,6,0,0,7,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75159 : Forces 14 118 12 [1,9,6,0,0,7,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122765⟩, step122766⟩, True.intro⟩, True.intro⟩, step122767⟩, step122768⟩, True.intro⟩, step122769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39369 : Forces 14 118 11 [1,9,6,0,0,7,4,0,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step75159
  decide +kernel

theorem step21123 : Forces 14 118 10 [1,9,6,0,0,7,4,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39369
  decide +kernel

theorem step21124 : Forces 14 118 10 [1,0,6,9,0,7,4,0,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step21125 : Forces 14 118 10 [1,0,6,0,9,7,4,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step21126 : Forces 14 118 10 [1,0,6,0,0,7,4,9,0,8,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21127 : Forces 14 118 10 [1,0,6,0,0,7,4,0,9,8,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21128 : Forces 14 118 10 [1,0,6,0,0,7,4,0,0,8,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c4a0c44f1483162882),(357,p 0x154c941c420c3cb1083122082),(358,p 0x154c941c420c3cb10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11243 : Forces 14 118 9 [1,0,6,0,0,7,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step21122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21123⟩, True.intro⟩, step21124⟩, step21125⟩, True.intro⟩, True.intro⟩, step21126⟩, step21127⟩, True.intro⟩, step21128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11244 : Forces 14 118 9 [1,0,6,0,0,7,4,0,0,0,8,3,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step4769 : Forces 14 118 8 [1,0,6,0,0,7,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11238⟩, True.intro⟩, step11239⟩, step11240⟩, True.intro⟩, True.intro⟩, step11241⟩, step11242⟩, step11243⟩, step11244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4770 : Forces 14 118 8 [1,0,6,0,0,0,4,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(102,p 0x1b6db31281493934cf1883162882),(102,p 0x1b6d7292814939344d1483162882),(204,p 0x1b6d7292814939344b1483122082),(816,p 0x1b6d5292812939144b1483122082),(103,p 0x1b6d529281293913cb1483122082),(408,p 0x1b555252812938f34b10830e1882)] ?_
  decide +kernel

end Pure14L118
