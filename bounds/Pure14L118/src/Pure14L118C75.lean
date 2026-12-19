import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2582 : Forces 14 118 8 [1,0,4,0,0,0,6,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f1883162882),(2,p 0x36daaa9283913cd1083122082),(2,p 0xdaa9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2583 : Forces 14 118 8 [1,7,4,0,0,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(388,p 0x1b6db54a41c9a278c41852082902),(620,p 0x1b6d554941c89e58a41842082102),(77,p 0x1b6d54c841c89e58a41842082102),(775,p 0x6d555321071e6922106),(156,p 0x55321081e294a),(310,p 0x5494a4294a)] ?_
  decide +kernel

theorem step2584 : Forces 14 118 8 [1,0,4,7,0,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6db5ca41c9a2394818a3162882),(288,p 0x1b6d554941c89e314814a3122082),(385,p 0xdb6aaa4a0e44f18a4122082),(288,p 0xdaaaa6420e3cd14a4122082),(96,p 0x36aa6990838f18a50e1882)] ?_
  decide +kernel

theorem step6181 : Forces 14 118 9 [1,0,4,0,7,0,6,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24444 : Forces 14 118 11 [1,8,4,0,7,0,6,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step24445 : Forces 14 118 11 [1,8,4,10,7,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step24446 : Forces 14 118 11 [1,8,4,0,7,10,6,0,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6d55532107162106)] ?_
  decide +kernel

theorem step24447 : Forces 14 118 11 [1,8,4,0,7,0,6,10,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0x6db54a4a04a4e44731458a41842082102),(667,p 0x1b555252812938f1cc5162106),(667,p 0x5494a4318c)] ?_
  decide +kernel

theorem step45254 : Forces 14 118 12 [1,8,4,0,7,0,6,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step45255 : Forces 14 118 12 [1,8,4,11,7,0,6,0,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step45256 : Forces 14 118 12 [1,8,4,0,7,11,6,0,10,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa495290712830841478c41852082902),(769,p 0x36a94a4932107122106),(385,p 0x64a5284210),(385,p 0xa5284210)] ?_
  decide +kernel

theorem step159847 : Forces 14 118 15 [1,8,4,0,7,0,6,11,10,0,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step159848 : Forces 14 118 15 [1,8,4,14,7,0,6,11,10,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step159849 : Forces 14 118 15 [1,8,4,0,7,14,6,11,10,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step173344 : Forces 14 118 16 [1,8,4,0,7,0,6,11,10,14,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173345 : Forces 14 118 16 [1,8,4,15,7,0,6,11,10,14,0,2,3] [] Required := by
  refine collision 0 5 7 10 35 ?_
  decide +kernel

theorem step173346 : Forces 14 118 16 [1,8,4,0,7,15,6,11,10,14,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step173347 : Forces 14 118 16 [1,8,4,0,7,0,6,11,10,14,15,2,3] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step159850 : Forces 14 118 15 [1,8,4,0,7,0,6,11,10,14,0,2,3] [] Required := by
  refine splitGap ?_ step173344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173345⟩, True.intro⟩, step173346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159851 : Forces 14 118 15 [1,8,4,0,7,0,6,11,10,0,14,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step131306 : Forces 14 118 14 [1,8,4,0,7,0,6,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step159847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159848⟩, True.intro⟩, step159849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159850⟩, step159851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83797 : Forces 14 118 13 [1,8,4,0,7,0,6,11,10,0,0,2,3] [] Required := by
  refine advance 0 3 ?_ step131306
  decide +kernel

theorem step45257 : Forces 14 118 12 [1,8,4,0,7,0,6,11,10,0,0,2,3] [] Required := by
  refine advance 1 3 ?_ step83797
  decide +kernel

theorem step45258 : Forces 14 118 12 [1,8,4,0,7,0,6,0,10,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e4c831468c41852082902),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step45259 : Forces 14 118 12 [1,8,4,0,7,0,6,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step24448 : Forces 14 118 11 [1,8,4,0,7,0,6,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45255⟩, True.intro⟩, step45256⟩, True.intro⟩, step45257⟩, True.intro⟩, step45258⟩, step45259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24449 : Forces 14 118 11 [1,8,4,0,7,0,6,0,0,10,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8daa520e4c831468c41852082902),(1,p 0x6cd5a8aa64a0e44731458a41842082102),(1,p 0x5ad64c8420318c),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step24450 : Forces 14 118 11 [1,8,4,0,7,0,6,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step13046 : Forces 14 118 10 [1,8,4,0,7,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24445⟩, True.intro⟩, step24446⟩, True.intro⟩, step24447⟩, step24448⟩, step24449⟩, step24450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6182 : Forces 14 118 9 [1,8,4,0,7,0,6,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13046
  decide +kernel

theorem step6183 : Forces 14 118 9 [1,0,4,8,7,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6184 : Forces 14 118 9 [1,0,4,0,7,8,6,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(161,p 0xdb6db2520e29061482911c831e3882),(162,p 0xdb6dae520e290612828f1c831a3082),(129,p 0xdb6dae520e250610828f1883162882),(161,p 0xdb6daa520e250610828f1883162882),(387,p 0x6d9553210710830b10830e1882),(65,p 0xdaaaa6420e10840e1882),(516,p 0xdaaaa2420e10840e1882),(64,p 0xdaa9a2420e10840e1882)] ?_
  decide +kernel

theorem step6185 : Forces 14 118 9 [1,0,4,0,7,0,6,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(385,p 0xdb6d94940a49c990628d1883162882),(384,p 0xdb6c94940a49c990628d1483162882),(385,p 0xdb6a94940949c890628b1483122082),(384,p 0x1b55325281e318a10840e1882)] ?_
  decide +kernel

theorem step6186 : Forces 14 118 9 [1,0,4,0,7,0,6,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0xdb66a9254a41c990628d1883162882),(477,p 0xd94a51321071e318a10840e1882)] ?_
  decide +kernel

theorem step6187 : Forces 14 118 9 [1,0,4,0,7,0,6,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c990628f1883162882),(666,p 0xd9ab51554941c88e628b14830e1882)] ?_
  decide +kernel

theorem step6188 : Forces 14 118 9 [1,0,4,0,7,0,6,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(652,p 0x6db5ca41c990628f1883162882),(218,p 0x6d54c941c78e628b1483122082),(217,p 0x6d54c841c78c628b10830e1882),(109,p 0x5534c841c78c628b10830e1882),(543,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step2585 : Forces 14 118 8 [1,0,4,0,7,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6182⟩, True.intro⟩, step6183⟩, True.intro⟩, step6184⟩, True.intro⟩, step6185⟩, step6186⟩, step6187⟩, step6188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2586 : Forces 14 118 8 [1,0,4,0,0,7,6,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b6db54a41c520c44f1c83162882),(263,p 0x1b6d554941c420c3cb1483122082),(264,p 0x1b6554c841c420c3c910830e1882),(526,p 0xdaaaa6420e34910830e1882),(263,p 0xdaaaa2420e34910830e1882)] ?_
  decide +kernel

theorem step2587 : Forces 14 118 8 [1,0,4,0,0,0,6,7,0,0,0,2,3] [] Required := by
  refine priced 10002 [(146,p 0x1b6db2d2814939344f1883162882),(97,p 0x1b6d9292814939344d1483162882),(437,p 0x1b6d5292814939344d1483122082),(97,p 0x1b6d5292814939344b1483122082),(485,p 0x1b6d529281293913cb1483122082),(194,p 0x1b5d5252812938f34910830e1882),(292,p 0xdaa992940f2c910830e1882)] ?_
  decide +kernel

theorem step2588 : Forces 14 118 8 [1,0,4,0,0,0,6,0,7,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1b6cd524a94839344d1883162882),(834,p 0x1b54a524990838f34910830e1882)] ?_
  decide +kernel

theorem step2589 : Forces 14 118 8 [1,0,4,0,0,0,6,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(682,p 0x1b356a36a94839344d1883162882),(454,p 0x1b356a2aa9283913cb1483122082),(228,p 0x1b316a2a99083913c910830e1882),(227,p 0x990840f14a50e1882)] ?_
  decide +kernel

theorem step2590 : Forces 14 118 8 [1,0,4,0,0,0,6,0,0,0,7,2,3] [] Required := by
  refine priced 10000 [(642,p 0xdb6b94839344f1883162882),(67,p 0xdb6a9283913cd1883122082),(68,p 0xdaa99283913cb1483122082),(101,p 0xdaa990838f34b10830e1882),(642,p 0xba6990838f34910830e1882),(203,p 0xaa6990838d34910830e1882),(135,p 0x12948d14a50a1082)] ?_
  decide +kernel

theorem step1375 : Forces 14 118 7 [1,0,4,0,0,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2583⟩, True.intro⟩, step2584⟩, step2585⟩, step2586⟩, True.intro⟩, step2587⟩, step2588⟩, step2589⟩, step2590⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
