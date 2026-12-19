import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28476 : Forces 14 118 11 [1,3,0,0,6,0,5,8,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step28477 : Forces 14 118 11 [1,3,10,0,6,0,5,8,0,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step28478 : Forces 14 118 11 [1,3,0,10,6,0,5,8,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(556,p 0x6db5ca4a0524e4c831439882c518828c2),(185,p 0x6db5ca4a0524e44731439882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28479 : Forces 14 118 11 [1,3,0,0,6,10,5,8,0,0,0,7,2] [] Required := by
  refine priced 9999 [(345,p 0x6db6cb4a0524e292612929134618830c2),(172,p 0x6db6ca4a0524e252612929134618830c2),(173,p 0xdb2a92940d24318818c2),(1034,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step52583 : Forces 14 118 12 [1,3,0,0,6,0,5,8,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step91777 : Forces 14 118 13 [1,3,11,0,6,0,5,8,10,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step91778 : Forces 14 118 13 [1,3,11,12,6,0,5,8,10,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step91779 : Forces 14 118 13 [1,3,11,0,6,12,5,8,10,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step91780 : Forces 14 118 13 [1,3,11,0,6,0,5,8,10,12,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a85ad24c831468a41852082902),(1,p 0xb5ac318c),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step91781 : Forces 14 118 13 [1,3,11,0,6,0,5,8,10,0,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step52584 : Forces 14 118 12 [1,3,11,0,6,0,5,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step91777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91778⟩, True.intro⟩, step91779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91780⟩, step91781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52585 : Forces 14 118 12 [1,3,0,11,6,0,5,8,10,0,0,7,2] [] Required := by
  refine priced 10003 [(513,p 0x36d9aa48b520528e4c831441882c518828c2),(513,p 0x36d96a48a520528e4c831439882c518828c2),(128,p 0x1b54a524398c24418820c2)] ?_
  decide +kernel

theorem step52586 : Forces 14 118 12 [1,3,0,0,6,11,5,8,10,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step52587 : Forces 14 118 12 [1,3,0,0,6,0,5,8,10,11,0,7,2] [] Required := by
  refine priced 40 [(3,p 0x366ad4356916b40b59c992628f2c518828c2),(1,p 0xd9ab50b5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step52588 : Forces 14 118 12 [1,3,0,0,6,0,5,8,10,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step28480 : Forces 14 118 11 [1,3,0,0,6,0,5,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step52583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52584⟩, step52585⟩, True.intro⟩, step52586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52587⟩, step52588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52589 : Forces 14 118 12 [1,3,0,0,6,0,5,8,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step52590 : Forces 14 118 12 [1,3,11,0,6,0,5,8,0,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step52591 : Forces 14 118 12 [1,3,0,11,6,0,5,8,0,10,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x366ad46cb4a0524e4c8314418834518828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad454a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step52592 : Forces 14 118 12 [1,3,0,0,6,11,5,8,0,10,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad45ca4a0524e252612928f2c518828c2),(357,p 0x1b356a2e5250292712930f2c418820c2),(357,p 0xd9ab515292812938d24418820c2),(715,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step52593 : Forces 14 118 12 [1,3,0,0,6,0,5,8,11,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step91782 : Forces 14 118 13 [1,3,0,0,6,0,5,8,0,10,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step162049 : Forces 14 118 15 [1,3,12,0,6,0,5,8,0,10,11,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step162050 : Forces 14 118 15 [1,3,12,14,6,0,5,8,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step162051 : Forces 14 118 15 [1,3,12,0,6,14,5,8,0,10,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step162052 : Forces 14 118 15 [1,3,12,0,6,0,5,8,14,10,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x44831458a41842082102)] ?_
  decide +kernel

theorem step135407 : Forces 14 118 14 [1,3,12,0,6,0,5,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step162049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162050⟩, True.intro⟩, step162051⟩, True.intro⟩, True.intro⟩, step162052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91783 : Forces 14 118 13 [1,3,12,0,6,0,5,8,0,10,11,7,2] [] Required := by
  refine advance 6 8 ?_ step135407
  decide +kernel

theorem step91784 : Forces 14 118 13 [1,3,0,12,6,0,5,8,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step91785 : Forces 14 118 13 [1,3,0,0,6,12,5,8,0,10,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step91786 : Forces 14 118 13 [1,3,0,0,6,0,5,8,12,10,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52594 : Forces 14 118 12 [1,3,0,0,6,0,5,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step91782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91783⟩, step91784⟩, True.intro⟩, step91785⟩, True.intro⟩, True.intro⟩, step91786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28481 : Forces 14 118 11 [1,3,0,0,6,0,5,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step52589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52590⟩, step52591⟩, True.intro⟩, step52592⟩, True.intro⟩, True.intro⟩, step52593⟩, True.intro⟩, step52594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52595 : Forces 14 118 12 [1,3,0,0,6,0,5,8,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step52596 : Forces 14 118 12 [1,3,11,0,6,0,5,8,0,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step52597 : Forces 14 118 12 [1,3,0,11,6,0,5,8,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step52598 : Forces 14 118 12 [1,3,0,0,6,11,5,8,0,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step52599 : Forces 14 118 12 [1,3,0,0,6,0,5,8,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91787 : Forces 14 118 13 [1,3,0,0,6,0,5,8,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step162053 : Forces 14 118 15 [1,3,12,0,6,0,5,8,0,11,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step162054 : Forces 14 118 15 [1,3,12,14,6,0,5,8,0,11,10,7,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step162055 : Forces 14 118 15 [1,3,12,0,6,14,5,8,0,11,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step186467 : Forces 14 118 19 [1,3,12,0,6,0,5,8,14,11,10,7,2] [18] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step186468 : Forces 14 118 19 [1,3,12,18,6,0,5,8,14,11,10,7,2] [] Required := by
  refine collision 2 4 9 13 30 ?_
  decide +kernel

theorem step186840 : Forces 14 118 21 [1,3,12,0,6,18,5,8,14,11,10,7,2] [20] Required := by
  refine priced 58 [(4,p 0x78c41852082902),(2,p 0x68841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step186841 : Forces 14 118 21 [1,3,12,20,6,18,5,8,14,11,10,7,2] [] Required := by
  refine collision 3 6 8 13 44 ?_
  decide +kernel

theorem step186780 : Forces 14 118 20 [1,3,12,0,6,18,5,8,14,11,10,7,2] [] Required := by
  refine splitGap ?_ step186840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186469 : Forces 14 118 19 [1,3,12,0,6,18,5,8,14,11,10,7,2] [] Required := by
  refine advance 10 13 ?_ step186780
  decide +kernel

theorem step185073 : Forces 14 118 18 [1,3,12,0,6,0,5,8,14,11,10,7,2] [] Required := by
  refine splitGap ?_ step186467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186468⟩, True.intro⟩, step186469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181105 : Forces 14 118 17 [1,3,12,0,6,0,5,8,14,11,10,7,2] [] Required := by
  refine advance 10 12 ?_ step185073
  decide +kernel

theorem step174264 : Forces 14 118 16 [1,3,12,0,6,0,5,8,14,11,10,7,2] [] Required := by
  refine advance 0 3 ?_ step181105
  decide +kernel

theorem step162056 : Forces 14 118 15 [1,3,12,0,6,0,5,8,14,11,10,7,2] [] Required := by
  refine advance 1 3 ?_ step174264
  decide +kernel

theorem step135408 : Forces 14 118 14 [1,3,12,0,6,0,5,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step162053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162054⟩, True.intro⟩, step162055⟩, True.intro⟩, True.intro⟩, step162056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91788 : Forces 14 118 13 [1,3,12,0,6,0,5,8,0,11,10,7,2] [] Required := by
  refine advance 6 8 ?_ step135408
  decide +kernel

theorem step91789 : Forces 14 118 13 [1,3,0,12,6,0,5,8,0,11,10,7,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step91790 : Forces 14 118 13 [1,3,0,0,6,12,5,8,0,11,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step91791 : Forces 14 118 13 [1,3,0,0,6,0,5,8,12,11,10,7,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step52600 : Forces 14 118 12 [1,3,0,0,6,0,5,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step91787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91788⟩, step91789⟩, True.intro⟩, step91790⟩, True.intro⟩, True.intro⟩, step91791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28482 : Forces 14 118 11 [1,3,0,0,6,0,5,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step52595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52596⟩, step52597⟩, True.intro⟩, step52598⟩, True.intro⟩, True.intro⟩, step52599⟩, step52600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15083 : Forces 14 118 10 [1,3,0,0,6,0,5,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step28476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28477⟩, step28478⟩, True.intro⟩, step28479⟩, True.intro⟩, True.intro⟩, step28480⟩, step28481⟩, step28482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7263 : Forces 14 118 9 [1,3,0,0,6,0,5,8,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15083
  decide +kernel

theorem step28483 : Forces 14 118 11 [1,3,0,0,6,0,5,0,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52601 : Forces 14 118 12 [1,3,10,0,6,0,5,0,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step52602 : Forces 14 118 12 [1,3,10,11,6,0,5,0,8,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step91792 : Forces 14 118 13 [1,3,10,0,6,11,5,0,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step91793 : Forces 14 118 13 [1,3,10,12,6,11,5,0,8,0,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step91794 : Forces 14 118 13 [1,3,10,0,6,11,5,12,8,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step91795 : Forces 14 118 13 [1,3,10,0,6,11,5,0,8,12,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290712830841478c41852082902),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step91796 : Forces 14 118 13 [1,3,10,0,6,11,5,0,8,0,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step52603 : Forces 14 118 12 [1,3,10,0,6,11,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step91792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91794⟩, True.intro⟩, step91795⟩, step91796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91797 : Forces 14 118 13 [1,3,10,0,6,0,5,11,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step91798 : Forces 14 118 13 [1,3,10,12,6,0,5,11,8,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step91799 : Forces 14 118 13 [1,3,10,0,6,12,5,11,8,0,0,7,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354916a40a51c78c41862083102),(666,p 0x1b54a5242908),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step91800 : Forces 14 118 13 [1,3,10,0,6,0,5,11,8,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step91801 : Forces 14 118 13 [1,3,10,0,6,0,5,11,8,0,12,7,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step52604 : Forces 14 118 12 [1,3,10,0,6,0,5,11,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step91797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91798⟩, True.intro⟩, step91799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91800⟩, step91801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91802 : Forces 14 118 13 [1,3,10,0,6,0,5,0,8,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step91803 : Forces 14 118 13 [1,3,10,12,6,0,5,0,8,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step174265 : Forces 14 118 16 [1,3,10,0,6,12,5,0,8,11,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174266 : Forces 14 118 16 [1,3,10,15,6,12,5,0,8,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step174267 : Forces 14 118 16 [1,3,10,0,6,12,5,15,8,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step181106 : Forces 14 118 17 [1,3,10,0,6,12,5,0,8,11,15,7,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step181107 : Forces 14 118 17 [1,3,10,16,6,12,5,0,8,11,15,7,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step181108 : Forces 14 118 17 [1,3,10,0,6,12,5,16,8,11,15,7,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step174268 : Forces 14 118 16 [1,3,10,0,6,12,5,0,8,11,15,7,2] [] Required := by
  refine splitGap ?_ step181106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162057 : Forces 14 118 15 [1,3,10,0,6,12,5,0,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step174265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174267⟩, True.intro⟩, True.intro⟩, step174268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135409 : Forces 14 118 14 [1,3,10,0,6,12,5,0,8,11,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162057
  decide +kernel

theorem step91804 : Forces 14 118 13 [1,3,10,0,6,12,5,0,8,11,0,7,2] [] Required := by
  refine advance 1 3 ?_ step135409
  decide +kernel

theorem step91805 : Forces 14 118 13 [1,3,10,0,6,0,5,12,8,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step91806 : Forces 14 118 13 [1,3,10,0,6,0,5,0,8,11,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step52605 : Forces 14 118 12 [1,3,10,0,6,0,5,0,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step91802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91803⟩, True.intro⟩, step91804⟩, True.intro⟩, step91805⟩, True.intro⟩, True.intro⟩, step91806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91807 : Forces 14 118 13 [1,3,10,0,6,0,5,0,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step91808 : Forces 14 118 13 [1,3,10,12,6,0,5,0,8,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step91809 : Forces 14 118 13 [1,3,10,0,6,12,5,0,8,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step91810 : Forces 14 118 13 [1,3,10,0,6,0,5,12,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step91811 : Forces 14 118 13 [1,3,10,0,6,0,5,0,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step52606 : Forces 14 118 12 [1,3,10,0,6,0,5,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step91807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91808⟩, True.intro⟩, step91809⟩, True.intro⟩, step91810⟩, True.intro⟩, step91811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28484 : Forces 14 118 11 [1,3,10,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step52601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52602⟩, True.intro⟩, step52603⟩, True.intro⟩, step52604⟩, True.intro⟩, step52605⟩, step52606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28485 : Forces 14 118 11 [1,3,0,10,6,0,5,0,8,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step28486 : Forces 14 118 11 [1,3,0,0,6,10,5,0,8,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e250612828f34518828c2),(1,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step52607 : Forces 14 118 12 [1,3,0,0,6,0,5,10,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step52608 : Forces 14 118 12 [1,3,11,0,6,0,5,10,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step52609 : Forces 14 118 12 [1,3,0,11,6,0,5,10,8,0,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e4c8314398834518828c2),(527,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step52610 : Forces 14 118 12 [1,3,0,0,6,11,5,10,8,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step52611 : Forces 14 118 12 [1,3,0,0,6,0,5,10,8,11,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step52612 : Forces 14 118 12 [1,3,0,0,6,0,5,10,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step28487 : Forces 14 118 11 [1,3,0,0,6,0,5,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step52607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52608⟩, step52609⟩, True.intro⟩, step52610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52611⟩, step52612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52613 : Forces 14 118 12 [1,3,0,0,6,0,5,0,8,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step91812 : Forces 14 118 13 [1,3,11,0,6,0,5,0,8,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step91813 : Forces 14 118 13 [1,3,11,12,6,0,5,0,8,10,0,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step91814 : Forces 14 118 13 [1,3,11,0,6,12,5,0,8,10,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step91815 : Forces 14 118 13 [1,3,11,0,6,0,5,12,8,10,0,7,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a45ad054931478c41852082902),(1,p 0xd9ab50d5a45ad054931478a41852082902),(1,p 0xd9ab50d5a45ad04c831478a41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902)] ?_
  decide +kernel

theorem step91816 : Forces 14 118 13 [1,3,11,0,6,0,5,0,8,10,12,7,2] [] Required := by
  refine priced 9998 [(233,p 0x2e520e4c831478a41852082902),(465,p 0x2a520e4c831478a41852082902),(232,p 0x2a520e4c831468a41852082902),(465,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step52614 : Forces 14 118 12 [1,3,11,0,6,0,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step91812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91813⟩, True.intro⟩, step91814⟩, True.intro⟩, step91815⟩, True.intro⟩, True.intro⟩, step91816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52615 : Forces 14 118 12 [1,3,0,11,6,0,5,0,8,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step52616 : Forces 14 118 12 [1,3,0,0,6,11,5,0,8,10,0,7,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435692a520e250612828f2c518828c2),(454,p 0x366ad435692a520e250610828f2c518828c2),(455,p 0x6cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step52617 : Forces 14 118 12 [1,3,0,0,6,0,5,11,8,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step52618 : Forces 14 118 12 [1,3,0,0,6,0,5,0,8,10,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step28488 : Forces 14 118 11 [1,3,0,0,6,0,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step52613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52614⟩, step52615⟩, True.intro⟩, step52616⟩, True.intro⟩, step52617⟩, True.intro⟩, True.intro⟩, step52618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52619 : Forces 14 118 12 [1,3,0,0,6,0,5,0,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step91817 : Forces 14 118 13 [1,3,11,0,6,0,5,0,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step91818 : Forces 14 118 13 [1,3,11,12,6,0,5,0,8,0,10,7,2] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4c83143988),(715,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step91819 : Forces 14 118 13 [1,3,11,0,6,12,5,0,8,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step91820 : Forces 14 118 13 [1,3,11,0,6,0,5,12,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step135410 : Forces 14 118 14 [1,3,11,0,6,0,5,0,8,12,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step135411 : Forces 14 118 14 [1,3,11,13,6,0,5,0,8,12,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step135412 : Forces 14 118 14 [1,3,11,0,6,13,5,0,8,12,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step135413 : Forces 14 118 14 [1,3,11,0,6,0,5,13,8,12,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x44831468a41852082902),(1,p 0x3c63142108)] ?_
  decide +kernel

theorem step91821 : Forces 14 118 13 [1,3,11,0,6,0,5,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step135410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135411⟩, True.intro⟩, step135412⟩, True.intro⟩, step135413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52620 : Forces 14 118 12 [1,3,11,0,6,0,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step91817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91818⟩, True.intro⟩, step91819⟩, True.intro⟩, step91820⟩, True.intro⟩, step91821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52621 : Forces 14 118 12 [1,3,0,11,6,0,5,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step52622 : Forces 14 118 12 [1,3,0,0,6,11,5,0,8,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step52623 : Forces 14 118 12 [1,3,0,0,6,0,5,11,8,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step52624 : Forces 14 118 12 [1,3,0,0,6,0,5,0,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28489 : Forces 14 118 11 [1,3,0,0,6,0,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step52619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52620⟩, step52621⟩, True.intro⟩, step52622⟩, True.intro⟩, step52623⟩, True.intro⟩, step52624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15084 : Forces 14 118 10 [1,3,0,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step28483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28484⟩, step28485⟩, True.intro⟩, step28486⟩, True.intro⟩, step28487⟩, True.intro⟩, step28488⟩, step28489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7264 : Forces 14 118 9 [1,3,0,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15084
  decide +kernel

end Pure14L118
