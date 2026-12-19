import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13199 : Forces 14 118 10 [1,7,0,0,4,0,6,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24852 : Forces 14 118 11 [1,7,9,0,4,0,6,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step24853 : Forces 14 118 11 [1,7,9,10,4,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step24854 : Forces 14 118 11 [1,7,9,0,4,10,6,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step24855 : Forces 14 118 11 [1,7,9,0,4,0,6,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step46116 : Forces 14 118 12 [1,7,9,0,4,0,6,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step46117 : Forces 14 118 12 [1,7,9,11,4,0,6,0,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step46118 : Forces 14 118 12 [1,7,9,0,4,11,6,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step46119 : Forces 14 118 12 [1,7,9,0,4,0,6,11,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step46120 : Forces 14 118 12 [1,7,9,0,4,0,6,0,10,11,0,2,3] [] Required := by
  refine priced 5002 [(156,p 0x366ad435692a520e4c931478a41852082902),(313,p 0x366ad435692a520e4c831478a41852082902),(156,p 0x1b316a264a0e3c73142908)] ?_
  decide +kernel

theorem step46121 : Forces 14 118 12 [1,7,9,0,4,0,6,0,10,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24856 : Forces 14 118 11 [1,7,9,0,4,0,6,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46117⟩, True.intro⟩, step46118⟩, True.intro⟩, step46119⟩, True.intro⟩, step46120⟩, step46121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46122 : Forces 14 118 12 [1,7,9,0,4,0,6,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step46123 : Forces 14 118 12 [1,7,9,11,4,0,6,0,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step46124 : Forces 14 118 12 [1,7,9,0,4,11,6,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step46125 : Forces 14 118 12 [1,7,9,0,4,0,6,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step84752 : Forces 14 118 13 [1,7,9,0,4,0,6,0,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84753 : Forces 14 118 13 [1,7,9,12,4,0,6,0,11,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step84754 : Forces 14 118 13 [1,7,9,0,4,12,6,0,11,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step131953 : Forces 14 118 14 [1,7,9,0,4,0,6,12,11,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131954 : Forces 14 118 14 [1,7,9,13,4,0,6,12,11,10,0,2,3] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step131955 : Forces 14 118 14 [1,7,9,0,4,13,6,12,11,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step131956 : Forces 14 118 14 [1,7,9,0,4,0,6,12,11,10,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84755 : Forces 14 118 13 [1,7,9,0,4,0,6,12,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step131953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131954⟩, True.intro⟩, step131955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84756 : Forces 14 118 13 [1,7,9,0,4,0,6,0,11,10,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46126 : Forces 14 118 12 [1,7,9,0,4,0,6,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step84752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84753⟩, True.intro⟩, step84754⟩, True.intro⟩, step84755⟩, True.intro⟩, True.intro⟩, step84756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46127 : Forces 14 118 12 [1,7,9,0,4,0,6,0,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24857 : Forces 14 118 11 [1,7,9,0,4,0,6,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46123⟩, True.intro⟩, step46124⟩, True.intro⟩, step46125⟩, step46126⟩, True.intro⟩, step46127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24858 : Forces 14 118 11 [1,7,9,0,4,0,6,0,0,0,10,2,3] [] Required := by
  refine priced 9998 [(370,p 0x36daa520e44831468a41852082902),(371,p 0xdaa992838f1cc5162906),(370,p 0xdaa992838f1cc5162106),(370,p 0xca6990838f1cc5162106),(1482,p 0x2a9a2420e3463142908)] ?_
  decide +kernel

theorem step13200 : Forces 14 118 10 [1,7,9,0,4,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24853⟩, True.intro⟩, step24854⟩, True.intro⟩, step24855⟩, step24856⟩, step24857⟩, step24858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13201 : Forces 14 118 10 [1,7,0,9,4,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(221,p 0xdb6dae520e4c8314418834518828c2),(294,p 0xdb6daa520e4c8314418834518828c2),(220,p 0xdb6daa520e4c8314398834518828c2),(294,p 0xdb6caa4a0e44731439882c518828c2),(74,p 0x6d54c8420318c),(294,p 0x316b264210)] ?_
  decide +kernel

theorem step13202 : Forces 14 118 10 [1,7,0,0,4,9,6,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(204,p 0xdb6db2520e29061282913c618830c2),(408,p 0xdb6daa520e250612828f34518828c2),(204,p 0xdb6aa6420e210610828d24318818c2),(408,p 0x36baa990838b1c318818c2),(409,p 0x36aaa890838b1c318818c2)] ?_
  decide +kernel

theorem step24859 : Forces 14 118 11 [1,7,0,0,4,0,6,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step46128 : Forces 14 118 12 [1,7,10,0,4,0,6,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46129 : Forces 14 118 12 [1,7,10,11,4,0,6,9,0,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step46130 : Forces 14 118 12 [1,7,10,0,4,11,6,9,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step84757 : Forces 14 118 13 [1,7,10,0,4,0,6,9,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84758 : Forces 14 118 13 [1,7,10,12,4,0,6,9,11,0,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step84759 : Forces 14 118 13 [1,7,10,0,4,12,6,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step84760 : Forces 14 118 13 [1,7,10,0,4,0,6,9,11,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step84761 : Forces 14 118 13 [1,7,10,0,4,0,6,9,11,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46131 : Forces 14 118 12 [1,7,10,0,4,0,6,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84758⟩, True.intro⟩, step84759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84760⟩, step84761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84762 : Forces 14 118 13 [1,7,10,0,4,0,6,9,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84763 : Forces 14 118 13 [1,7,10,12,4,0,6,9,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step84764 : Forces 14 118 13 [1,7,10,0,4,12,6,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step131957 : Forces 14 118 14 [1,7,10,0,4,0,6,9,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131958 : Forces 14 118 14 [1,7,10,13,4,0,6,9,12,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step131959 : Forces 14 118 14 [1,7,10,0,4,13,6,9,12,11,0,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step131960 : Forces 14 118 14 [1,7,10,0,4,0,6,9,12,11,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84765 : Forces 14 118 13 [1,7,10,0,4,0,6,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step131957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131958⟩, True.intro⟩, step131959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84766 : Forces 14 118 13 [1,7,10,0,4,0,6,9,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46132 : Forces 14 118 12 [1,7,10,0,4,0,6,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84763⟩, True.intro⟩, step84764⟩, True.intro⟩, True.intro⟩, step84765⟩, True.intro⟩, step84766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46133 : Forces 14 118 12 [1,7,10,0,4,0,6,9,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step24860 : Forces 14 118 11 [1,7,10,0,4,0,6,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46129⟩, True.intro⟩, step46130⟩, True.intro⟩, True.intro⟩, step46131⟩, step46132⟩, step46133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24861 : Forces 14 118 11 [1,7,0,10,4,0,6,9,0,0,0,2,3] [] Required := by
  refine priced 9997 [(357,p 0x6db6cc4a0524e4c9314418834518828c2),(714,p 0x6db64a4a04a4e44831439882c518828c2),(358,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step24862 : Forces 14 118 11 [1,7,0,0,4,10,6,9,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step46134 : Forces 14 118 12 [1,7,0,0,4,0,6,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step46135 : Forces 14 118 12 [1,7,11,0,4,0,6,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step46136 : Forces 14 118 12 [1,7,0,11,4,0,6,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step46137 : Forces 14 118 12 [1,7,0,0,4,11,6,9,10,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step46138 : Forces 14 118 12 [1,7,0,0,4,0,6,9,10,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step46139 : Forces 14 118 12 [1,7,0,0,4,0,6,9,10,0,11,2,3] [] Required := by
  refine priced 9999 [(417,p 0x1b354918a40a51c992628f2c518828c2),(416,p 0x1b354914a40a51c990628f2c518828c2),(625,p 0xa52878c628b1c318818c2),(209,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step24863 : Forces 14 118 11 [1,7,0,0,4,0,6,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46135⟩, step46136⟩, True.intro⟩, step46137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46138⟩, step46139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46140 : Forces 14 118 12 [1,7,0,0,4,0,6,9,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step84767 : Forces 14 118 13 [1,7,11,0,4,0,6,9,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84768 : Forces 14 118 13 [1,7,11,12,4,0,6,9,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step84769 : Forces 14 118 13 [1,7,11,0,4,12,6,9,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step84770 : Forces 14 118 13 [1,7,11,0,4,0,6,9,12,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step84771 : Forces 14 118 13 [1,7,11,0,4,0,6,9,0,10,12,2,3] [] Required := by
  refine priced 10000 [(256,p 0x6cb4a0524e44831478a41852082902),(129,p 0x5ca4a04a4e44831478a41852082902),(256,p 0x5ca4a04a4e44831468a41852082902),(1282,p 0x15252812938f1cc5162106)] ?_
  decide +kernel

theorem step46141 : Forces 14 118 12 [1,7,11,0,4,0,6,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84768⟩, True.intro⟩, step84769⟩, True.intro⟩, True.intro⟩, step84770⟩, True.intro⟩, step84771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46142 : Forces 14 118 12 [1,7,0,11,4,0,6,9,0,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step46143 : Forces 14 118 12 [1,7,0,0,4,11,6,9,0,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step46144 : Forces 14 118 12 [1,7,0,0,4,0,6,9,11,10,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step46145 : Forces 14 118 12 [1,7,0,0,4,0,6,9,0,10,11,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24864 : Forces 14 118 11 [1,7,0,0,4,0,6,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46141⟩, step46142⟩, True.intro⟩, step46143⟩, True.intro⟩, True.intro⟩, step46144⟩, True.intro⟩, step46145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24865 : Forces 14 118 11 [1,7,0,0,4,0,6,9,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step13203 : Forces 14 118 10 [1,7,0,0,4,0,6,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24860⟩, step24861⟩, True.intro⟩, step24862⟩, True.intro⟩, True.intro⟩, step24863⟩, step24864⟩, step24865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24866 : Forces 14 118 11 [1,7,0,0,4,0,6,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step46146 : Forces 14 118 12 [1,7,10,0,4,0,6,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step46147 : Forces 14 118 12 [1,7,10,11,4,0,6,0,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step46148 : Forces 14 118 12 [1,7,10,0,4,11,6,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step46149 : Forces 14 118 12 [1,7,10,0,4,0,6,11,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step46150 : Forces 14 118 12 [1,7,10,0,4,0,6,0,9,11,0,2,3] [] Required := by
  refine priced 5002 [(156,p 0x366ad435692a520e4c931478a41852082902),(313,p 0x366ad435692a520e4c831478a41852082902),(156,p 0x1b316a264a0e3c73142908)] ?_
  decide +kernel

theorem step84772 : Forces 14 118 13 [1,7,10,0,4,0,6,0,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step84773 : Forces 14 118 13 [1,7,10,12,4,0,6,0,9,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step84774 : Forces 14 118 13 [1,7,10,0,4,12,6,0,9,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step84775 : Forces 14 118 13 [1,7,10,0,4,0,6,12,9,0,11,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step84776 : Forces 14 118 13 [1,7,10,0,4,0,6,0,9,12,11,2,3] [] Required := by
  refine priced 10000 [(714,p 0x2a4a0e44831468a41852082902),(715,p 0x990838f1cc5162106),(714,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step46151 : Forces 14 118 12 [1,7,10,0,4,0,6,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step84772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84773⟩, True.intro⟩, step84774⟩, True.intro⟩, step84775⟩, True.intro⟩, step84776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24867 : Forces 14 118 11 [1,7,10,0,4,0,6,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46147⟩, True.intro⟩, step46148⟩, True.intro⟩, step46149⟩, True.intro⟩, step46150⟩, step46151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24868 : Forces 14 118 11 [1,7,0,10,4,0,6,0,9,0,0,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6db35492e520e4c8314418834518828c2),(169,p 0x6db35492e520e4c8314398834518828c2),(339,p 0x6db35492a4a0e4c8314398834518828c2),(170,p 0x6db31492a4a0e44731439882c518828c2),(508,p 0xb5ac4210)] ?_
  decide +kernel

theorem step24869 : Forces 14 118 11 [1,7,0,0,4,10,6,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x6db35492a520e250612828f34518828c2),(257,p 0x1b6ca524990838b1c318818c2),(512,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step46152 : Forces 14 118 12 [1,7,0,0,4,0,6,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step46153 : Forces 14 118 12 [1,7,11,0,4,0,6,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step46154 : Forces 14 118 12 [1,7,0,11,4,0,6,10,9,0,0,2,3] [] Required := by
  refine priced 10002 [(323,p 0x36d9aa48c520528e4c9314418834518828c2),(322,p 0x36d9aa48a520528e4c831439882c518828c2),(323,p 0x1b6cc524529044831439882c518828c2),(322,p 0x1b294a1a318a1c318818c2)] ?_
  decide +kernel

theorem step46155 : Forces 14 118 12 [1,7,0,0,4,11,6,10,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step46156 : Forces 14 118 12 [1,7,0,0,4,0,6,10,9,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step46157 : Forces 14 118 12 [1,7,0,0,4,0,6,10,9,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step24870 : Forces 14 118 11 [1,7,0,0,4,0,6,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46153⟩, step46154⟩, True.intro⟩, step46155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46156⟩, step46157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24871 : Forces 14 118 11 [1,7,0,0,4,0,6,0,9,10,0,2,3] [] Required := by
  refine priced 10000 [(465,p 0x6cd5a86ad25ca41c992628f34518828c2),(233,p 0x6cd5a86ad254a41c990628f2c518828c2),(232,p 0x6cd5a86ad254a41c990628d2c518828c2),(233,p 0x3662d44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step46158 : Forces 14 118 12 [1,7,0,0,4,0,6,0,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step131961 : Forces 14 118 14 [1,7,11,0,4,0,6,0,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step131962 : Forces 14 118 14 [1,7,11,13,4,0,6,0,9,0,10,2,3] [] Required := by
  refine priced 10002 [(1053,p 0x1b2d492a4a0e4473143188),(526,p 0x14a51321071e318a),(2105,p 0x14a508420318c)] ?_
  decide +kernel

theorem step131963 : Forces 14 118 14 [1,7,11,0,4,13,6,0,9,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step131964 : Forces 14 118 14 [1,7,11,0,4,0,6,13,9,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step131965 : Forces 14 118 14 [1,7,11,0,4,0,6,0,9,13,10,2,3] [] Required := by
  refine priced 10000 [(566,p 0x2a520e4c831478a41852082902),(189,p 0x2a520e4c731478a41842082102),(283,p 0x264a0e44731458841842082102),(94,p 0x99283911cc5162106),(377,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step84777 : Forces 14 118 13 [1,7,11,0,4,0,6,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step131961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131962⟩, True.intro⟩, step131963⟩, True.intro⟩, step131964⟩, True.intro⟩, step131965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46159 : Forces 14 118 12 [1,7,11,0,4,0,6,0,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84777
  decide +kernel

theorem step46160 : Forces 14 118 12 [1,7,0,11,4,0,6,0,9,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step46161 : Forces 14 118 12 [1,7,0,0,4,11,6,0,9,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46162 : Forces 14 118 12 [1,7,0,0,4,0,6,11,9,0,10,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b354916a40a51c992628f2c518828c2),(454,p 0x1b354914a40a51c990628f2c518828c2),(455,p 0xa52878c628b1c318818c2),(454,p 0x18c6)] ?_
  decide +kernel

theorem step46163 : Forces 14 118 12 [1,7,0,0,4,0,6,0,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24872 : Forces 14 118 11 [1,7,0,0,4,0,6,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step46158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46159⟩, step46160⟩, True.intro⟩, step46161⟩, True.intro⟩, step46162⟩, True.intro⟩, step46163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13204 : Forces 14 118 10 [1,7,0,0,4,0,6,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step24866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24867⟩, step24868⟩, True.intro⟩, step24869⟩, True.intro⟩, step24870⟩, True.intro⟩, step24871⟩, step24872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24873 : Forces 14 118 11 [1,7,0,0,4,0,6,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step46164 : Forces 14 118 12 [1,7,10,0,4,0,6,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step46165 : Forces 14 118 12 [1,7,10,11,4,0,6,0,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step46166 : Forces 14 118 12 [1,7,10,0,4,11,6,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step46167 : Forces 14 118 12 [1,7,10,0,4,0,6,11,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step46168 : Forces 14 118 12 [1,7,10,0,4,0,6,0,11,9,0,2,3] [] Required := by
  refine priced 5002 [(156,p 0x366ad435692a520e4c931478a41852082902),(313,p 0x366ad435692a520e4c831478a41852082902),(156,p 0x1b316a264a0e3c73142908)] ?_
  decide +kernel

theorem step46169 : Forces 14 118 12 [1,7,10,0,4,0,6,0,0,9,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x2a990838f18c5162106)] ?_
  decide +kernel

theorem step24874 : Forces 14 118 11 [1,7,10,0,4,0,6,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46165⟩, True.intro⟩, step46166⟩, True.intro⟩, step46167⟩, step46168⟩, True.intro⟩, step46169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24875 : Forces 14 118 11 [1,7,0,10,4,0,6,0,0,9,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8dae520e4c8314398834518828c2),(257,p 0x6cd5a8baa4a0e44831439882c518828c2),(128,p 0x6ad621081a318a)] ?_
  decide +kernel

theorem step24876 : Forces 14 118 11 [1,7,0,0,4,10,6,0,0,9,0,2,3] [] Required := by
  refine priced 10002 [(784,p 0x6cd5a8daa520e250612828f34518828c2),(392,p 0x6cd5a8aa6420e210610828b24318818c2),(99,p 0x1b356a26890838b1c318818c2)] ?_
  decide +kernel

theorem step46170 : Forces 14 118 12 [1,7,0,0,4,0,6,10,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step84778 : Forces 14 118 13 [1,7,11,0,4,0,6,10,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84779 : Forces 14 118 13 [1,7,11,12,4,0,6,10,0,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step84780 : Forces 14 118 13 [1,7,11,0,4,12,6,10,0,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step84781 : Forces 14 118 13 [1,7,11,0,4,0,6,10,12,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step84782 : Forces 14 118 13 [1,7,11,0,4,0,6,10,0,9,12,2,3] [] Required := by
  refine priced 10000 [(256,p 0x6cb4a0524e44831478a41852082902),(129,p 0x5ca4a04a4e44831478a41852082902),(256,p 0x5ca4a04a4e44831468a41852082902),(1282,p 0x15252812938f1cc5162106)] ?_
  decide +kernel

theorem step46171 : Forces 14 118 12 [1,7,11,0,4,0,6,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84779⟩, True.intro⟩, step84780⟩, True.intro⟩, True.intro⟩, step84781⟩, True.intro⟩, step84782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46172 : Forces 14 118 12 [1,7,0,11,4,0,6,10,0,9,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step46173 : Forces 14 118 12 [1,7,0,0,4,11,6,10,0,9,0,2,3] [] Required := by
  refine priced 10002 [(476,p 0x366ad46ca4a0524e252612928f34518828c2),(953,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step46174 : Forces 14 118 12 [1,7,0,0,4,0,6,10,11,9,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step46175 : Forces 14 118 12 [1,7,0,0,4,0,6,10,0,9,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step24877 : Forces 14 118 11 [1,7,0,0,4,0,6,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46171⟩, step46172⟩, True.intro⟩, step46173⟩, True.intro⟩, True.intro⟩, step46174⟩, True.intro⟩, step46175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24878 : Forces 14 118 11 [1,7,0,0,4,0,6,0,10,9,0,2,3] [] Required := by
  refine priced 10000 [(465,p 0x6cd5a86ad25ca41c992628f34518828c2),(233,p 0x6cd5a86ad254a41c990628f2c518828c2),(232,p 0x6cd5a86ad254a41c990628d2c518828c2),(233,p 0x3662d44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step24879 : Forces 14 118 11 [1,7,0,0,4,0,6,0,0,9,10,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13205 : Forces 14 118 10 [1,7,0,0,4,0,6,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step24873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24874⟩, step24875⟩, True.intro⟩, step24876⟩, True.intro⟩, step24877⟩, step24878⟩, True.intro⟩, step24879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24880 : Forces 14 118 11 [1,7,0,0,4,0,6,0,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24881 : Forces 14 118 11 [1,7,10,0,4,0,6,0,0,0,9,2,3] [] Required := by
  refine priced 9998 [(370,p 0x36daa520e44831468a41852082902),(371,p 0xdaa992838f1cc5162906),(370,p 0xdaa992838f1cc5162106),(370,p 0xca6990838f1cc5162106),(1482,p 0x2a9a2420e3463142908)] ?_
  decide +kernel

theorem step24882 : Forces 14 118 11 [1,7,0,10,4,0,6,0,0,0,9,2,3] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step24883 : Forces 14 118 11 [1,7,0,0,4,10,6,0,0,0,9,2,3] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step84783 : Forces 14 118 13 [1,7,0,0,4,0,6,10,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step84784 : Forces 14 118 13 [1,7,12,0,4,0,6,10,0,0,9,2,3] [] Required := by
  refine priced 10001 [(741,p 0x1b64a4a04a4e44831468a41852082902),(370,p 0x6d5252812938f1cc5162106),(1111,p 0xba64a503c63142908)] ?_
  decide +kernel

theorem step84785 : Forces 14 118 13 [1,7,0,12,4,0,6,10,0,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step84786 : Forces 14 118 13 [1,7,0,0,4,12,6,10,0,0,9,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step131966 : Forces 14 118 14 [1,7,0,0,4,0,6,10,12,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step131967 : Forces 14 118 14 [1,7,13,0,4,0,6,10,12,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0xd94a48f1cc5162106),(2,p 0x52943463142908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step131968 : Forces 14 118 14 [1,7,0,13,4,0,6,10,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step131969 : Forces 14 118 14 [1,7,0,0,4,13,6,10,12,0,9,2,3] [] Required := by
  refine priced 13 [(1,p 0x366a92314814a38f34518828c2),(1,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step131970 : Forces 14 118 14 [1,7,0,0,4,0,6,10,12,13,9,2,3] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step84787 : Forces 14 118 13 [1,7,0,0,4,0,6,10,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step131966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131967⟩, step131968⟩, True.intro⟩, step131969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84788 : Forces 14 118 13 [1,7,0,0,4,0,6,10,0,12,9,2,3] [] Required := by
  refine priced 10002 [(370,p 0xd96940a49c890628f2c518828c2),(371,p 0xd94940949c890628d2c518828c2),(1111,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step46176 : Forces 14 118 12 [1,7,0,0,4,0,6,10,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step84783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84784⟩, step84785⟩, True.intro⟩, step84786⟩, True.intro⟩, True.intro⟩, step84787⟩, step84788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24884 : Forces 14 118 11 [1,7,0,0,4,0,6,10,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step46176
  decide +kernel

theorem step84789 : Forces 14 118 13 [1,7,0,0,4,0,6,0,10,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step84790 : Forces 14 118 13 [1,7,12,0,4,0,6,0,10,0,9,2,3] [] Required := by
  refine priced 9999 [(645,p 0x1b35492a4a0e44831478a41852082902),(968,p 0x64a524992838f1cc5162106),(322,p 0x294a26420e3c63142908)] ?_
  decide +kernel

theorem step84791 : Forces 14 118 13 [1,7,0,12,4,0,6,0,10,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step84792 : Forces 14 118 13 [1,7,0,0,4,12,6,0,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step131971 : Forces 14 118 14 [1,7,0,0,4,0,6,12,10,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step173477 : Forces 14 118 16 [1,7,13,0,4,0,6,12,10,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step173478 : Forces 14 118 16 [1,7,13,15,4,0,6,12,10,0,9,2,3] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step173479 : Forces 14 118 16 [1,7,13,0,4,15,6,12,10,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step173480 : Forces 14 118 16 [1,7,13,0,4,0,6,12,10,15,9,2,3] [] Required := by
  refine priced 20 [(2,p 0x4c831468a41852082902),(1,p 0x3c73142908)] ?_
  decide +kernel

theorem step160208 : Forces 14 118 15 [1,7,13,0,4,0,6,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step173477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173478⟩, True.intro⟩, step173479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131972 : Forces 14 118 14 [1,7,13,0,4,0,6,12,10,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160208
  decide +kernel

theorem step131973 : Forces 14 118 14 [1,7,0,13,4,0,6,12,10,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step131974 : Forces 14 118 14 [1,7,0,0,4,13,6,12,10,0,9,2,3] [] Required := by
  refine priced 13 [(1,p 0x366a92314814a38f34518828c2),(1,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step131975 : Forces 14 118 14 [1,7,0,0,4,0,6,12,10,13,9,2,3] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step84793 : Forces 14 118 13 [1,7,0,0,4,0,6,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step131971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131972⟩, step131973⟩, True.intro⟩, step131974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84794 : Forces 14 118 13 [1,7,0,0,4,0,6,0,10,12,9,2,3] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step46177 : Forces 14 118 12 [1,7,0,0,4,0,6,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step84789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84790⟩, step84791⟩, True.intro⟩, step84792⟩, True.intro⟩, step84793⟩, True.intro⟩, step84794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24885 : Forces 14 118 11 [1,7,0,0,4,0,6,0,10,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step46177
  decide +kernel

theorem step24886 : Forces 14 118 11 [1,7,0,0,4,0,6,0,0,10,9,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13206 : Forces 14 118 10 [1,7,0,0,4,0,6,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step24880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24881⟩, step24882⟩, True.intro⟩, step24883⟩, True.intro⟩, step24884⟩, step24885⟩, step24886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6252 : Forces 14 118 9 [1,7,0,0,4,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13200⟩, step13201⟩, True.intro⟩, step13202⟩, True.intro⟩, step13203⟩, step13204⟩, step13205⟩, step13206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2657 : Forces 14 118 8 [1,7,0,0,4,0,6,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6252
  decide +kernel

end Pure14L118
