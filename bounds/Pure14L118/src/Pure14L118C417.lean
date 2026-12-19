import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31770 : Forces 14 118 11 [1,3,9,0,6,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step31771 : Forces 14 118 11 [1,3,9,10,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step31772 : Forces 14 118 11 [1,3,9,0,6,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x6db655290712830841478c41862083102),(370,p 0x6d54c84202108),(2963,p 0x2eaa64210)] ?_
  decide +kernel

theorem step58650 : Forces 14 118 12 [1,3,9,0,6,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step58651 : Forces 14 118 12 [1,3,9,11,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step58652 : Forces 14 118 12 [1,3,9,0,6,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step165534 : Forces 14 118 15 [1,3,9,0,6,0,8,10,11,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step165535 : Forces 14 118 15 [1,3,9,14,6,0,8,10,11,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step175947 : Forces 14 118 16 [1,3,9,0,6,14,8,10,11,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step175948 : Forces 14 118 16 [1,3,9,15,6,14,8,10,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step182119 : Forces 14 118 17 [1,3,9,0,6,14,8,10,11,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182120 : Forces 14 118 17 [1,3,9,16,6,14,8,10,11,15,0,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step182121 : Forces 14 118 17 [1,3,9,0,6,14,8,10,11,15,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step175949 : Forces 14 118 16 [1,3,9,0,6,14,8,10,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step182119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175950 : Forces 14 118 16 [1,3,9,0,6,14,8,10,11,0,15,5,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step165536 : Forces 14 118 15 [1,3,9,0,6,14,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step175947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175949⟩, step175950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175951 : Forces 14 118 16 [1,3,9,0,6,0,8,10,11,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step175952 : Forces 14 118 16 [1,3,9,15,6,0,8,10,11,14,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step175953 : Forces 14 118 16 [1,3,9,0,6,15,8,10,11,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step175954 : Forces 14 118 16 [1,3,9,0,6,0,8,10,11,14,15,5,2] [] Required := by
  refine collision 6 9 9 11 29 ?_
  decide +kernel

theorem step165537 : Forces 14 118 15 [1,3,9,0,6,0,8,10,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step175951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175952⟩, True.intro⟩, step175953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165538 : Forces 14 118 15 [1,3,9,0,6,0,8,10,11,0,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step141217 : Forces 14 118 14 [1,3,9,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step165534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165535⟩, True.intro⟩, step165536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165537⟩, step165538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100586 : Forces 14 118 13 [1,3,9,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step141217
  decide +kernel

theorem step58653 : Forces 14 118 12 [1,3,9,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step100586
  decide +kernel

theorem step58654 : Forces 14 118 12 [1,3,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x366ad454a4a04a4e44831468a41852082902),(2222,p 0x16b5894a4318c),(1111,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step58655 : Forces 14 118 12 [1,3,9,0,6,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31773 : Forces 14 118 11 [1,3,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58651⟩, True.intro⟩, step58652⟩, True.intro⟩, True.intro⟩, step58653⟩, step58654⟩, step58655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58656 : Forces 14 118 12 [1,3,9,0,6,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step58657 : Forces 14 118 12 [1,3,9,11,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step58658 : Forces 14 118 12 [1,3,9,0,6,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step165539 : Forces 14 118 15 [1,3,9,0,6,0,8,11,10,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step165540 : Forces 14 118 15 [1,3,9,14,6,0,8,11,10,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step175955 : Forces 14 118 16 [1,3,9,0,6,14,8,11,10,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step175956 : Forces 14 118 16 [1,3,9,15,6,14,8,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step182122 : Forces 14 118 17 [1,3,9,0,6,14,8,11,10,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182123 : Forces 14 118 17 [1,3,9,16,6,14,8,11,10,15,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step182124 : Forces 14 118 17 [1,3,9,0,6,14,8,11,10,15,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step175957 : Forces 14 118 16 [1,3,9,0,6,14,8,11,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step182122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175958 : Forces 14 118 16 [1,3,9,0,6,14,8,11,10,0,15,5,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step165541 : Forces 14 118 15 [1,3,9,0,6,14,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step175955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175957⟩, step175958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175959 : Forces 14 118 16 [1,3,9,0,6,0,8,11,10,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step175960 : Forces 14 118 16 [1,3,9,15,6,0,8,11,10,14,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step175961 : Forces 14 118 16 [1,3,9,0,6,15,8,11,10,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step175962 : Forces 14 118 16 [1,3,9,0,6,0,8,11,10,14,15,5,2] [] Required := by
  refine collision 6 9 9 11 29 ?_
  decide +kernel

theorem step165542 : Forces 14 118 15 [1,3,9,0,6,0,8,11,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step175959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175960⟩, True.intro⟩, step175961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165543 : Forces 14 118 15 [1,3,9,0,6,0,8,11,10,0,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step141218 : Forces 14 118 14 [1,3,9,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step165539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165540⟩, True.intro⟩, step165541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165542⟩, step165543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100587 : Forces 14 118 13 [1,3,9,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step141218
  decide +kernel

theorem step58659 : Forces 14 118 12 [1,3,9,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step100587
  decide +kernel

theorem step165544 : Forces 14 118 15 [1,3,9,0,6,0,8,0,10,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step165545 : Forces 14 118 15 [1,3,9,14,6,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a4a0e4473143188)] ?_
  decide +kernel

theorem step175963 : Forces 14 118 16 [1,3,9,0,6,14,8,0,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step175964 : Forces 14 118 16 [1,3,9,15,6,14,8,0,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step182125 : Forces 14 118 17 [1,3,9,0,6,14,8,15,10,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182126 : Forces 14 118 17 [1,3,9,16,6,14,8,15,10,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step182127 : Forces 14 118 17 [1,3,9,0,6,14,8,15,10,11,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step175965 : Forces 14 118 16 [1,3,9,0,6,14,8,15,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step182125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175966 : Forces 14 118 16 [1,3,9,0,6,14,8,0,10,11,15,5,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step165546 : Forces 14 118 15 [1,3,9,0,6,14,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step175963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175965⟩, True.intro⟩, True.intro⟩, step175966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175967 : Forces 14 118 16 [1,3,9,0,6,0,8,14,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step175968 : Forces 14 118 16 [1,3,9,15,6,0,8,14,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step175969 : Forces 14 118 16 [1,3,9,0,6,15,8,14,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step175970 : Forces 14 118 16 [1,3,9,0,6,0,8,14,10,11,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step165547 : Forces 14 118 15 [1,3,9,0,6,0,8,14,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step175967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175968⟩, True.intro⟩, step175969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165548 : Forces 14 118 15 [1,3,9,0,6,0,8,0,10,11,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step141219 : Forces 14 118 14 [1,3,9,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step165544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165545⟩, True.intro⟩, step165546⟩, True.intro⟩, step165547⟩, True.intro⟩, True.intro⟩, step165548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100588 : Forces 14 118 13 [1,3,9,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step141219
  decide +kernel

theorem step58660 : Forces 14 118 12 [1,3,9,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step100588
  decide +kernel

theorem step58661 : Forces 14 118 12 [1,3,9,0,6,0,8,0,10,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step31774 : Forces 14 118 11 [1,3,9,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58657⟩, True.intro⟩, step58658⟩, True.intro⟩, step58659⟩, True.intro⟩, step58660⟩, step58661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31775 : Forces 14 118 11 [1,3,9,0,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8baa4a0e44731468a41852082902),(2,p 0x5ad64c8420318c),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step31776 : Forces 14 118 11 [1,3,9,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine priced 10001 [(1143,p 0x36aa6420e3c731458a41842082102),(286,p 0x2eaa2420e3c63142108),(571,p 0x2a9a2420e3c63142108),(2000,p 0xaa689083863182108),(286,p 0x2a99084063182108),(571,p 0x154c8420318c)] ?_
  decide +kernel

theorem step17329 : Forces 14 118 10 [1,3,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31771⟩, True.intro⟩, step31772⟩, True.intro⟩, step31773⟩, step31774⟩, step31775⟩, step31776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31777 : Forces 14 118 11 [1,3,0,9,6,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31778 : Forces 14 118 11 [1,3,10,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step31779 : Forces 14 118 11 [1,3,0,9,6,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x6db6d72907128309414420834618830c2),(5,p 0x6db6d52907128308414420834518828c2),(1,p 0x36db6a928389418420a2c518828c2),(1,p 0x36daea928388418420a2c518828c2),(3,p 0x36aa64210)] ?_
  decide +kernel

theorem step58662 : Forces 14 118 12 [1,3,0,9,6,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step58663 : Forces 14 118 12 [1,3,11,9,6,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step100589 : Forces 14 118 13 [1,3,0,9,6,11,8,10,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step100590 : Forces 14 118 13 [1,3,12,9,6,11,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step100591 : Forces 14 118 13 [1,3,0,9,6,11,8,10,12,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step100592 : Forces 14 118 13 [1,3,0,9,6,11,8,10,0,12,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(278,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step100593 : Forces 14 118 13 [1,3,0,9,6,11,8,10,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58664 : Forces 14 118 12 [1,3,0,9,6,11,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100591⟩, step100592⟩, step100593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100594 : Forces 14 118 13 [1,3,0,9,6,0,8,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100595 : Forces 14 118 13 [1,3,12,9,6,0,8,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step100596 : Forces 14 118 13 [1,3,0,9,6,12,8,10,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step100597 : Forces 14 118 13 [1,3,0,9,6,0,8,10,11,12,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step141220 : Forces 14 118 14 [1,3,0,9,6,0,8,10,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141221 : Forces 14 118 14 [1,3,13,9,6,0,8,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141222 : Forces 14 118 14 [1,3,0,9,6,13,8,10,11,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step141223 : Forces 14 118 14 [1,3,0,9,6,0,8,10,11,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step100598 : Forces 14 118 13 [1,3,0,9,6,0,8,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step141220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141221⟩, True.intro⟩, True.intro⟩, step141222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58665 : Forces 14 118 12 [1,3,0,9,6,0,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100595⟩, True.intro⟩, True.intro⟩, step100596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100597⟩, step100598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100599 : Forces 14 118 13 [1,3,0,9,6,0,8,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100600 : Forces 14 118 13 [1,3,12,9,6,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step100601 : Forces 14 118 13 [1,3,0,9,6,12,8,10,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step100602 : Forces 14 118 13 [1,3,0,9,6,0,8,10,12,11,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step141224 : Forces 14 118 14 [1,3,0,9,6,0,8,10,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141225 : Forces 14 118 14 [1,3,13,9,6,0,8,10,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141226 : Forces 14 118 14 [1,3,0,9,6,13,8,10,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step141227 : Forces 14 118 14 [1,3,0,9,6,0,8,10,13,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step100603 : Forces 14 118 13 [1,3,0,9,6,0,8,10,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step141224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141225⟩, True.intro⟩, True.intro⟩, step141226⟩, True.intro⟩, True.intro⟩, step141227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58666 : Forces 14 118 12 [1,3,0,9,6,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100600⟩, True.intro⟩, True.intro⟩, step100601⟩, True.intro⟩, True.intro⟩, step100602⟩, True.intro⟩, step100603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58667 : Forces 14 118 12 [1,3,0,9,6,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31780 : Forces 14 118 11 [1,3,0,9,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58663⟩, True.intro⟩, True.intro⟩, step58664⟩, True.intro⟩, True.intro⟩, step58665⟩, step58666⟩, step58667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58668 : Forces 14 118 12 [1,3,0,9,6,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58669 : Forces 14 118 12 [1,3,11,9,6,0,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step58670 : Forces 14 118 12 [1,3,0,9,6,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step100604 : Forces 14 118 13 [1,3,0,9,6,0,8,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100605 : Forces 14 118 13 [1,3,12,9,6,0,8,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step100606 : Forces 14 118 13 [1,3,0,9,6,12,8,11,10,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step100607 : Forces 14 118 13 [1,3,0,9,6,0,8,11,10,12,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step100608 : Forces 14 118 13 [1,3,0,9,6,0,8,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58671 : Forces 14 118 12 [1,3,0,9,6,0,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100605⟩, True.intro⟩, True.intro⟩, step100606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100607⟩, step100608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58672 : Forces 14 118 12 [1,3,0,9,6,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step100609 : Forces 14 118 13 [1,3,0,9,6,0,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100610 : Forces 14 118 13 [1,3,12,9,6,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100611 : Forces 14 118 13 [1,3,0,9,6,12,8,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step141228 : Forces 14 118 14 [1,3,0,9,6,0,8,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141229 : Forces 14 118 14 [1,3,13,9,6,0,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step165549 : Forces 14 118 15 [1,3,0,9,6,13,8,12,10,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165550 : Forces 14 118 15 [1,3,14,9,6,13,8,12,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step165551 : Forces 14 118 15 [1,3,0,9,6,13,8,12,10,14,11,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step141230 : Forces 14 118 14 [1,3,0,9,6,13,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step165549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141231 : Forces 14 118 14 [1,3,0,9,6,0,8,12,10,13,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step100612 : Forces 14 118 13 [1,3,0,9,6,0,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step141228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141229⟩, True.intro⟩, True.intro⟩, step141230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100613 : Forces 14 118 13 [1,3,0,9,6,0,8,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58673 : Forces 14 118 12 [1,3,0,9,6,0,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step100609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100610⟩, True.intro⟩, True.intro⟩, step100611⟩, True.intro⟩, step100612⟩, True.intro⟩, step100613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31781 : Forces 14 118 11 [1,3,0,9,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58669⟩, True.intro⟩, True.intro⟩, step58670⟩, True.intro⟩, step58671⟩, True.intro⟩, step58672⟩, step58673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31782 : Forces 14 118 11 [1,3,0,9,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8daa520e4c831441882c518828c2),(445,p 0x6cd5a8daa520e44831439882c518828c2),(222,p 0x6cd5a8caa4a0e44831439882c518828c2),(222,p 0x16b588420318c)] ?_
  decide +kernel

theorem step31783 : Forces 14 118 11 [1,3,0,9,6,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step17330 : Forces 14 118 10 [1,3,0,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31778⟩, True.intro⟩, True.intro⟩, step31779⟩, True.intro⟩, step31780⟩, step31781⟩, step31782⟩, step31783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31784 : Forces 14 118 11 [1,3,0,0,6,9,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step31785 : Forces 14 118 11 [1,3,10,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x6db655290712830841478c41862083102),(370,p 0x6d54c84202108),(2963,p 0x2eaa64210)] ?_
  decide +kernel

theorem step58674 : Forces 14 118 12 [1,3,0,10,6,9,8,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step58675 : Forces 14 118 12 [1,3,11,10,6,9,8,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step58676 : Forces 14 118 12 [1,3,0,10,6,9,8,11,0,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6db2d281493894984a4a34618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step58677 : Forces 14 118 12 [1,3,0,10,6,9,8,0,11,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x36d9aa4972907128309414420834618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step100614 : Forces 14 118 13 [1,3,0,10,6,9,8,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step100615 : Forces 14 118 13 [1,3,12,10,6,9,8,0,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100616 : Forces 14 118 13 [1,3,0,10,6,9,8,12,0,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8d94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step100617 : Forces 14 118 13 [1,3,0,10,6,9,8,0,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step100618 : Forces 14 118 13 [1,3,0,10,6,9,8,0,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step58678 : Forces 14 118 12 [1,3,0,10,6,9,8,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100616⟩, step100617⟩, True.intro⟩, step100618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58679 : Forces 14 118 12 [1,3,0,10,6,9,8,0,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31786 : Forces 14 118 11 [1,3,0,10,6,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58676⟩, step58677⟩, step58678⟩, step58679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58680 : Forces 14 118 12 [1,3,0,0,6,9,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step58681 : Forces 14 118 12 [1,3,11,0,6,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step58682 : Forces 14 118 12 [1,3,0,11,6,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100619 : Forces 14 118 13 [1,3,0,0,6,9,8,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step100620 : Forces 14 118 13 [1,3,12,0,6,9,8,10,11,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100621 : Forces 14 118 13 [1,3,0,12,6,9,8,10,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step100622 : Forces 14 118 13 [1,3,0,0,6,9,8,10,11,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step100623 : Forces 14 118 13 [1,3,0,0,6,9,8,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step58683 : Forces 14 118 12 [1,3,0,0,6,9,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100620⟩, step100621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100622⟩, step100623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100624 : Forces 14 118 13 [1,3,0,0,6,9,8,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step100625 : Forces 14 118 13 [1,3,12,0,6,9,8,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100626 : Forces 14 118 13 [1,3,0,12,6,9,8,10,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step100627 : Forces 14 118 13 [1,3,0,0,6,9,8,10,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step100628 : Forces 14 118 13 [1,3,0,0,6,9,8,10,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step58684 : Forces 14 118 12 [1,3,0,0,6,9,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100625⟩, step100626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100627⟩, True.intro⟩, step100628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58685 : Forces 14 118 12 [1,3,0,0,6,9,8,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31787 : Forces 14 118 11 [1,3,0,0,6,9,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58681⟩, step58682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58683⟩, step58684⟩, step58685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58686 : Forces 14 118 12 [1,3,0,0,6,9,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step58687 : Forces 14 118 12 [1,3,11,0,6,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step58688 : Forces 14 118 12 [1,3,0,11,6,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100629 : Forces 14 118 13 [1,3,0,0,6,9,8,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step100630 : Forces 14 118 13 [1,3,12,0,6,9,8,11,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100631 : Forces 14 118 13 [1,3,0,12,6,9,8,11,10,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step141232 : Forces 14 118 14 [1,3,0,0,6,9,8,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141233 : Forces 14 118 14 [1,3,13,0,6,9,8,11,10,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step141234 : Forces 14 118 14 [1,3,0,13,6,9,8,11,10,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step165552 : Forces 14 118 15 [1,3,0,0,6,9,8,11,10,12,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xf34518828c2),(2,p 0xd24418820c2),(2,p 0x91c318818c2)] ?_
  decide +kernel

theorem step165553 : Forces 14 118 15 [1,3,14,0,6,9,8,11,10,12,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step165554 : Forces 14 118 15 [1,3,0,14,6,9,8,11,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step141235 : Forces 14 118 14 [1,3,0,0,6,9,8,11,10,12,13,5,2] [] Required := by
  refine splitGap ?_ step165552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165553⟩, step165554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100632 : Forces 14 118 13 [1,3,0,0,6,9,8,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step141232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141233⟩, step141234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100633 : Forces 14 118 13 [1,3,0,0,6,9,8,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58689 : Forces 14 118 12 [1,3,0,0,6,9,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100630⟩, step100631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100632⟩, step100633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100634 : Forces 14 118 13 [1,3,0,0,6,9,8,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step100635 : Forces 14 118 13 [1,3,12,0,6,9,8,0,10,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100636 : Forces 14 118 13 [1,3,0,12,6,9,8,0,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step141236 : Forces 14 118 14 [1,3,0,0,6,9,8,12,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141237 : Forces 14 118 14 [1,3,13,0,6,9,8,12,10,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step141238 : Forces 14 118 14 [1,3,0,13,6,9,8,12,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step141239 : Forces 14 118 14 [1,3,0,0,6,9,8,12,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100637 : Forces 14 118 13 [1,3,0,0,6,9,8,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step141236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141237⟩, step141238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100638 : Forces 14 118 13 [1,3,0,0,6,9,8,0,10,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step58690 : Forces 14 118 12 [1,3,0,0,6,9,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step100634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100635⟩, step100636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100637⟩, True.intro⟩, True.intro⟩, step100638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100639 : Forces 14 118 13 [1,3,0,0,6,9,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step100640 : Forces 14 118 13 [1,3,12,0,6,9,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100641 : Forces 14 118 13 [1,3,0,12,6,9,8,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step141240 : Forces 14 118 14 [1,3,0,0,6,9,8,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141241 : Forces 14 118 14 [1,3,13,0,6,9,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step165555 : Forces 14 118 15 [1,3,0,13,6,9,8,12,10,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165556 : Forces 14 118 15 [1,3,14,13,6,9,8,12,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step165557 : Forces 14 118 15 [1,3,0,13,6,9,8,12,10,14,11,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step141242 : Forces 14 118 14 [1,3,0,13,6,9,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step165555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141243 : Forces 14 118 14 [1,3,0,0,6,9,8,12,10,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step100642 : Forces 14 118 13 [1,3,0,0,6,9,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step141240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141241⟩, step141242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100643 : Forces 14 118 13 [1,3,0,0,6,9,8,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step58691 : Forces 14 118 12 [1,3,0,0,6,9,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step100639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100640⟩, step100641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100642⟩, True.intro⟩, step100643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31788 : Forces 14 118 11 [1,3,0,0,6,9,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58687⟩, step58688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58689⟩, True.intro⟩, step58690⟩, step58691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58692 : Forces 14 118 12 [1,3,0,0,6,9,8,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step58693 : Forces 14 118 12 [1,3,11,0,6,9,8,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step58694 : Forces 14 118 12 [1,3,0,11,6,9,8,0,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100644 : Forces 14 118 13 [1,3,0,0,6,9,8,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step100645 : Forces 14 118 13 [1,3,12,0,6,9,8,11,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141244 : Forces 14 118 14 [1,3,0,12,6,9,8,11,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141245 : Forces 14 118 14 [1,3,13,12,6,9,8,11,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step141246 : Forces 14 118 14 [1,3,0,12,6,9,8,11,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step141247 : Forces 14 118 14 [1,3,0,12,6,9,8,11,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step100646 : Forces 14 118 13 [1,3,0,12,6,9,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141246⟩, True.intro⟩, step141247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100647 : Forces 14 118 13 [1,3,0,0,6,9,8,11,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step100648 : Forces 14 118 13 [1,3,0,0,6,9,8,11,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58695 : Forces 14 118 12 [1,3,0,0,6,9,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100645⟩, step100646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100647⟩, True.intro⟩, step100648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100649 : Forces 14 118 13 [1,3,0,0,6,9,8,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step100650 : Forces 14 118 13 [1,3,12,0,6,9,8,0,11,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100651 : Forces 14 118 13 [1,3,0,12,6,9,8,0,11,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step100652 : Forces 14 118 13 [1,3,0,0,6,9,8,12,11,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step100653 : Forces 14 118 13 [1,3,0,0,6,9,8,0,11,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step58696 : Forces 14 118 12 [1,3,0,0,6,9,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step100649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100650⟩, step100651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100652⟩, True.intro⟩, True.intro⟩, step100653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58697 : Forces 14 118 12 [1,3,0,0,6,9,8,0,0,10,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step31789 : Forces 14 118 11 [1,3,0,0,6,9,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58693⟩, step58694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58695⟩, step58696⟩, True.intro⟩, step58697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31790 : Forces 14 118 11 [1,3,0,0,6,9,8,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17331 : Forces 14 118 10 [1,3,0,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31785⟩, step31786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31787⟩, step31788⟩, step31789⟩, step31790⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
