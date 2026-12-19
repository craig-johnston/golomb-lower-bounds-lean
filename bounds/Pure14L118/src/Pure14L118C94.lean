import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6236 : Forces 14 118 9 [1,0,6,0,4,0,7,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24838 : Forces 14 118 11 [1,8,6,0,4,0,7,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step24839 : Forces 14 118 11 [1,8,6,10,4,0,7,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step24840 : Forces 14 118 11 [1,8,6,0,4,10,7,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step46080 : Forces 14 118 12 [1,8,6,0,4,0,7,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46081 : Forces 14 118 12 [1,8,6,11,4,0,7,10,0,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step46082 : Forces 14 118 12 [1,8,6,0,4,11,7,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84707 : Forces 14 118 13 [1,8,6,0,4,0,7,10,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84708 : Forces 14 118 13 [1,8,6,12,4,0,7,10,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step84709 : Forces 14 118 13 [1,8,6,0,4,12,7,10,11,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x6ca5282108),(833,p 0x5294)] ?_
  decide +kernel

theorem step131925 : Forces 14 118 14 [1,8,6,0,4,0,7,10,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131926 : Forces 14 118 14 [1,8,6,13,4,0,7,10,11,12,0,2,3] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step131927 : Forces 14 118 14 [1,8,6,0,4,13,7,10,11,12,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step131928 : Forces 14 118 14 [1,8,6,0,4,0,7,10,11,12,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84710 : Forces 14 118 13 [1,8,6,0,4,0,7,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131926⟩, True.intro⟩, step131927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84711 : Forces 14 118 13 [1,8,6,0,4,0,7,10,11,0,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step46083 : Forces 14 118 12 [1,8,6,0,4,0,7,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84708⟩, True.intro⟩, step84709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84710⟩, step84711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84712 : Forces 14 118 13 [1,8,6,0,4,0,7,10,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84713 : Forces 14 118 13 [1,8,6,12,4,0,7,10,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step84714 : Forces 14 118 13 [1,8,6,0,4,12,7,10,0,11,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x1b356a365250292712930949478c41852082902),(2,p 0xd9ab519292814938949878c41852082902),(4,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step131929 : Forces 14 118 14 [1,8,6,0,4,0,7,10,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131930 : Forces 14 118 14 [1,8,6,13,4,0,7,10,12,11,0,2,3] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step131931 : Forces 14 118 14 [1,8,6,0,4,13,7,10,12,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step131932 : Forces 14 118 14 [1,8,6,0,4,0,7,10,12,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84715 : Forces 14 118 13 [1,8,6,0,4,0,7,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step131929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131930⟩, True.intro⟩, step131931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84716 : Forces 14 118 13 [1,8,6,0,4,0,7,10,0,11,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step46084 : Forces 14 118 12 [1,8,6,0,4,0,7,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84713⟩, True.intro⟩, step84714⟩, True.intro⟩, True.intro⟩, step84715⟩, True.intro⟩, step84716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46085 : Forces 14 118 12 [1,8,6,0,4,0,7,10,0,0,11,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1b6ca4a0524e44831468a41852082902),(2000,p 0x2a4a523463142908),(1333,p 0x5494a4318c)] ?_
  decide +kernel

theorem step24841 : Forces 14 118 11 [1,8,6,0,4,0,7,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46081⟩, True.intro⟩, step46082⟩, True.intro⟩, True.intro⟩, step46083⟩, step46084⟩, step46085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46086 : Forces 14 118 12 [1,8,6,0,4,0,7,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step46087 : Forces 14 118 12 [1,8,6,11,4,0,7,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step46088 : Forces 14 118 12 [1,8,6,0,4,11,7,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84717 : Forces 14 118 13 [1,8,6,0,4,0,7,11,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84718 : Forces 14 118 13 [1,8,6,12,4,0,7,11,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step84719 : Forces 14 118 13 [1,8,6,0,4,12,7,11,10,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x6ca5282108),(833,p 0x5294)] ?_
  decide +kernel

theorem step84720 : Forces 14 118 13 [1,8,6,0,4,0,7,11,10,12,0,2,3] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad24c931478c41852082902),(667,p 0x6cd5a86ad24c831468a41852082902),(333,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step84721 : Forces 14 118 13 [1,8,6,0,4,0,7,11,10,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46089 : Forces 14 118 12 [1,8,6,0,4,0,7,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84718⟩, True.intro⟩, step84719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84720⟩, step84721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46090 : Forces 14 118 12 [1,8,6,0,4,0,7,0,10,11,0,2,3] [] Required := by
  refine priced 9999 [(333,p 0x366ad435692a520e4c831478c41852082902),(667,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step46091 : Forces 14 118 12 [1,8,6,0,4,0,7,0,10,0,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e44831468a41852082902),(1539,p 0x15294926420e3c63142908)] ?_
  decide +kernel

theorem step24842 : Forces 14 118 11 [1,8,6,0,4,0,7,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46087⟩, True.intro⟩, step46088⟩, True.intro⟩, step46089⟩, True.intro⟩, step46090⟩, step46091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46092 : Forces 14 118 12 [1,8,6,0,4,0,7,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step46093 : Forces 14 118 12 [1,8,6,11,4,0,7,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step46094 : Forces 14 118 12 [1,8,6,0,4,11,7,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84722 : Forces 14 118 13 [1,8,6,0,4,0,7,11,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84723 : Forces 14 118 13 [1,8,6,12,4,0,7,11,0,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step131933 : Forces 14 118 14 [1,8,6,0,4,12,7,11,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131934 : Forces 14 118 14 [1,8,6,13,4,12,7,11,0,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step131935 : Forces 14 118 14 [1,8,6,0,4,12,7,11,13,10,0,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step131936 : Forces 14 118 14 [1,8,6,0,4,12,7,11,0,10,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84724 : Forces 14 118 13 [1,8,6,0,4,12,7,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step131933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131935⟩, True.intro⟩, step131936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131937 : Forces 14 118 14 [1,8,6,0,4,0,7,11,12,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131938 : Forces 14 118 14 [1,8,6,13,4,0,7,11,12,10,0,2,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step180558 : Forces 14 118 17 [1,8,6,0,4,13,7,11,12,10,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180559 : Forces 14 118 17 [1,8,6,16,4,13,7,11,12,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step180560 : Forces 14 118 17 [1,8,6,0,4,13,7,11,12,10,16,2,3] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step173475 : Forces 14 118 16 [1,8,6,0,4,13,7,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step180558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160206 : Forces 14 118 15 [1,8,6,0,4,13,7,11,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173475
  decide +kernel

theorem step131939 : Forces 14 118 14 [1,8,6,0,4,13,7,11,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160206
  decide +kernel

theorem step131940 : Forces 14 118 14 [1,8,6,0,4,0,7,11,12,10,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84725 : Forces 14 118 13 [1,8,6,0,4,0,7,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step131937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131938⟩, True.intro⟩, step131939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84726 : Forces 14 118 13 [1,8,6,0,4,0,7,11,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46095 : Forces 14 118 12 [1,8,6,0,4,0,7,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84723⟩, True.intro⟩, step84724⟩, True.intro⟩, True.intro⟩, step84725⟩, True.intro⟩, step84726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84727 : Forces 14 118 13 [1,8,6,0,4,0,7,0,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84728 : Forces 14 118 13 [1,8,6,12,4,0,7,0,11,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step84729 : Forces 14 118 13 [1,8,6,0,4,12,7,0,11,10,0,2,3] [] Required := by
  refine priced 10001 [(811,p 0x1b356a1ab495290712830841478c41852082902),(540,p 0x3662d44c841c2908),(1081,p 0x4210)] ?_
  decide +kernel

theorem step84730 : Forces 14 118 13 [1,8,6,0,4,0,7,12,11,10,0,2,3] [] Required := by
  refine priced 5001 [(128,p 0x6cd5a86ad24c931478c41852082902),(385,p 0x6cd5a86ad24c831468a41852082902),(128,p 0x6ad63c73142108)] ?_
  decide +kernel

theorem step84731 : Forces 14 118 13 [1,8,6,0,4,0,7,0,11,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46096 : Forces 14 118 12 [1,8,6,0,4,0,7,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step84727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84728⟩, True.intro⟩, step84729⟩, True.intro⟩, step84730⟩, True.intro⟩, True.intro⟩, step84731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46097 : Forces 14 118 12 [1,8,6,0,4,0,7,0,0,10,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x2a990838f18c5162106)] ?_
  decide +kernel

theorem step24843 : Forces 14 118 11 [1,8,6,0,4,0,7,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46093⟩, True.intro⟩, step46094⟩, True.intro⟩, step46095⟩, step46096⟩, True.intro⟩, step46097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24844 : Forces 14 118 11 [1,8,6,0,4,0,7,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13183 : Forces 14 118 10 [1,8,6,0,4,0,7,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24839⟩, True.intro⟩, step24840⟩, True.intro⟩, step24841⟩, step24842⟩, step24843⟩, step24844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6237 : Forces 14 118 9 [1,8,6,0,4,0,7,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13183
  decide +kernel

theorem step6238 : Forces 14 118 9 [1,0,6,8,4,0,7,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6239 : Forces 14 118 9 [1,0,6,0,4,8,7,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(161,p 0xdb6db2520e29061482911c831e3882),(162,p 0xdb6dae520e290612828f1c831a3082),(129,p 0xdb6dae520e250610828f1883162882),(161,p 0xdb6daa520e250610828f1883162882),(387,p 0x6d9553210710830b10830e1882),(65,p 0xdaaaa6420e10840e1882),(516,p 0xdaaaa2420e10840e1882),(64,p 0xdaa9a2420e10840e1882)] ?_
  decide +kernel

theorem step13184 : Forces 14 118 10 [1,0,6,0,4,0,7,8,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13185 : Forces 14 118 10 [1,9,6,0,4,0,7,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step13186 : Forces 14 118 10 [1,0,6,9,4,0,7,8,0,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step13187 : Forces 14 118 10 [1,0,6,0,4,9,7,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(189,p 0x36db65250292712930f1483162882),(377,p 0x36db25250292712930f1483162882),(189,p 0x36db25250292712930f1483122082),(94,p 0x1b6d5252812938b1083122082),(189,p 0x1b655252812938b1083122082),(377,p 0x1b655252812938b10830e1882),(94,p 0x1b5d5252812938b10830e1882),(378,p 0xa1082)] ?_
  decide +kernel

theorem step13188 : Forces 14 118 10 [1,0,6,0,4,0,7,8,9,0,0,2,3] [] Required := by
  refine priced 10000 [(45,p 0x6db354918a40a51c99262911c831a3082),(717,p 0x6db354918a40a51c992628f1883162882),(45,p 0x6db354914a40a51c992628f1883162882),(135,p 0x6ca52878c628b10830e1882),(134,p 0x6ca52868c628b10830e1882),(135,p 0x1b294a1a318a10840e1882)] ?_
  decide +kernel

theorem step13189 : Forces 14 118 10 [1,0,6,0,4,0,7,8,0,9,0,2,3] [] Required := by
  refine priced 9999 [(660,p 0x6cd5a8d96940a49c990628f1883162882),(95,p 0x6cd5a8a94940a49c890628d1483162882),(377,p 0x6cd5a8a94940949c890628b14830e1882),(94,p 0x366ad45494a088e628b14830e1882)] ?_
  decide +kernel

theorem step13190 : Forces 14 118 10 [1,0,6,0,4,0,7,8,0,0,9,2,3] [] Required := by
  refine priced 10002 [(185,p 0x36d98940a49c990628f1883162882),(278,p 0x36d96940a49c990628f1883162882),(93,p 0x36c94940949c890628d1483162882),(648,p 0x36a92940949c88e628b14830e1882),(740,p 0x55325281a318a14840e1882)] ?_
  decide +kernel

theorem step6240 : Forces 14 118 9 [1,0,6,0,4,0,7,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13185⟩, True.intro⟩, step13186⟩, True.intro⟩, step13187⟩, True.intro⟩, True.intro⟩, step13188⟩, step13189⟩, step13190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6241 : Forces 14 118 9 [1,0,6,0,4,0,7,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xdb66a925ca41c992628f1883162882),(666,p 0xdb252924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step6242 : Forces 14 118 9 [1,0,6,0,4,0,7,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c990628f1883162882),(666,p 0xd9ab51554941c88e628b14830e1882)] ?_
  decide +kernel

theorem step6243 : Forces 14 118 9 [1,0,6,0,4,0,7,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(652,p 0x6db5ca41c990628f1883162882),(218,p 0x6d54c941c78e628b1483122082),(217,p 0x6d54c841c78c628b10830e1882),(109,p 0x5534c841c78c628b10830e1882),(543,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step2651 : Forces 14 118 8 [1,0,6,0,4,0,7,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6237⟩, True.intro⟩, step6238⟩, True.intro⟩, step6239⟩, True.intro⟩, step6240⟩, step6241⟩, step6242⟩, step6243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6244 : Forces 14 118 9 [1,0,6,0,4,0,0,7,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24845 : Forces 14 118 11 [1,8,6,0,4,0,0,7,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step24846 : Forces 14 118 11 [1,8,6,10,4,0,0,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step24847 : Forces 14 118 11 [1,8,6,0,4,10,0,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step46098 : Forces 14 118 12 [1,8,6,0,4,0,10,7,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46099 : Forces 14 118 12 [1,8,6,11,4,0,10,7,0,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step46100 : Forces 14 118 12 [1,8,6,0,4,11,10,7,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84732 : Forces 14 118 13 [1,8,6,0,4,0,10,7,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84733 : Forces 14 118 13 [1,8,6,12,4,0,10,7,11,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step84734 : Forces 14 118 13 [1,8,6,0,4,12,10,7,11,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x6ca5282108),(833,p 0x5294)] ?_
  decide +kernel

theorem step84735 : Forces 14 118 13 [1,8,6,0,4,0,10,7,11,12,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step84736 : Forces 14 118 13 [1,8,6,0,4,0,10,7,11,0,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step46101 : Forces 14 118 12 [1,8,6,0,4,0,10,7,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84733⟩, True.intro⟩, step84734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84735⟩, step84736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84737 : Forces 14 118 13 [1,8,6,0,4,0,10,7,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84738 : Forces 14 118 13 [1,8,6,12,4,0,10,7,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131941 : Forces 14 118 14 [1,8,6,0,4,12,10,7,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131942 : Forces 14 118 14 [1,8,6,13,4,12,10,7,0,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step186358 : Forces 14 118 19 [1,8,6,0,4,12,10,7,13,11,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186359 : Forces 14 118 19 [1,8,6,18,4,12,10,7,13,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step186360 : Forces 14 118 19 [1,8,6,0,4,12,10,7,13,11,18,2,3] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step184847 : Forces 14 118 18 [1,8,6,0,4,12,10,7,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step186358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180561 : Forces 14 118 17 [1,8,6,0,4,12,10,7,13,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step184847
  decide +kernel

theorem step173476 : Forces 14 118 16 [1,8,6,0,4,12,10,7,13,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180561
  decide +kernel

theorem step160207 : Forces 14 118 15 [1,8,6,0,4,12,10,7,13,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173476
  decide +kernel

theorem step131943 : Forces 14 118 14 [1,8,6,0,4,12,10,7,13,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160207
  decide +kernel

theorem step131944 : Forces 14 118 14 [1,8,6,0,4,12,10,7,0,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84739 : Forces 14 118 13 [1,8,6,0,4,12,10,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step131941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131943⟩, True.intro⟩, step131944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131945 : Forces 14 118 14 [1,8,6,0,4,0,10,7,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131946 : Forces 14 118 14 [1,8,6,13,4,0,10,7,12,11,0,2,3] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step131947 : Forces 14 118 14 [1,8,6,0,4,13,10,7,12,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131948 : Forces 14 118 14 [1,8,6,0,4,0,10,7,12,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84740 : Forces 14 118 13 [1,8,6,0,4,0,10,7,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step131945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131946⟩, True.intro⟩, step131947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84741 : Forces 14 118 13 [1,8,6,0,4,0,10,7,0,11,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step46102 : Forces 14 118 12 [1,8,6,0,4,0,10,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84738⟩, True.intro⟩, step84739⟩, True.intro⟩, True.intro⟩, step84740⟩, True.intro⟩, step84741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46103 : Forces 14 118 12 [1,8,6,0,4,0,10,7,0,0,11,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1b6ca4a0524e44831468a41852082902),(2000,p 0x2a4a523463142908),(1333,p 0x5494a4318c)] ?_
  decide +kernel

theorem step24848 : Forces 14 118 11 [1,8,6,0,4,0,10,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46099⟩, True.intro⟩, step46100⟩, True.intro⟩, True.intro⟩, step46101⟩, step46102⟩, step46103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46104 : Forces 14 118 12 [1,8,6,0,4,0,0,7,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step46105 : Forces 14 118 12 [1,8,6,11,4,0,0,7,10,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step46106 : Forces 14 118 12 [1,8,6,0,4,11,0,7,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84742 : Forces 14 118 13 [1,8,6,0,4,0,11,7,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84743 : Forces 14 118 13 [1,8,6,12,4,0,11,7,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step84744 : Forces 14 118 13 [1,8,6,0,4,12,11,7,10,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0x6db354916a40a51c78c41852082902),(217,p 0x6ca5282108)] ?_
  decide +kernel

theorem step84745 : Forces 14 118 13 [1,8,6,0,4,0,11,7,10,12,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step84746 : Forces 14 118 13 [1,8,6,0,4,0,11,7,10,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step46107 : Forces 14 118 12 [1,8,6,0,4,0,11,7,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84743⟩, True.intro⟩, step84744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84745⟩, step84746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46108 : Forces 14 118 12 [1,8,6,0,4,0,0,7,10,11,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x366ad4356918b4154c931478c41852082902)] ?_
  decide +kernel

theorem step46109 : Forces 14 118 12 [1,8,6,0,4,0,0,7,10,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x32529244d18c5162106),(1,p 0x529444d18c5162106),(1,p 0x14a5113463142908),(2,p 0x294a1e318c)] ?_
  decide +kernel

theorem step24849 : Forces 14 118 11 [1,8,6,0,4,0,0,7,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46105⟩, True.intro⟩, step46106⟩, step46107⟩, True.intro⟩, True.intro⟩, step46108⟩, step46109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46110 : Forces 14 118 12 [1,8,6,0,4,0,0,7,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step46111 : Forces 14 118 12 [1,8,6,11,4,0,0,7,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step46112 : Forces 14 118 12 [1,8,6,0,4,11,0,7,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84747 : Forces 14 118 13 [1,8,6,0,4,0,11,7,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84748 : Forces 14 118 13 [1,8,6,12,4,0,11,7,0,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step131949 : Forces 14 118 14 [1,8,6,0,4,12,11,7,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131950 : Forces 14 118 14 [1,8,6,13,4,12,11,7,0,10,0,2,3] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step131951 : Forces 14 118 14 [1,8,6,0,4,12,11,7,13,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131952 : Forces 14 118 14 [1,8,6,0,4,12,11,7,0,10,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84749 : Forces 14 118 13 [1,8,6,0,4,12,11,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step131949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131951⟩, True.intro⟩, step131952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84750 : Forces 14 118 13 [1,8,6,0,4,0,11,7,12,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step84751 : Forces 14 118 13 [1,8,6,0,4,0,11,7,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46113 : Forces 14 118 12 [1,8,6,0,4,0,11,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84748⟩, True.intro⟩, step84749⟩, True.intro⟩, True.intro⟩, step84750⟩, True.intro⟩, step84751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46114 : Forces 14 118 12 [1,8,6,0,4,0,0,7,11,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x366ad4356918b4154c931478c41852082902)] ?_
  decide +kernel

theorem step46115 : Forces 14 118 12 [1,8,6,0,4,0,0,7,0,10,11,2,3] [] Required := by
  refine priced 10001 [(1429,p 0x2a4a5044f18c5162106),(1428,p 0xa9294113463142908),(1429,p 0x1294913463142908)] ?_
  decide +kernel

theorem step24850 : Forces 14 118 11 [1,8,6,0,4,0,0,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46111⟩, True.intro⟩, step46112⟩, step46113⟩, True.intro⟩, step46114⟩, True.intro⟩, step46115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24851 : Forces 14 118 11 [1,8,6,0,4,0,0,7,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13191 : Forces 14 118 10 [1,8,6,0,4,0,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24846⟩, True.intro⟩, step24847⟩, step24848⟩, True.intro⟩, step24849⟩, step24850⟩, step24851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6245 : Forces 14 118 9 [1,8,6,0,4,0,0,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13191
  decide +kernel

theorem step6246 : Forces 14 118 9 [1,0,6,8,4,0,0,7,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6247 : Forces 14 118 9 [1,0,6,0,4,8,0,7,0,0,0,2,3] [] Required := by
  refine priced 10004 [(147,p 0xdb6d9a941528e61272911c831a3082),(324,p 0xdb6d9a941524e612728f18831a3082),(470,p 0xdb6a94941320e610728d1483122082),(59,p 0xdb6a94941320e610728b14830e1882),(59,p 0x1b55325282239cc10840e1882),(500,p 0xcaa4a521ce70e1882)] ?_
  decide +kernel

theorem step13192 : Forces 14 118 10 [1,0,6,0,4,0,8,7,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13193 : Forces 14 118 10 [1,9,6,0,4,0,8,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step13194 : Forces 14 118 10 [1,0,6,9,4,0,8,7,0,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step13195 : Forces 14 118 10 [1,0,6,0,4,9,8,7,0,0,0,2,3] [] Required := by
  refine priced 9998 [(61,p 0x6db6cd4a0524e252612928f1883162882),(484,p 0x6db6cb4a0524e252612928f1883162882),(364,p 0x1b6d7292812938d1483162882),(303,p 0x36caa4a5014840e1882),(121,p 0x36aa64a5010840e1882),(515,p 0xa1082)] ?_
  decide +kernel

theorem step13196 : Forces 14 118 10 [1,0,6,0,4,0,8,7,9,0,0,2,3] [] Required := by
  refine priced 10000 [(45,p 0x6db354918a40a51c99262911c831a3082),(717,p 0x6db354918a40a51c992628f1883162882),(45,p 0x6db354914a40a51c992628f1883162882),(135,p 0x6ca52878c628b10830e1882),(134,p 0x6ca52868c628b10830e1882),(135,p 0x1b294a1a318a10840e1882)] ?_
  decide +kernel

theorem step13197 : Forces 14 118 10 [1,0,6,0,4,0,8,7,0,9,0,2,3] [] Required := by
  refine priced 9999 [(660,p 0x6cd5a8d96940a49c990628f1883162882),(95,p 0x6cd5a8a94940a49c890628d1483162882),(377,p 0x6cd5a8a94940949c890628b14830e1882),(94,p 0x366ad45494a088e628b14830e1882)] ?_
  decide +kernel

theorem step13198 : Forces 14 118 10 [1,0,6,0,4,0,8,7,0,0,9,2,3] [] Required := by
  refine priced 10002 [(185,p 0x36d98940a49c990628f1883162882),(278,p 0x36d96940a49c990628f1883162882),(93,p 0x36c94940949c890628d1483162882),(648,p 0x36a92940949c88e628b14830e1882),(740,p 0x55325281a318a14840e1882)] ?_
  decide +kernel

theorem step6248 : Forces 14 118 9 [1,0,6,0,4,0,8,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13193⟩, True.intro⟩, step13194⟩, True.intro⟩, step13195⟩, True.intro⟩, True.intro⟩, step13196⟩, step13197⟩, step13198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6249 : Forces 14 118 9 [1,0,6,0,4,0,0,7,8,0,0,2,3] [] Required := by
  refine priced 10002 [(152,p 0xdb66a9235482a992628d1883162882),(757,p 0xdb66a9229482a992628d1883162882),(227,p 0x1b294a2268c628b10830e1882),(228,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step6250 : Forces 14 118 9 [1,0,6,0,4,0,0,7,0,8,0,2,3] [] Required := by
  refine priced 10001 [(625,p 0xd9ab51b2d282a990628d1883162882),(417,p 0xd9ab515292826890628d1483122082),(208,p 0xd9ab515292826890628b14830e1882),(208,p 0x18c60a1082)] ?_
  decide +kernel

theorem step6251 : Forces 14 118 9 [1,0,6,0,4,0,0,7,0,0,8,2,3] [] Required := by
  refine priced 10000 [(669,p 0x6db2d282a990628f1883162882),(70,p 0x6d525282688e628d1483162882),(317,p 0x6d525282278c628b10830e1882),(176,p 0x55325282278c628b10830e1882),(353,p 0x154c94a089e318a10840e1882),(176,p 0x154c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step2652 : Forces 14 118 8 [1,0,6,0,4,0,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6245⟩, True.intro⟩, step6246⟩, True.intro⟩, step6247⟩, step6248⟩, True.intro⟩, step6249⟩, step6250⟩, step6251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2653 : Forces 14 118 8 [1,0,6,0,4,0,0,0,7,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b6cd524baa992628f1883162882),(454,p 0x1b6cd524aaa990628d1883162882),(455,p 0x1b294a2679a318a10840e1882),(454,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step2654 : Forces 14 118 8 [1,0,6,0,4,0,0,0,0,7,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b356a36aaa990628d1883162882),(222,p 0x1b356a36aaa890628d1883162882),(111,p 0x1b356a2aaa288e628b14830e1882),(222,p 0x1b356a2aaa278e628b10830e1882),(778,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step2655 : Forces 14 118 8 [1,0,6,0,4,0,0,0,0,0,7,2,3] [] Required := by
  refine priced 10003 [(574,p 0xdb6baa990628f1883162882),(194,p 0xdb6aa688e628d1483162882),(52,p 0xdaa9a688e628d1483162882),(205,p 0xdaa9a278e628b14830e1882),(655,p 0x2a9a689e318a10840e1882)] ?_
  decide +kernel

theorem step1393 : Forces 14 118 7 [1,0,0,6,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(108,p 0x36db6baa99062883106962882),(731,p 0x36db6baa99062873106962882),(107,p 0x36daa9a689062873105962882),(43,p 0x36ba69a278c628631058e1882),(22,p 0x1b5d34d13c631458e1882),(107,p 0x1b5534d13c631438e1882),(43,p 0x1ab59144d18c50a1082),(22,p 0x1ab59120e70a1082),(43,p 0x6ad621080a1082),(763,p 0xa1082)] ?_
  decide +kernel

theorem step1394 : Forces 14 118 7 [1,0,0,0,4,6,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(303,p 0x36db6daa51cc24e52279a3082),(152,p 0x36db6daa49cc24e51e69a3082),(151,p 0x36db6baa49cc24e51e69a3082),(303,p 0x36daa9a241cc1ce51a48e1882),(303,p 0x1b55344f1ce61238e1882),(303,p 0x1755344739c38a1082)] ?_
  decide +kernel

theorem step2656 : Forces 14 118 8 [1,0,0,0,4,0,6,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839320c51e6962882),(2,p 0x36daaa9283911cc51a4922082),(2,p 0x36aa6990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
