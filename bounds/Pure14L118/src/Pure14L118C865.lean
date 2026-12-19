import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21084 : Forces 14 118 10 [1,7,6,0,0,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a278c41852082902),(2,p 0x1b6d554941c89e68841842082102),(2,p 0x1b5534c841c79a2108)] ?_
  decide +kernel

theorem step21085 : Forces 14 118 10 [1,7,6,9,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(132,p 0xdb6daa520e4d11ca40c51852882942),(131,p 0xdb6daa520e4cf1ca40c51852882942),(132,p 0xdb6baa520e4cf1ca40a51852882942),(789,p 0x36daaa9283913c62902946),(658,p 0x1b5554c841c7962948),(263,p 0x5494a4318c),(132,p 0x94a4318c)] ?_
  decide +kernel

theorem step39331 : Forces 14 118 11 [1,7,6,0,9,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step39332 : Forces 14 118 11 [1,7,6,10,9,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step39333 : Forces 14 118 11 [1,7,6,0,9,10,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step39334 : Forces 14 118 11 [1,7,6,0,9,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step75096 : Forces 14 118 12 [1,7,6,0,9,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75097 : Forces 14 118 12 [1,7,6,11,9,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step122656 : Forces 14 118 13 [1,7,6,0,9,11,4,0,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step122657 : Forces 14 118 13 [1,7,6,12,9,11,4,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step122658 : Forces 14 118 13 [1,7,6,0,9,11,4,12,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6ca5282108),(6667,p 0xa5282108)] ?_
  decide +kernel

theorem step184236 : Forces 14 118 17 [1,7,6,0,9,11,4,0,10,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step184237 : Forces 14 118 17 [1,7,6,16,9,11,4,0,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step184238 : Forces 14 118 17 [1,7,6,0,9,11,4,16,10,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step184239 : Forces 14 118 17 [1,7,6,0,9,11,4,0,10,12,16,3,2] [] Required := by
  refine priced 2 [(1,p 0x112107122106)] ?_
  decide +kernel

theorem step179543 : Forces 14 118 16 [1,7,6,0,9,11,4,0,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step184236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184238⟩, True.intro⟩, True.intro⟩, step184239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171190 : Forces 14 118 15 [1,7,6,0,9,11,4,0,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179543
  decide +kernel

theorem step155485 : Forces 14 118 14 [1,7,6,0,9,11,4,0,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171190
  decide +kernel

theorem step122659 : Forces 14 118 13 [1,7,6,0,9,11,4,0,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155485
  decide +kernel

theorem step122660 : Forces 14 118 13 [1,7,6,0,9,11,4,0,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step75098 : Forces 14 118 12 [1,7,6,0,9,11,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step122656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122658⟩, True.intro⟩, step122659⟩, step122660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122661 : Forces 14 118 13 [1,7,6,0,9,0,4,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122662 : Forces 14 118 13 [1,7,6,12,9,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step122663 : Forces 14 118 13 [1,7,6,0,9,12,4,11,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step184240 : Forces 14 118 17 [1,7,6,0,9,0,4,11,10,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step184241 : Forces 14 118 17 [1,7,6,16,9,0,4,11,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step184242 : Forces 14 118 17 [1,7,6,0,9,16,4,11,10,12,0,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step184243 : Forces 14 118 17 [1,7,6,0,9,0,4,11,10,12,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step179544 : Forces 14 118 16 [1,7,6,0,9,0,4,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step184240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184241⟩, True.intro⟩, step184242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171191 : Forces 14 118 15 [1,7,6,0,9,0,4,11,10,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step179544
  decide +kernel

theorem step155486 : Forces 14 118 14 [1,7,6,0,9,0,4,11,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171191
  decide +kernel

theorem step122664 : Forces 14 118 13 [1,7,6,0,9,0,4,11,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155486
  decide +kernel

theorem step122665 : Forces 14 118 13 [1,7,6,0,9,0,4,11,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75099 : Forces 14 118 12 [1,7,6,0,9,0,4,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step122661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122662⟩, True.intro⟩, step122663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122664⟩, step122665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122666 : Forces 14 118 13 [1,7,6,0,9,0,4,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122667 : Forces 14 118 13 [1,7,6,12,9,0,4,0,10,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step122668 : Forces 14 118 13 [1,7,6,0,9,12,4,0,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step179545 : Forces 14 118 16 [1,7,6,0,9,0,4,12,10,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step179546 : Forces 14 118 16 [1,7,6,15,9,0,4,12,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step186113 : Forces 14 118 18 [1,7,6,0,9,15,4,12,10,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186114 : Forces 14 118 18 [1,7,6,17,9,15,4,12,10,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step186115 : Forces 14 118 18 [1,7,6,0,9,15,4,12,10,11,17,3,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step184244 : Forces 14 118 17 [1,7,6,0,9,15,4,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step186113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179547 : Forces 14 118 16 [1,7,6,0,9,15,4,12,10,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184244
  decide +kernel

theorem step179548 : Forces 14 118 16 [1,7,6,0,9,0,4,12,10,11,15,3,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step171192 : Forces 14 118 15 [1,7,6,0,9,0,4,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step179545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179546⟩, True.intro⟩, step179547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155487 : Forces 14 118 14 [1,7,6,0,9,0,4,12,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171192
  decide +kernel

theorem step122669 : Forces 14 118 13 [1,7,6,0,9,0,4,12,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155487
  decide +kernel

theorem step122670 : Forces 14 118 13 [1,7,6,0,9,0,4,0,10,11,12,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step75100 : Forces 14 118 12 [1,7,6,0,9,0,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step122666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122667⟩, True.intro⟩, step122668⟩, True.intro⟩, step122669⟩, True.intro⟩, True.intro⟩, step122670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75101 : Forces 14 118 12 [1,7,6,0,9,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39335 : Forces 14 118 11 [1,7,6,0,9,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75097⟩, True.intro⟩, step75098⟩, True.intro⟩, step75099⟩, True.intro⟩, step75100⟩, step75101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75102 : Forces 14 118 12 [1,7,6,0,9,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75103 : Forces 14 118 12 [1,7,6,11,9,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step122671 : Forces 14 118 13 [1,7,6,0,9,11,4,0,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122672 : Forces 14 118 13 [1,7,6,12,9,11,4,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step122673 : Forces 14 118 13 [1,7,6,0,9,11,4,12,0,10,0,3,2] [] Required := by
  refine priced 9997 [(571,p 0xd9ab51b292814938949878e41862083102),(1429,p 0x1ab5894a42108),(571,p 0x16b5894a42108),(2286,p 0x4a52)] ?_
  decide +kernel

theorem step184245 : Forces 14 118 17 [1,7,6,0,9,11,4,0,12,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step184246 : Forces 14 118 17 [1,7,6,16,9,11,4,0,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step184247 : Forces 14 118 17 [1,7,6,0,9,11,4,16,12,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step184248 : Forces 14 118 17 [1,7,6,0,9,11,4,0,12,10,16,3,2] [] Required := by
  refine priced 2 [(1,p 0x112107122106)] ?_
  decide +kernel

theorem step179549 : Forces 14 118 16 [1,7,6,0,9,11,4,0,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step184245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184247⟩, True.intro⟩, True.intro⟩, step184248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171193 : Forces 14 118 15 [1,7,6,0,9,11,4,0,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179549
  decide +kernel

theorem step155488 : Forces 14 118 14 [1,7,6,0,9,11,4,0,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171193
  decide +kernel

theorem step122674 : Forces 14 118 13 [1,7,6,0,9,11,4,0,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155488
  decide +kernel

theorem step122675 : Forces 14 118 13 [1,7,6,0,9,11,4,0,0,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step75104 : Forces 14 118 12 [1,7,6,0,9,11,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step122671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122673⟩, step122674⟩, True.intro⟩, step122675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75105 : Forces 14 118 12 [1,7,6,0,9,0,4,11,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step122676 : Forces 14 118 13 [1,7,6,0,9,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122677 : Forces 14 118 13 [1,7,6,12,9,0,4,0,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step122678 : Forces 14 118 13 [1,7,6,0,9,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step179550 : Forces 14 118 16 [1,7,6,0,9,0,4,12,11,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step179551 : Forces 14 118 16 [1,7,6,15,9,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step186116 : Forces 14 118 18 [1,7,6,0,9,15,4,12,11,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186117 : Forces 14 118 18 [1,7,6,17,9,15,4,12,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step186118 : Forces 14 118 18 [1,7,6,0,9,15,4,12,11,10,17,3,2] [] Required := by
  refine collision 6 9 9 11 27 ?_
  decide +kernel

theorem step184249 : Forces 14 118 17 [1,7,6,0,9,15,4,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step186116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179552 : Forces 14 118 16 [1,7,6,0,9,15,4,12,11,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184249
  decide +kernel

theorem step179553 : Forces 14 118 16 [1,7,6,0,9,0,4,12,11,10,15,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x44731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step171194 : Forces 14 118 15 [1,7,6,0,9,0,4,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step179550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179551⟩, True.intro⟩, step179552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155489 : Forces 14 118 14 [1,7,6,0,9,0,4,12,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171194
  decide +kernel

theorem step122679 : Forces 14 118 13 [1,7,6,0,9,0,4,12,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155489
  decide +kernel

theorem step122680 : Forces 14 118 13 [1,7,6,0,9,0,4,0,11,10,12,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step75106 : Forces 14 118 12 [1,7,6,0,9,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step122676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122677⟩, True.intro⟩, step122678⟩, True.intro⟩, step122679⟩, True.intro⟩, True.intro⟩, step122680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75107 : Forces 14 118 12 [1,7,6,0,9,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39336 : Forces 14 118 11 [1,7,6,0,9,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75103⟩, True.intro⟩, step75104⟩, True.intro⟩, step75105⟩, step75106⟩, True.intro⟩, step75107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39337 : Forces 14 118 11 [1,7,6,0,9,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21086 : Forces 14 118 10 [1,7,6,0,9,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39332⟩, True.intro⟩, step39333⟩, True.intro⟩, step39334⟩, step39335⟩, step39336⟩, step39337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21087 : Forces 14 118 10 [1,7,6,0,0,9,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step21088 : Forces 14 118 10 [1,7,6,0,0,0,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step39338 : Forces 14 118 11 [1,7,6,0,0,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step39339 : Forces 14 118 11 [1,7,6,10,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35492a520e4cf1ca40a51852882942),(666,p 0xdaa52924c941c79a2948),(667,p 0xdaa52924c841c79a2948),(667,p 0xa528318c)] ?_
  decide +kernel

theorem step75108 : Forces 14 118 12 [1,7,6,0,10,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75109 : Forces 14 118 12 [1,7,6,11,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step122681 : Forces 14 118 13 [1,7,6,0,10,11,4,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step122682 : Forces 14 118 13 [1,7,6,12,10,11,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step122683 : Forces 14 118 13 [1,7,6,0,10,11,4,12,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step122684 : Forces 14 118 13 [1,7,6,0,10,11,4,0,9,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step122685 : Forces 14 118 13 [1,7,6,0,10,11,4,0,9,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step75110 : Forces 14 118 12 [1,7,6,0,10,11,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step122681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122683⟩, True.intro⟩, step122684⟩, step122685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122686 : Forces 14 118 13 [1,7,6,0,10,0,4,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122687 : Forces 14 118 13 [1,7,6,12,10,0,4,11,9,0,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48a520528e4c83143988),(454,p 0x36d96a48a520528e4c83143988),(909,p 0x1b54a524398c)] ?_
  decide +kernel

theorem step122688 : Forces 14 118 13 [1,7,6,0,10,12,4,11,9,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6ca5282108),(6667,p 0xa5282108)] ?_
  decide +kernel

theorem step184250 : Forces 14 118 17 [1,7,6,0,10,0,4,11,9,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step184251 : Forces 14 118 17 [1,7,6,16,10,0,4,11,9,12,0,3,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step184252 : Forces 14 118 17 [1,7,6,0,10,16,4,11,9,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step184253 : Forces 14 118 17 [1,7,6,0,10,0,4,11,9,12,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step179554 : Forces 14 118 16 [1,7,6,0,10,0,4,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step184250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184251⟩, True.intro⟩, step184252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171195 : Forces 14 118 15 [1,7,6,0,10,0,4,11,9,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step179554
  decide +kernel

theorem step155490 : Forces 14 118 14 [1,7,6,0,10,0,4,11,9,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171195
  decide +kernel

theorem step122689 : Forces 14 118 13 [1,7,6,0,10,0,4,11,9,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155490
  decide +kernel

theorem step122690 : Forces 14 118 13 [1,7,6,0,10,0,4,11,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75111 : Forces 14 118 12 [1,7,6,0,10,0,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step122686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122687⟩, True.intro⟩, step122688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122689⟩, step122690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122691 : Forces 14 118 13 [1,7,6,0,10,0,4,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122692 : Forces 14 118 13 [1,7,6,12,10,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step179555 : Forces 14 118 16 [1,7,6,0,10,12,4,0,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179556 : Forces 14 118 16 [1,7,6,15,10,12,4,0,9,11,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step186119 : Forces 14 118 18 [1,7,6,0,10,12,4,15,9,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186120 : Forces 14 118 18 [1,7,6,17,10,12,4,15,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 10 39 ?_
  decide +kernel

theorem step186121 : Forces 14 118 18 [1,7,6,0,10,12,4,15,9,11,17,3,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step184254 : Forces 14 118 17 [1,7,6,0,10,12,4,15,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step186119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179557 : Forces 14 118 16 [1,7,6,0,10,12,4,15,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184254
  decide +kernel

theorem step179558 : Forces 14 118 16 [1,7,6,0,10,12,4,0,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step171196 : Forces 14 118 15 [1,7,6,0,10,12,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step179555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179557⟩, True.intro⟩, True.intro⟩, step179558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155491 : Forces 14 118 14 [1,7,6,0,10,12,4,0,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171196
  decide +kernel

theorem step122693 : Forces 14 118 13 [1,7,6,0,10,12,4,0,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155491
  decide +kernel

theorem step179559 : Forces 14 118 16 [1,7,6,0,10,0,4,12,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step179560 : Forces 14 118 16 [1,7,6,15,10,0,4,12,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step179561 : Forces 14 118 16 [1,7,6,0,10,15,4,12,9,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step179562 : Forces 14 118 16 [1,7,6,0,10,0,4,12,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step171197 : Forces 14 118 15 [1,7,6,0,10,0,4,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step179559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179560⟩, True.intro⟩, step179561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155492 : Forces 14 118 14 [1,7,6,0,10,0,4,12,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171197
  decide +kernel

theorem step122694 : Forces 14 118 13 [1,7,6,0,10,0,4,12,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155492
  decide +kernel

theorem step122695 : Forces 14 118 13 [1,7,6,0,10,0,4,0,9,11,12,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step75112 : Forces 14 118 12 [1,7,6,0,10,0,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step122691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122692⟩, True.intro⟩, step122693⟩, True.intro⟩, step122694⟩, True.intro⟩, True.intro⟩, step122695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75113 : Forces 14 118 12 [1,7,6,0,10,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39340 : Forces 14 118 11 [1,7,6,0,10,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75109⟩, True.intro⟩, step75110⟩, True.intro⟩, step75111⟩, True.intro⟩, step75112⟩, step75113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39341 : Forces 14 118 11 [1,7,6,0,0,10,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step39342 : Forces 14 118 11 [1,7,6,0,0,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step75114 : Forces 14 118 12 [1,7,6,0,0,0,4,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step75115 : Forces 14 118 12 [1,7,6,11,0,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x366ad435692a520e4cf1ca40a51852882942),(1,p 0x6ad64c941c89e2948),(1,p 0x6ad64c941c7962948)] ?_
  decide +kernel

theorem step122696 : Forces 14 118 13 [1,7,6,0,11,0,4,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122697 : Forces 14 118 13 [1,7,6,12,11,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step179563 : Forces 14 118 16 [1,7,6,0,11,12,4,0,9,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179564 : Forces 14 118 16 [1,7,6,15,11,12,4,0,9,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step179565 : Forces 14 118 16 [1,7,6,0,11,12,4,15,9,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step179566 : Forces 14 118 16 [1,7,6,0,11,12,4,0,9,10,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step171198 : Forces 14 118 15 [1,7,6,0,11,12,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step179563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179565⟩, True.intro⟩, True.intro⟩, step179566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155493 : Forces 14 118 14 [1,7,6,0,11,12,4,0,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171198
  decide +kernel

theorem step122698 : Forces 14 118 13 [1,7,6,0,11,12,4,0,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155493
  decide +kernel

theorem step122699 : Forces 14 118 13 [1,7,6,0,11,0,4,12,9,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad444731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step122700 : Forces 14 118 13 [1,7,6,0,11,0,4,0,9,10,12,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step75116 : Forces 14 118 12 [1,7,6,0,11,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step122696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122697⟩, True.intro⟩, step122698⟩, True.intro⟩, step122699⟩, True.intro⟩, True.intro⟩, step122700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122701 : Forces 14 118 13 [1,7,6,0,0,11,4,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step122702 : Forces 14 118 13 [1,7,6,12,0,11,4,0,9,10,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1b356a1ab495290712830f1ca40c51852882942),(1250,p 0x62d644841c294a),(417,p 0x44841c294a)] ?_
  decide +kernel

theorem step184255 : Forces 14 118 17 [1,7,6,0,12,11,4,0,9,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step184256 : Forces 14 118 17 [1,7,6,16,12,11,4,0,9,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step186122 : Forces 14 118 18 [1,7,6,0,12,11,4,16,9,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186123 : Forces 14 118 18 [1,7,6,17,12,11,4,16,9,10,0,3,2] [] Required := by
  refine collision 2 5 7 10 35 ?_
  decide +kernel

theorem step186124 : Forces 14 118 18 [1,7,6,0,12,11,4,16,9,10,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step184257 : Forces 14 118 17 [1,7,6,0,12,11,4,16,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step186122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184258 : Forces 14 118 17 [1,7,6,0,12,11,4,0,9,10,16,3,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step179567 : Forces 14 118 16 [1,7,6,0,12,11,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step184255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184257⟩, True.intro⟩, True.intro⟩, step184258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171199 : Forces 14 118 15 [1,7,6,0,12,11,4,0,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179567
  decide +kernel

theorem step155494 : Forces 14 118 14 [1,7,6,0,12,11,4,0,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171199
  decide +kernel

theorem step122703 : Forces 14 118 13 [1,7,6,0,12,11,4,0,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155494
  decide +kernel

theorem step122704 : Forces 14 118 13 [1,7,6,0,0,11,4,12,9,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2258841842082102),(1666,p 0x162108)] ?_
  decide +kernel

theorem step122705 : Forces 14 118 13 [1,7,6,0,0,11,4,0,9,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step75117 : Forces 14 118 12 [1,7,6,0,0,11,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step122701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122702⟩, step122703⟩, True.intro⟩, True.intro⟩, step122704⟩, True.intro⟩, True.intro⟩, step122705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75118 : Forces 14 118 12 [1,7,6,0,0,0,4,11,9,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a89a258a41842082102),(834,p 0x6cd5a889e58a41842082102)] ?_
  decide +kernel

theorem step75119 : Forces 14 118 12 [1,7,6,0,0,0,4,0,9,10,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39343 : Forces 14 118 11 [1,7,6,0,0,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step75114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75115⟩, step75116⟩, step75117⟩, True.intro⟩, step75118⟩, True.intro⟩, True.intro⟩, step75119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39344 : Forces 14 118 11 [1,7,6,0,0,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21089 : Forces 14 118 10 [1,7,6,0,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39339⟩, step39340⟩, step39341⟩, True.intro⟩, step39342⟩, True.intro⟩, step39343⟩, step39344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39345 : Forces 14 118 11 [1,7,6,0,0,0,4,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step39346 : Forces 14 118 11 [1,7,6,10,0,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8caa520e4cf1ca40a51852882942),(1,p 0x1b356a2aa9283913c62902946),(1,p 0x1b356a2aa9283913c52902946),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step75120 : Forces 14 118 12 [1,7,6,0,10,0,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75121 : Forces 14 118 12 [1,7,6,11,10,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step122706 : Forces 14 118 13 [1,7,6,0,10,11,4,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122707 : Forces 14 118 13 [1,7,6,12,10,11,4,0,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step122708 : Forces 14 118 13 [1,7,6,0,10,11,4,12,0,9,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8a92940949c58a41842082102),(2,p 0x16b5894a42108),(2,p 0x4a52)] ?_
  decide +kernel

theorem step122709 : Forces 14 118 13 [1,7,6,0,10,11,4,0,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step122710 : Forces 14 118 13 [1,7,6,0,10,11,4,0,0,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step75122 : Forces 14 118 12 [1,7,6,0,10,11,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122708⟩, step122709⟩, True.intro⟩, step122710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75123 : Forces 14 118 12 [1,7,6,0,10,0,4,11,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step122711 : Forces 14 118 13 [1,7,6,0,10,0,4,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122712 : Forces 14 118 13 [1,7,6,12,10,0,4,0,11,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step179568 : Forces 14 118 16 [1,7,6,0,10,12,4,0,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179569 : Forces 14 118 16 [1,7,6,15,10,12,4,0,11,9,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step179570 : Forces 14 118 16 [1,7,6,0,10,12,4,15,11,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step179571 : Forces 14 118 16 [1,7,6,0,10,12,4,0,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step171200 : Forces 14 118 15 [1,7,6,0,10,12,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step179568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179570⟩, True.intro⟩, True.intro⟩, step179571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155495 : Forces 14 118 14 [1,7,6,0,10,12,4,0,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171200
  decide +kernel

theorem step122713 : Forces 14 118 13 [1,7,6,0,10,12,4,0,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155495
  decide +kernel

theorem step122714 : Forces 14 118 13 [1,7,6,0,10,0,4,12,11,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad444731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step122715 : Forces 14 118 13 [1,7,6,0,10,0,4,0,11,9,12,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step75124 : Forces 14 118 12 [1,7,6,0,10,0,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step122711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122712⟩, True.intro⟩, step122713⟩, True.intro⟩, step122714⟩, True.intro⟩, True.intro⟩, step122715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75125 : Forces 14 118 12 [1,7,6,0,10,0,4,0,0,9,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39347 : Forces 14 118 11 [1,7,6,0,10,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75121⟩, True.intro⟩, step75122⟩, True.intro⟩, step75123⟩, step75124⟩, True.intro⟩, step75125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39348 : Forces 14 118 11 [1,7,6,0,0,10,4,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step39349 : Forces 14 118 11 [1,7,6,0,0,0,4,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step75126 : Forces 14 118 12 [1,7,6,0,0,0,4,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step75127 : Forces 14 118 12 [1,7,6,11,0,0,4,0,10,9,0,3,2] [] Required := by
  refine priced 9999 [(185,p 0x366ad435692a520e5511ca40e51852882942),(926,p 0x366ad435692a520e4cf18a40a51852882942),(370,p 0x1121071e294a)] ?_
  decide +kernel

theorem step122716 : Forces 14 118 13 [1,7,6,0,11,0,4,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122717 : Forces 14 118 13 [1,7,6,12,11,0,4,0,10,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step179572 : Forces 14 118 16 [1,7,6,0,11,12,4,0,10,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179573 : Forces 14 118 16 [1,7,6,15,11,12,4,0,10,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step179574 : Forces 14 118 16 [1,7,6,0,11,12,4,15,10,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step179575 : Forces 14 118 16 [1,7,6,0,11,12,4,0,10,9,15,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step171201 : Forces 14 118 15 [1,7,6,0,11,12,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step179572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179574⟩, True.intro⟩, True.intro⟩, step179575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155496 : Forces 14 118 14 [1,7,6,0,11,12,4,0,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171201
  decide +kernel

theorem step122718 : Forces 14 118 13 [1,7,6,0,11,12,4,0,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155496
  decide +kernel

theorem step122719 : Forces 14 118 13 [1,7,6,0,11,0,4,12,10,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad444731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step122720 : Forces 14 118 13 [1,7,6,0,11,0,4,0,10,9,12,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step75128 : Forces 14 118 12 [1,7,6,0,11,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step122716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122717⟩, True.intro⟩, step122718⟩, True.intro⟩, step122719⟩, True.intro⟩, True.intro⟩, step122720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122721 : Forces 14 118 13 [1,7,6,0,0,11,4,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step122722 : Forces 14 118 13 [1,7,6,12,0,11,4,0,10,9,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1b356a1ab495290712830f1ca40c51852882942),(1250,p 0x62d644841c294a),(417,p 0x44841c294a)] ?_
  decide +kernel

theorem step184259 : Forces 14 118 17 [1,7,6,0,12,11,4,0,10,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step184260 : Forces 14 118 17 [1,7,6,16,12,11,4,0,10,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step186125 : Forces 14 118 18 [1,7,6,0,12,11,4,16,10,9,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186126 : Forces 14 118 18 [1,7,6,17,12,11,4,16,10,9,0,3,2] [] Required := by
  refine collision 2 5 7 10 35 ?_
  decide +kernel

theorem step186127 : Forces 14 118 18 [1,7,6,0,12,11,4,16,10,9,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step184261 : Forces 14 118 17 [1,7,6,0,12,11,4,16,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step186125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184262 : Forces 14 118 17 [1,7,6,0,12,11,4,0,10,9,16,3,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step179576 : Forces 14 118 16 [1,7,6,0,12,11,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step184259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184261⟩, True.intro⟩, True.intro⟩, step184262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171202 : Forces 14 118 15 [1,7,6,0,12,11,4,0,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179576
  decide +kernel

theorem step155497 : Forces 14 118 14 [1,7,6,0,12,11,4,0,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171202
  decide +kernel

theorem step122723 : Forces 14 118 13 [1,7,6,0,12,11,4,0,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step155497
  decide +kernel

theorem step122724 : Forces 14 118 13 [1,7,6,0,0,11,4,12,10,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2258841842082102),(1666,p 0x162108)] ?_
  decide +kernel

theorem step122725 : Forces 14 118 13 [1,7,6,0,0,11,4,0,10,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step75129 : Forces 14 118 12 [1,7,6,0,0,11,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step122721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122722⟩, step122723⟩, True.intro⟩, True.intro⟩, step122724⟩, True.intro⟩, True.intro⟩, step122725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75130 : Forces 14 118 12 [1,7,6,0,0,0,4,11,10,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a89a258a41842082102),(834,p 0x6cd5a889e58a41842082102)] ?_
  decide +kernel

theorem step75131 : Forces 14 118 12 [1,7,6,0,0,0,4,0,10,9,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39350 : Forces 14 118 11 [1,7,6,0,0,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step75126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75127⟩, step75128⟩, step75129⟩, True.intro⟩, step75130⟩, True.intro⟩, True.intro⟩, step75131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39351 : Forces 14 118 11 [1,7,6,0,0,0,4,0,0,9,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21090 : Forces 14 118 10 [1,7,6,0,0,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39346⟩, step39347⟩, step39348⟩, True.intro⟩, step39349⟩, step39350⟩, True.intro⟩, step39351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21091 : Forces 14 118 10 [1,7,6,0,0,0,4,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step11228 : Forces 14 118 9 [1,7,6,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21085⟩, step21086⟩, step21087⟩, True.intro⟩, step21088⟩, step21089⟩, step21090⟩, step21091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4766 : Forces 14 118 8 [1,7,6,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11228
  decide +kernel

theorem step4767 : Forces 14 118 8 [1,0,6,7,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(303,p 0x1b6db5ca41c9a2394818a3162882),(152,p 0x1b6db54a41c99e394818a3162882),(303,p 0x1b6d554941c89e314814a3122082),(303,p 0x1b6d554941c89e294814a3122082),(303,p 0x1b6554c941c89e294814a3122082),(151,p 0xdaaaa64a0e3cb14a4122082)] ?_
  decide +kernel

end Pure14L118
