import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40406 : Forces 14 118 11 [1,6,0,0,0,0,8,9,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step40407 : Forces 14 118 11 [1,6,10,0,0,0,8,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step77621 : Forces 14 118 12 [1,6,0,10,0,0,8,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step77622 : Forces 14 118 12 [1,6,11,10,0,0,8,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step77623 : Forces 14 118 12 [1,6,0,10,11,0,8,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step125734 : Forces 14 118 13 [1,6,0,10,0,11,8,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125735 : Forces 14 118 13 [1,6,12,10,0,11,8,9,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step125736 : Forces 14 118 13 [1,6,0,10,12,11,8,9,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35491aa40c51c528c3c618830c2),(1,p 0xdaa529224318818c2),(1,p 0xdaa52921c318818c2)] ?_
  decide +kernel

theorem step125737 : Forces 14 118 13 [1,6,0,10,0,11,8,9,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125738 : Forces 14 118 13 [1,6,0,10,0,11,8,9,4,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step77624 : Forces 14 118 12 [1,6,0,10,0,11,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125735⟩, True.intro⟩, step125736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125737⟩, step125738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77625 : Forces 14 118 12 [1,6,0,10,0,0,8,9,4,11,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab48b5a0aa239482c518828c2),(1,p 0xd5ac79a294824418820c2)] ?_
  decide +kernel

theorem step77626 : Forces 14 118 12 [1,6,0,10,0,0,8,9,4,0,11,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa40a51c9a239482c518828c2),(1,p 0x1b354918a40a51c99e31482c418820c2),(9,p 0x34529418c6)] ?_
  decide +kernel

theorem step40408 : Forces 14 118 11 [1,6,0,10,0,0,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77622⟩, True.intro⟩, step77623⟩, step77624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77625⟩, step77626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40409 : Forces 14 118 11 [1,6,0,0,10,0,8,9,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628f2c518828c2),(1,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step77627 : Forces 14 118 12 [1,6,0,0,0,10,8,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step77628 : Forces 14 118 12 [1,6,11,0,0,10,8,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step125739 : Forces 14 118 13 [1,6,0,11,0,10,8,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125740 : Forces 14 118 13 [1,6,12,11,0,10,8,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step125741 : Forces 14 118 13 [1,6,0,11,12,10,8,9,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35491aa40c51c528c3c618830c2),(1,p 0xdaa529224318818c2),(1,p 0xdaa52921c318818c2)] ?_
  decide +kernel

theorem step125742 : Forces 14 118 13 [1,6,0,11,0,10,8,9,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125743 : Forces 14 118 13 [1,6,0,11,0,10,8,9,4,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step77629 : Forces 14 118 12 [1,6,0,11,0,10,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125740⟩, True.intro⟩, step125741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125742⟩, step125743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77630 : Forces 14 118 12 [1,6,0,0,11,10,8,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step77631 : Forces 14 118 12 [1,6,0,0,0,10,8,9,4,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step77632 : Forces 14 118 12 [1,6,0,0,0,10,8,9,4,0,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x2a52923491c318818c2),(1,p 0x54a52459218c6),(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step40410 : Forces 14 118 11 [1,6,0,0,0,10,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77628⟩, step77629⟩, step77630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77631⟩, step77632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40411 : Forces 14 118 11 [1,6,0,0,0,0,8,9,4,10,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a1ab4954cf2c518828c2),(312,p 0x1b356a1ab49344f2c518828c2),(625,p 0x1b356a16b4933cb2c418820c2)] ?_
  decide +kernel

theorem step40412 : Forces 14 118 11 [1,6,0,0,0,0,8,9,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21640 : Forces 14 118 10 [1,6,0,0,0,0,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40407⟩, step40408⟩, step40409⟩, step40410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40411⟩, step40412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21641 : Forces 14 118 10 [1,6,0,0,0,0,8,0,4,9,0,3,2] [] Required := by
  refine priced 10002 [(244,p 0xd9ab50d5a4c9483954cf34518828c2),(163,p 0xd9ab50d5a4a94839544f34518828c2),(325,p 0xd9ab50d5a4a9483933cf2c518828c2),(325,p 0xd9ab50d5a4a9483933cd2c418820c2),(406,p 0x34529418c6)] ?_
  decide +kernel

theorem step40413 : Forces 14 118 11 [1,6,0,0,0,0,8,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step40414 : Forces 14 118 11 [1,6,10,0,0,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 9999 [(357,p 0x366a9254941c99e68a41842082102),(357,p 0x366a9254941c99e58a41842082102),(357,p 0x366a924c941c89e58a41842082102),(358,p 0xa94a4884207962108),(2857,p 0x84206962108)] ?_
  decide +kernel

theorem step77633 : Forces 14 118 12 [1,6,0,10,0,0,8,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step77634 : Forces 14 118 12 [1,6,11,10,0,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b35492a4a0e4cf1ca40c51852882942),(334,p 0x1b35492a4a0e4cf18a40a51852882942),(1333,p 0x2e52924c941c79a2948)] ?_
  decide +kernel

theorem step157164 : Forces 14 118 14 [1,6,0,10,11,0,8,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step157165 : Forces 14 118 14 [1,6,13,10,11,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4473143188),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step157166 : Forces 14 118 14 [1,6,0,10,11,13,8,0,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step157167 : Forces 14 118 14 [1,6,0,10,11,0,8,13,4,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step157168 : Forces 14 118 14 [1,6,0,10,11,0,8,0,4,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125744 : Forces 14 118 13 [1,6,0,10,11,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157165⟩, True.intro⟩, True.intro⟩, step157166⟩, True.intro⟩, step157167⟩, True.intro⟩, step157168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77635 : Forces 14 118 12 [1,6,0,10,11,0,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125744
  decide +kernel

theorem step77636 : Forces 14 118 12 [1,6,0,10,0,11,8,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e31482c418820c2),(2,p 0x10840529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step77637 : Forces 14 118 12 [1,6,0,10,0,0,8,11,4,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa40a51c9a239482c518828c2),(1,p 0x1b354918a40a51c99e31482c418820c2),(9,p 0x34529418c6)] ?_
  decide +kernel

theorem step77638 : Forces 14 118 12 [1,6,0,10,0,0,8,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40415 : Forces 14 118 11 [1,6,0,10,0,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77634⟩, True.intro⟩, step77635⟩, step77636⟩, True.intro⟩, step77637⟩, True.intro⟩, step77638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77639 : Forces 14 118 12 [1,6,0,0,10,0,8,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step157169 : Forces 14 118 14 [1,6,11,0,10,0,8,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step157170 : Forces 14 118 14 [1,6,11,13,10,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4473143188),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step180039 : Forces 14 118 16 [1,6,11,0,10,13,8,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step184474 : Forces 14 118 17 [1,6,11,15,10,13,8,0,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step186829 : Forces 14 118 20 [1,6,11,15,10,13,8,16,4,0,9,3,2] [19] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e),(2,p 0x6ca5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step186830 : Forces 14 118 20 [1,6,11,15,10,13,8,16,4,19,9,3,2] [] Required := by
  refine collision 0 4 9 13 33 ?_
  decide +kernel

theorem step186758 : Forces 14 118 19 [1,6,11,15,10,13,8,16,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step186829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186252 : Forces 14 118 18 [1,6,11,15,10,13,8,16,4,0,9,3,2] [] Required := by
  refine advance 0 3 ?_ step186758
  decide +kernel

theorem step184475 : Forces 14 118 17 [1,6,11,15,10,13,8,16,4,0,9,3,2] [] Required := by
  refine advance 1 3 ?_ step186252
  decide +kernel

theorem step184476 : Forces 14 118 17 [1,6,11,15,10,13,8,0,4,16,9,3,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step180040 : Forces 14 118 16 [1,6,11,15,10,13,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184475⟩, True.intro⟩, step184476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180041 : Forces 14 118 16 [1,6,11,0,10,13,8,15,4,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step180042 : Forces 14 118 16 [1,6,11,0,10,13,8,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step172082 : Forces 14 118 15 [1,6,11,0,10,13,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180041⟩, True.intro⟩, step180042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157171 : Forces 14 118 14 [1,6,11,0,10,13,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172082
  decide +kernel

theorem step157172 : Forces 14 118 14 [1,6,11,0,10,0,8,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step157173 : Forces 14 118 14 [1,6,11,0,10,0,8,0,4,13,9,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step125745 : Forces 14 118 13 [1,6,11,0,10,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157170⟩, True.intro⟩, step157171⟩, True.intro⟩, step157172⟩, True.intro⟩, step157173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77640 : Forces 14 118 12 [1,6,11,0,10,0,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125745
  decide +kernel

theorem step157174 : Forces 14 118 14 [1,6,0,11,10,0,8,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step157175 : Forces 14 118 14 [1,6,13,11,10,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4473143188),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step157176 : Forces 14 118 14 [1,6,0,11,10,13,8,0,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step157177 : Forces 14 118 14 [1,6,0,11,10,0,8,13,4,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step157178 : Forces 14 118 14 [1,6,0,11,10,0,8,0,4,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125746 : Forces 14 118 13 [1,6,0,11,10,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157175⟩, True.intro⟩, True.intro⟩, step157176⟩, True.intro⟩, step157177⟩, True.intro⟩, step157178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77641 : Forces 14 118 12 [1,6,0,11,10,0,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125746
  decide +kernel

theorem step157179 : Forces 14 118 14 [1,6,0,0,10,11,8,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step157180 : Forces 14 118 14 [1,6,13,0,10,11,8,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step180043 : Forces 14 118 16 [1,6,0,13,10,11,8,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step180044 : Forces 14 118 16 [1,6,15,13,10,11,8,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step180045 : Forces 14 118 16 [1,6,0,13,10,11,8,15,4,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step180046 : Forces 14 118 16 [1,6,0,13,10,11,8,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step172083 : Forces 14 118 15 [1,6,0,13,10,11,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180045⟩, True.intro⟩, step180046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157181 : Forces 14 118 14 [1,6,0,13,10,11,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172083
  decide +kernel

theorem step157182 : Forces 14 118 14 [1,6,0,0,10,11,8,13,4,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157183 : Forces 14 118 14 [1,6,0,0,10,11,8,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step125747 : Forces 14 118 13 [1,6,0,0,10,11,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157180⟩, step157181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157182⟩, True.intro⟩, step157183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77642 : Forces 14 118 12 [1,6,0,0,10,11,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125747
  decide +kernel

theorem step77643 : Forces 14 118 12 [1,6,0,0,10,0,8,11,4,0,9,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa40a51c992628f2c518828c2),(666,p 0x54a52468c628b1c318818c2),(2000,p 0x18c61218c6)] ?_
  decide +kernel

theorem step77644 : Forces 14 118 12 [1,6,0,0,10,0,8,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step40416 : Forces 14 118 11 [1,6,0,0,10,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77640⟩, step77641⟩, True.intro⟩, step77642⟩, True.intro⟩, step77643⟩, True.intro⟩, step77644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77645 : Forces 14 118 12 [1,6,0,0,0,10,8,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step77646 : Forces 14 118 12 [1,6,11,0,0,10,8,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step77647 : Forces 14 118 12 [1,6,0,11,0,10,8,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e31482c418820c2),(2,p 0x10840529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step157184 : Forces 14 118 14 [1,6,0,0,11,10,8,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step180047 : Forces 14 118 16 [1,6,13,0,11,10,8,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step184477 : Forces 14 118 17 [1,6,13,15,11,10,8,0,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184478 : Forces 14 118 17 [1,6,13,15,11,10,8,16,4,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step184479 : Forces 14 118 17 [1,6,13,15,11,10,8,0,4,16,9,3,2] [] Required := by
  refine collision 2 4 9 12 28 ?_
  decide +kernel

theorem step180048 : Forces 14 118 16 [1,6,13,15,11,10,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184478⟩, True.intro⟩, step184479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180049 : Forces 14 118 16 [1,6,13,0,11,10,8,15,4,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step180050 : Forces 14 118 16 [1,6,13,0,11,10,8,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step172084 : Forces 14 118 15 [1,6,13,0,11,10,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180049⟩, True.intro⟩, step180050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157185 : Forces 14 118 14 [1,6,13,0,11,10,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172084
  decide +kernel

theorem step180051 : Forces 14 118 16 [1,6,0,13,11,10,8,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step180052 : Forces 14 118 16 [1,6,15,13,11,10,8,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step184480 : Forces 14 118 17 [1,6,0,13,11,10,8,15,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184481 : Forces 14 118 17 [1,6,16,13,11,10,8,15,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step184482 : Forces 14 118 17 [1,6,0,13,11,10,8,15,4,16,9,3,2] [] Required := by
  refine collision 3 6 8 13 34 ?_
  decide +kernel

theorem step180053 : Forces 14 118 16 [1,6,0,13,11,10,8,15,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180054 : Forces 14 118 16 [1,6,0,13,11,10,8,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step172085 : Forces 14 118 15 [1,6,0,13,11,10,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180053⟩, True.intro⟩, step180054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157186 : Forces 14 118 14 [1,6,0,13,11,10,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172085
  decide +kernel

theorem step157187 : Forces 14 118 14 [1,6,0,0,11,10,8,13,4,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157188 : Forces 14 118 14 [1,6,0,0,11,10,8,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step125748 : Forces 14 118 13 [1,6,0,0,11,10,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157185⟩, step157186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157187⟩, True.intro⟩, step157188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77648 : Forces 14 118 12 [1,6,0,0,11,10,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125748
  decide +kernel

theorem step77649 : Forces 14 118 12 [1,6,0,0,0,10,8,11,4,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x2a52923491c318818c2),(1,p 0x54a52459218c6),(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step77650 : Forces 14 118 12 [1,6,0,0,0,10,8,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step40417 : Forces 14 118 11 [1,6,0,0,0,10,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77646⟩, step77647⟩, step77648⟩, True.intro⟩, True.intro⟩, step77649⟩, True.intro⟩, step77650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40418 : Forces 14 118 11 [1,6,0,0,0,0,8,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40419 : Forces 14 118 11 [1,6,0,0,0,0,8,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21642 : Forces 14 118 10 [1,6,0,0,0,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40414⟩, step40415⟩, step40416⟩, step40417⟩, True.intro⟩, step40418⟩, True.intro⟩, step40419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21643 : Forces 14 118 10 [1,6,0,0,0,0,0,8,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step40420 : Forces 14 118 11 [1,6,9,0,0,0,0,8,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a278c41852082902),(2,p 0xdb6529229482689e68841842082102),(2,p 0x1b294a2279a2108)] ?_
  decide +kernel

theorem step40421 : Forces 14 118 11 [1,6,9,10,0,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 9 [(2,p 0xdaa529229482679a2948),(1,p 0x6d529491e69a2948)] ?_
  decide +kernel

theorem step77651 : Forces 14 118 12 [1,6,9,0,10,0,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step77652 : Forces 14 118 12 [1,6,9,11,10,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 4999 [(185,p 0xdb66a9235482a99062863103186),(741,p 0x36a94a48a52099e318a),(185,p 0x1b54a52489a318a)] ?_
  decide +kernel

theorem step157189 : Forces 14 118 14 [1,6,9,0,10,11,0,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step172086 : Forces 14 118 15 [1,6,9,13,10,11,0,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172087 : Forces 14 118 15 [1,6,9,13,10,11,14,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step172088 : Forces 14 118 15 [1,6,9,13,10,11,0,8,4,14,0,3,2] [] Required := by
  refine priced 10002 [(741,p 0x1b356a1ab48d5a0a92730939439c8),(370,p 0xd5ac39ce)] ?_
  decide +kernel

theorem step172089 : Forces 14 118 15 [1,6,9,13,10,11,0,8,4,0,14,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520a92730939439c8),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step157190 : Forces 14 118 14 [1,6,9,13,10,11,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172087⟩, True.intro⟩, True.intro⟩, step172088⟩, step172089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157191 : Forces 14 118 14 [1,6,9,0,10,11,13,8,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157192 : Forces 14 118 14 [1,6,9,0,10,11,0,8,4,13,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939468c41852082902)] ?_
  decide +kernel

theorem step157193 : Forces 14 118 14 [1,6,9,0,10,11,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125749 : Forces 14 118 13 [1,6,9,0,10,11,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157190⟩, True.intro⟩, True.intro⟩, step157191⟩, True.intro⟩, True.intro⟩, step157192⟩, step157193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77653 : Forces 14 118 12 [1,6,9,0,10,11,0,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125749
  decide +kernel

theorem step77654 : Forces 14 118 12 [1,6,9,0,10,0,11,8,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d5294914a40f18c5162106)] ?_
  decide +kernel

theorem step77655 : Forces 14 118 12 [1,6,9,0,10,0,0,8,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77656 : Forces 14 118 12 [1,6,9,0,10,0,0,8,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40422 : Forces 14 118 11 [1,6,9,0,10,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77652⟩, True.intro⟩, step77653⟩, step77654⟩, True.intro⟩, True.intro⟩, step77655⟩, step77656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77657 : Forces 14 118 12 [1,6,9,0,0,10,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step77658 : Forces 14 118 12 [1,6,9,11,0,10,0,8,4,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48d520a9273111ca40c51862883142),(1,p 0x36d9aa48b520a92730f18a40c51852882942),(4,p 0x6d5294914a4131ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step157194 : Forces 14 118 14 [1,6,9,0,11,10,0,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step172090 : Forces 14 118 15 [1,6,9,13,11,10,0,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172091 : Forces 14 118 15 [1,6,9,13,11,10,14,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step172092 : Forces 14 118 15 [1,6,9,13,11,10,0,8,4,14,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x1b356a1ab48d5a0a94730939439c8),(1,p 0x1b2d6a2241cc)] ?_
  decide +kernel

theorem step172093 : Forces 14 118 15 [1,6,9,13,11,10,0,8,4,0,14,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520a92730939439c8),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step157195 : Forces 14 118 14 [1,6,9,13,11,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172091⟩, True.intro⟩, True.intro⟩, step172092⟩, step172093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157196 : Forces 14 118 14 [1,6,9,0,11,10,13,8,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157197 : Forces 14 118 14 [1,6,9,0,11,10,0,8,4,13,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939468c41852082902)] ?_
  decide +kernel

theorem step157198 : Forces 14 118 14 [1,6,9,0,11,10,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125750 : Forces 14 118 13 [1,6,9,0,11,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157195⟩, True.intro⟩, True.intro⟩, step157196⟩, True.intro⟩, True.intro⟩, step157197⟩, step157198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77659 : Forces 14 118 12 [1,6,9,0,11,10,0,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125750
  decide +kernel

theorem step77660 : Forces 14 118 12 [1,6,9,0,0,10,11,8,4,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xdaa529229481a58841842082102),(2,p 0x36a94a48a5206922106)] ?_
  decide +kernel

theorem step77661 : Forces 14 118 12 [1,6,9,0,0,10,0,8,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77662 : Forces 14 118 12 [1,6,9,0,0,10,0,8,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40423 : Forces 14 118 11 [1,6,9,0,0,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77658⟩, step77659⟩, True.intro⟩, step77660⟩, True.intro⟩, True.intro⟩, step77661⟩, step77662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40424 : Forces 14 118 11 [1,6,9,0,0,0,10,8,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481e6962106)] ?_
  decide +kernel

theorem step40425 : Forces 14 118 11 [1,6,9,0,0,0,0,8,4,10,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a86ad235682a9a268c41852082902),(769,p 0x2d6b226962108),(1539,p 0x1e6962108)] ?_
  decide +kernel

theorem step40426 : Forces 14 118 11 [1,6,9,0,0,0,0,8,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21644 : Forces 14 118 10 [1,6,9,0,0,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40421⟩, step40422⟩, step40423⟩, step40424⟩, True.intro⟩, True.intro⟩, step40425⟩, step40426⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
