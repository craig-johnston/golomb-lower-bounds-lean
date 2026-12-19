import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11764 : Forces 14 118 9 [1,0,6,0,0,0,7,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40971 : Forces 14 118 11 [1,8,6,0,0,0,7,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step40972 : Forces 14 118 11 [1,8,6,10,0,0,7,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8caa520e44f18a40a51852882942),(715,p 0x1b356a2aa9483913c62902946)] ?_
  decide +kernel

theorem step78912 : Forces 14 118 12 [1,8,6,0,10,0,7,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78913 : Forces 14 118 12 [1,8,6,11,10,0,7,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step127252 : Forces 14 118 13 [1,8,6,0,10,11,7,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127253 : Forces 14 118 13 [1,8,6,12,10,11,7,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step158017 : Forces 14 118 14 [1,8,6,0,10,11,7,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158018 : Forces 14 118 14 [1,8,6,13,10,11,7,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step184593 : Forces 14 118 17 [1,8,6,0,10,11,7,12,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184594 : Forces 14 118 17 [1,8,6,16,10,11,7,12,13,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step184595 : Forces 14 118 17 [1,8,6,0,10,11,7,12,13,4,16,3,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step180229 : Forces 14 118 16 [1,8,6,0,10,11,7,12,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172373 : Forces 14 118 15 [1,8,6,0,10,11,7,12,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180229
  decide +kernel

theorem step158019 : Forces 14 118 14 [1,8,6,0,10,11,7,12,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172373
  decide +kernel

theorem step158020 : Forces 14 118 14 [1,8,6,0,10,11,7,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step127254 : Forces 14 118 13 [1,8,6,0,10,11,7,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158019⟩, True.intro⟩, step158020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158021 : Forces 14 118 14 [1,8,6,0,10,11,7,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step158022 : Forces 14 118 14 [1,8,6,13,10,11,7,0,12,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step186324 : Forces 14 118 18 [1,8,6,0,10,11,7,13,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186325 : Forces 14 118 18 [1,8,6,17,10,11,7,13,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step186326 : Forces 14 118 18 [1,8,6,0,10,11,7,13,12,4,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step184596 : Forces 14 118 17 [1,8,6,0,10,11,7,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180230 : Forces 14 118 16 [1,8,6,0,10,11,7,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184596
  decide +kernel

theorem step172374 : Forces 14 118 15 [1,8,6,0,10,11,7,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180230
  decide +kernel

theorem step158023 : Forces 14 118 14 [1,8,6,0,10,11,7,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172374
  decide +kernel

theorem step158024 : Forces 14 118 14 [1,8,6,0,10,11,7,0,12,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step127255 : Forces 14 118 13 [1,8,6,0,10,11,7,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step158021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158023⟩, True.intro⟩, True.intro⟩, step158024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127256 : Forces 14 118 13 [1,8,6,0,10,11,7,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78914 : Forces 14 118 12 [1,8,6,0,10,11,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127254⟩, step127255⟩, True.intro⟩, step127256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78915 : Forces 14 118 12 [1,8,6,0,10,0,7,11,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44731458a41842082102)] ?_
  decide +kernel

theorem step78916 : Forces 14 118 12 [1,8,6,0,10,0,7,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78917 : Forces 14 118 12 [1,8,6,0,10,0,7,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40973 : Forces 14 118 11 [1,8,6,0,10,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78913⟩, True.intro⟩, step78914⟩, True.intro⟩, step78915⟩, step78916⟩, True.intro⟩, step78917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78918 : Forces 14 118 12 [1,8,6,0,0,10,7,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step78919 : Forces 14 118 12 [1,8,6,11,0,10,7,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step127257 : Forces 14 118 13 [1,8,6,0,11,10,7,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127258 : Forces 14 118 13 [1,8,6,12,11,10,7,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step158025 : Forces 14 118 14 [1,8,6,0,11,10,7,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158026 : Forces 14 118 14 [1,8,6,13,11,10,7,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step158027 : Forces 14 118 14 [1,8,6,0,11,10,7,12,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step158028 : Forces 14 118 14 [1,8,6,0,11,10,7,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step127259 : Forces 14 118 13 [1,8,6,0,11,10,7,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158027⟩, True.intro⟩, step158028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158029 : Forces 14 118 14 [1,8,6,0,11,10,7,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step158030 : Forces 14 118 14 [1,8,6,13,11,10,7,0,12,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step186768 : Forces 14 118 19 [1,8,6,0,11,10,7,13,12,4,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186769 : Forces 14 118 19 [1,8,6,18,11,10,7,13,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step186770 : Forces 14 118 19 [1,8,6,0,11,10,7,13,12,4,18,3,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step186327 : Forces 14 118 18 [1,8,6,0,11,10,7,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184597 : Forces 14 118 17 [1,8,6,0,11,10,7,13,12,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186327
  decide +kernel

theorem step180231 : Forces 14 118 16 [1,8,6,0,11,10,7,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184597
  decide +kernel

theorem step172375 : Forces 14 118 15 [1,8,6,0,11,10,7,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180231
  decide +kernel

theorem step158031 : Forces 14 118 14 [1,8,6,0,11,10,7,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172375
  decide +kernel

theorem step158032 : Forces 14 118 14 [1,8,6,0,11,10,7,0,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step127260 : Forces 14 118 13 [1,8,6,0,11,10,7,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step158029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158031⟩, True.intro⟩, True.intro⟩, step158032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127261 : Forces 14 118 13 [1,8,6,0,11,10,7,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78920 : Forces 14 118 12 [1,8,6,0,11,10,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127259⟩, step127260⟩, True.intro⟩, step127261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78921 : Forces 14 118 12 [1,8,6,0,0,10,7,11,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a525029271e58a41842082102)] ?_
  decide +kernel

theorem step78922 : Forces 14 118 12 [1,8,6,0,0,10,7,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78923 : Forces 14 118 12 [1,8,6,0,0,10,7,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40974 : Forces 14 118 11 [1,8,6,0,0,10,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78919⟩, step78920⟩, True.intro⟩, True.intro⟩, step78921⟩, step78922⟩, True.intro⟩, step78923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40975 : Forces 14 118 11 [1,8,6,0,0,0,7,10,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step40976 : Forces 14 118 11 [1,8,6,0,0,0,7,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40977 : Forces 14 118 11 [1,8,6,0,0,0,7,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21899 : Forces 14 118 10 [1,8,6,0,0,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40972⟩, step40973⟩, step40974⟩, True.intro⟩, step40975⟩, step40976⟩, True.intro⟩, step40977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11765 : Forces 14 118 9 [1,8,6,0,0,0,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21899
  decide +kernel

theorem step11766 : Forces 14 118 9 [1,0,6,8,0,0,7,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c99e394818a3162882),(666,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step21900 : Forces 14 118 10 [1,0,6,0,8,0,7,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78924 : Forces 14 118 12 [1,9,6,0,8,0,7,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78925 : Forces 14 118 12 [1,9,6,11,8,0,7,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step127262 : Forces 14 118 13 [1,9,6,0,8,11,7,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127263 : Forces 14 118 13 [1,9,6,12,8,11,7,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step127264 : Forces 14 118 13 [1,9,6,0,8,11,7,12,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step127265 : Forces 14 118 13 [1,9,6,0,8,11,7,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127266 : Forces 14 118 13 [1,9,6,0,8,11,7,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78926 : Forces 14 118 12 [1,9,6,0,8,11,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127264⟩, step127265⟩, True.intro⟩, step127266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127267 : Forces 14 118 13 [1,9,6,0,8,0,7,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127268 : Forces 14 118 13 [1,9,6,12,8,0,7,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step158033 : Forces 14 118 14 [1,9,6,0,8,12,7,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158034 : Forces 14 118 14 [1,9,6,13,8,12,7,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step158035 : Forces 14 118 14 [1,9,6,0,8,12,7,11,13,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x1b356a1ab48b5a078c41852082902),(172,p 0xd9ab50d5a468a41842082102)] ?_
  decide +kernel

theorem step158036 : Forces 14 118 14 [1,9,6,0,8,12,7,11,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127269 : Forces 14 118 13 [1,9,6,0,8,12,7,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158035⟩, True.intro⟩, step158036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127270 : Forces 14 118 13 [1,9,6,0,8,0,7,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127271 : Forces 14 118 13 [1,9,6,0,8,0,7,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78927 : Forces 14 118 12 [1,9,6,0,8,0,7,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127268⟩, True.intro⟩, step127269⟩, True.intro⟩, True.intro⟩, step127270⟩, True.intro⟩, step127271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78928 : Forces 14 118 12 [1,9,6,0,8,0,7,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78929 : Forces 14 118 12 [1,9,6,0,8,0,7,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40978 : Forces 14 118 11 [1,9,6,0,8,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78925⟩, True.intro⟩, step78926⟩, True.intro⟩, step78927⟩, step78928⟩, True.intro⟩, step78929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21901 : Forces 14 118 10 [1,9,6,0,8,0,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40978
  decide +kernel

theorem step21902 : Forces 14 118 10 [1,0,6,9,8,0,7,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21903 : Forces 14 118 10 [1,0,6,0,8,9,7,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21904 : Forces 14 118 10 [1,0,6,0,8,0,7,9,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step21905 : Forces 14 118 10 [1,0,6,0,8,0,7,0,9,4,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21906 : Forces 14 118 10 [1,0,6,0,8,0,7,0,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f1883162882),(2,p 0x1554941c88e628d1083122082),(2,p 0x4d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11767 : Forces 14 118 9 [1,0,6,0,8,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21901⟩, True.intro⟩, step21902⟩, True.intro⟩, step21903⟩, True.intro⟩, step21904⟩, step21905⟩, True.intro⟩, step21906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21907 : Forces 14 118 10 [1,0,6,0,0,8,7,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21908 : Forces 14 118 10 [1,9,6,0,0,8,7,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21909 : Forces 14 118 10 [1,0,6,9,0,8,7,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step21910 : Forces 14 118 10 [1,0,6,0,9,8,7,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21911 : Forces 14 118 10 [1,0,6,0,0,8,7,9,0,4,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21912 : Forces 14 118 10 [1,0,6,0,0,8,7,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21913 : Forces 14 118 10 [1,0,6,0,0,8,7,0,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b5ca41c4a0c44f1883162882),(2,p 0x1554941c420c3cd1083122082),(2,p 0x26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11768 : Forces 14 118 9 [1,0,6,0,0,8,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21908⟩, True.intro⟩, step21909⟩, step21910⟩, True.intro⟩, True.intro⟩, step21911⟩, step21912⟩, True.intro⟩, step21913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11769 : Forces 14 118 9 [1,0,6,0,0,0,7,8,0,4,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11770 : Forces 14 118 9 [1,0,6,0,0,0,7,0,8,4,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11771 : Forces 14 118 9 [1,0,6,0,0,0,7,0,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f1883162882),(2,p 0x2aa9283913cd1083122082),(2,p 0x9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4953 : Forces 14 118 8 [1,0,6,0,0,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11765⟩, True.intro⟩, step11766⟩, step11767⟩, step11768⟩, True.intro⟩, step11769⟩, step11770⟩, True.intro⟩, step11771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11772 : Forces 14 118 9 [1,0,6,0,0,0,0,7,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f1883162882),(2,p 0x1b356a2a52504d13cd1083122082),(2,p 0xd5ac99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40979 : Forces 14 118 11 [1,8,6,0,0,0,0,7,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step40980 : Forces 14 118 11 [1,8,6,10,0,0,0,7,0,4,0,3,2] [] Required := by
  refine priced 9998 [(1111,p 0x6cd5a8b94941544f18a40a51852882942),(370,p 0xd9ab51529282689a2948),(371,p 0x25291e318c)] ?_
  decide +kernel

theorem step78930 : Forces 14 118 12 [1,8,6,0,10,0,0,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78931 : Forces 14 118 12 [1,8,6,11,10,0,0,7,0,4,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step127272 : Forces 14 118 13 [1,8,6,0,10,11,0,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127273 : Forces 14 118 13 [1,8,6,12,10,11,0,7,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158037 : Forces 14 118 14 [1,8,6,0,10,11,12,7,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158038 : Forces 14 118 14 [1,8,6,13,10,11,12,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step158039 : Forces 14 118 14 [1,8,6,0,10,11,12,7,13,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step158040 : Forces 14 118 14 [1,8,6,0,10,11,12,7,0,4,13,3,2] [] Required := by
  refine priced 10008 [(313,p 0x366a50312712930949488c41852082902),(1250,p 0x2a4a502527162106),(2500,p 0x2108)] ?_
  decide +kernel

theorem step127274 : Forces 14 118 13 [1,8,6,0,10,11,12,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158039⟩, True.intro⟩, step158040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127275 : Forces 14 118 13 [1,8,6,0,10,11,0,7,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step127276 : Forces 14 118 13 [1,8,6,0,10,11,0,7,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78932 : Forces 14 118 12 [1,8,6,0,10,11,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127273⟩, True.intro⟩, True.intro⟩, step127274⟩, True.intro⟩, step127275⟩, True.intro⟩, step127276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78933 : Forces 14 118 12 [1,8,6,0,10,0,11,7,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44731458a41842082102)] ?_
  decide +kernel

theorem step78934 : Forces 14 118 12 [1,8,6,0,10,0,0,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78935 : Forces 14 118 12 [1,8,6,0,10,0,0,7,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40981 : Forces 14 118 11 [1,8,6,0,10,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78931⟩, True.intro⟩, step78932⟩, step78933⟩, True.intro⟩, step78934⟩, True.intro⟩, step78935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78936 : Forces 14 118 12 [1,8,6,0,0,10,0,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step78937 : Forces 14 118 12 [1,8,6,11,0,10,0,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127277 : Forces 14 118 13 [1,8,6,0,11,10,0,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127278 : Forces 14 118 13 [1,8,6,12,11,10,0,7,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step158041 : Forces 14 118 14 [1,8,6,0,11,10,12,7,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158042 : Forces 14 118 14 [1,8,6,13,11,10,12,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step158043 : Forces 14 118 14 [1,8,6,0,11,10,12,7,13,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step158044 : Forces 14 118 14 [1,8,6,0,11,10,12,7,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 13 22 ?_
  decide +kernel

theorem step127279 : Forces 14 118 13 [1,8,6,0,11,10,12,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158043⟩, True.intro⟩, step158044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127280 : Forces 14 118 13 [1,8,6,0,11,10,0,7,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step127281 : Forces 14 118 13 [1,8,6,0,11,10,0,7,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78938 : Forces 14 118 12 [1,8,6,0,11,10,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127278⟩, True.intro⟩, True.intro⟩, step127279⟩, True.intro⟩, step127280⟩, True.intro⟩, step127281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78939 : Forces 14 118 12 [1,8,6,0,0,10,11,7,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a525029271e58a41842082102)] ?_
  decide +kernel

theorem step78940 : Forces 14 118 12 [1,8,6,0,0,10,0,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78941 : Forces 14 118 12 [1,8,6,0,0,10,0,7,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40982 : Forces 14 118 11 [1,8,6,0,0,10,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78937⟩, step78938⟩, True.intro⟩, step78939⟩, True.intro⟩, step78940⟩, True.intro⟩, step78941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40983 : Forces 14 118 11 [1,8,6,0,0,0,10,7,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step40984 : Forces 14 118 11 [1,8,6,0,0,0,0,7,10,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40985 : Forces 14 118 11 [1,8,6,0,0,0,0,7,0,4,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21914 : Forces 14 118 10 [1,8,6,0,0,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40980⟩, step40981⟩, step40982⟩, step40983⟩, True.intro⟩, step40984⟩, True.intro⟩, step40985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11773 : Forces 14 118 9 [1,8,6,0,0,0,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21914
  decide +kernel

theorem step11774 : Forces 14 118 9 [1,0,6,8,0,0,0,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0xd9ab51b2d282a9a2394818a3162882),(322,p 0xd9ab51729282a99e314818a3162882),(161,p 0xd9ab51529282689e314814a3122082),(323,p 0x6cd5a8a94941344f18a4122082),(161,p 0x6cd5a8a94941344d14a4122082),(162,p 0x6cb5a8a9494113cd14a4122082)] ?_
  decide +kernel

theorem step21915 : Forces 14 118 10 [1,0,6,0,8,0,0,7,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78942 : Forces 14 118 12 [1,9,6,0,8,0,0,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78943 : Forces 14 118 12 [1,9,6,11,8,0,0,7,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step127282 : Forces 14 118 13 [1,9,6,0,8,11,0,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127283 : Forces 14 118 13 [1,9,6,12,8,11,0,7,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step127284 : Forces 14 118 13 [1,9,6,0,8,11,12,7,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step127285 : Forces 14 118 13 [1,9,6,0,8,11,0,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127286 : Forces 14 118 13 [1,9,6,0,8,11,0,7,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78944 : Forces 14 118 12 [1,9,6,0,8,11,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127283⟩, True.intro⟩, True.intro⟩, step127284⟩, True.intro⟩, step127285⟩, True.intro⟩, step127286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127287 : Forces 14 118 13 [1,9,6,0,8,0,11,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127288 : Forces 14 118 13 [1,9,6,12,8,0,11,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step158045 : Forces 14 118 14 [1,9,6,0,8,12,11,7,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158046 : Forces 14 118 14 [1,9,6,13,8,12,11,7,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step158047 : Forces 14 118 14 [1,9,6,0,8,12,11,7,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step158048 : Forces 14 118 14 [1,9,6,0,8,12,11,7,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127289 : Forces 14 118 13 [1,9,6,0,8,12,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158047⟩, True.intro⟩, step158048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127290 : Forces 14 118 13 [1,9,6,0,8,0,11,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127291 : Forces 14 118 13 [1,9,6,0,8,0,11,7,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78945 : Forces 14 118 12 [1,9,6,0,8,0,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127288⟩, True.intro⟩, step127289⟩, True.intro⟩, True.intro⟩, step127290⟩, True.intro⟩, step127291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78946 : Forces 14 118 12 [1,9,6,0,8,0,0,7,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78947 : Forces 14 118 12 [1,9,6,0,8,0,0,7,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40986 : Forces 14 118 11 [1,9,6,0,8,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78943⟩, True.intro⟩, step78944⟩, step78945⟩, True.intro⟩, step78946⟩, True.intro⟩, step78947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21916 : Forces 14 118 10 [1,9,6,0,8,0,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40986
  decide +kernel

theorem step21917 : Forces 14 118 10 [1,0,6,9,8,0,0,7,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21918 : Forces 14 118 10 [1,0,6,0,8,9,0,7,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step21919 : Forces 14 118 10 [1,0,6,0,8,0,9,7,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step21920 : Forces 14 118 10 [1,0,6,0,8,0,0,7,9,4,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad22d682a990628f1883162882),(217,p 0xd5ac89e318a10840e1882)] ?_
  decide +kernel

theorem step21921 : Forces 14 118 10 [1,0,6,0,8,0,0,7,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f1883162882),(2,p 0x1529282688e628d1083122082),(2,p 0x4c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11775 : Forces 14 118 9 [1,0,6,0,8,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21916⟩, True.intro⟩, step21917⟩, True.intro⟩, step21918⟩, step21919⟩, True.intro⟩, step21920⟩, True.intro⟩, step21921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21922 : Forces 14 118 10 [1,0,6,0,0,8,0,7,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78948 : Forces 14 118 12 [1,9,6,0,0,8,0,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step78949 : Forces 14 118 12 [1,9,6,11,0,8,0,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127292 : Forces 14 118 13 [1,9,6,0,11,8,0,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127293 : Forces 14 118 13 [1,9,6,12,11,8,0,7,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step127294 : Forces 14 118 13 [1,9,6,0,11,8,12,7,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step127295 : Forces 14 118 13 [1,9,6,0,11,8,0,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127296 : Forces 14 118 13 [1,9,6,0,11,8,0,7,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78950 : Forces 14 118 12 [1,9,6,0,11,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127293⟩, True.intro⟩, True.intro⟩, step127294⟩, True.intro⟩, step127295⟩, True.intro⟩, step127296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127297 : Forces 14 118 13 [1,9,6,0,0,8,11,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127298 : Forces 14 118 13 [1,9,6,12,0,8,11,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step158049 : Forces 14 118 14 [1,9,6,0,12,8,11,7,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158050 : Forces 14 118 14 [1,9,6,13,12,8,11,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step158051 : Forces 14 118 14 [1,9,6,0,12,8,11,7,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step158052 : Forces 14 118 14 [1,9,6,0,12,8,11,7,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127299 : Forces 14 118 13 [1,9,6,0,12,8,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158051⟩, True.intro⟩, step158052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127300 : Forces 14 118 13 [1,9,6,0,0,8,11,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127301 : Forces 14 118 13 [1,9,6,0,0,8,11,7,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78951 : Forces 14 118 12 [1,9,6,0,0,8,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127298⟩, step127299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127300⟩, True.intro⟩, step127301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78952 : Forces 14 118 12 [1,9,6,0,0,8,0,7,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78953 : Forces 14 118 12 [1,9,6,0,0,8,0,7,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40987 : Forces 14 118 11 [1,9,6,0,0,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78949⟩, step78950⟩, True.intro⟩, step78951⟩, True.intro⟩, step78952⟩, True.intro⟩, step78953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21923 : Forces 14 118 10 [1,9,6,0,0,8,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40987
  decide +kernel

theorem step21924 : Forces 14 118 10 [1,0,6,9,0,8,0,7,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step21925 : Forces 14 118 10 [1,0,6,0,9,8,0,7,0,4,0,3,2] [] Required := by
  refine priced 9998 [(339,p 0x6cd5a8d9a941528e61272911c831a3082),(169,p 0x6cd5a8d98941528e610728f1883162882),(255,p 0x6cd5a8a94941120e60e728d1483122082),(423,p 0x6cd5a8a94941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step21926 : Forces 14 118 10 [1,0,6,0,0,8,9,7,0,4,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21927 : Forces 14 118 10 [1,0,6,0,0,8,0,7,9,4,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21928 : Forces 14 118 10 [1,0,6,0,0,8,0,7,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f1883162882),(2,p 0x1529282641cc3cd1083122082),(2,p 0x4c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11776 : Forces 14 118 9 [1,0,6,0,0,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21923⟩, True.intro⟩, step21924⟩, step21925⟩, True.intro⟩, step21926⟩, True.intro⟩, step21927⟩, True.intro⟩, step21928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11777 : Forces 14 118 9 [1,0,6,0,0,0,8,7,0,4,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11778 : Forces 14 118 9 [1,0,6,0,0,0,0,7,8,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab50d5a46ad055544f1883162882),(454,p 0xd9ab50d5a45ad055344d1883162882),(455,p 0x1e318c10840e1882),(454,p 0x18c60a1082)] ?_
  decide +kernel

theorem step11779 : Forces 14 118 9 [1,0,6,0,0,0,0,7,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f1883162882),(2,p 0x2a52504d13cd1083122082),(2,p 0x99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4954 : Forces 14 118 8 [1,0,6,0,0,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11773⟩, True.intro⟩, step11774⟩, step11775⟩, step11776⟩, step11777⟩, True.intro⟩, step11778⟩, True.intro⟩, step11779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4955 : Forces 14 118 8 [1,0,6,0,0,0,0,0,7,4,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab49755544f1883162882),(263,p 0x1b356a1ab49755344f1883162882),(263,p 0x1b356a1ab49555344d1883162882),(264,p 0x1b356a1ab4955513cb1483122082),(263,p 0x113cd14a50e1882),(526,p 0x18c60a1082)] ?_
  decide +kernel

theorem step4956 : Forces 14 118 8 [1,0,6,0,0,0,0,0,0,4,7,3,2] [] Required := by
  refine priced 58 [(4,p 0x6d755344f1883162882),(2,p 0x5554d13cd1083122082),(2,p 0x134d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2107 : Forces 14 118 7 [1,0,0,6,0,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46d75534472906962882),(1,p 0x366ad45554d13c62904922082)] ?_
  decide +kernel

theorem step4957 : Forces 14 118 8 [1,0,0,0,6,0,0,0,0,4,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755320c51e6962882),(2,p 0x366ad45554d11cc51a4922082),(2,p 0x6ad64d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
