import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21020 : Forces 14 118 10 [1,6,8,0,0,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a278c41852082902),(2,p 0x1b6d554941c89e68841842082102),(2,p 0x1b5534c841c79a2108)] ?_
  decide +kernel

theorem step21021 : Forces 14 118 10 [1,6,8,9,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0xdb6daa520e4cf1ca40a51852882942),(555,p 0x36daa99283913c62902946),(556,p 0x1b5554c841c7962948),(555,p 0x154d121071e294a)] ?_
  decide +kernel

theorem step39023 : Forces 14 118 11 [1,6,8,0,9,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step39024 : Forces 14 118 11 [1,6,8,10,9,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step39025 : Forces 14 118 11 [1,6,8,0,9,10,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step39026 : Forces 14 118 11 [1,6,8,0,9,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step74328 : Forces 14 118 12 [1,6,8,0,9,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step74329 : Forces 14 118 12 [1,6,8,11,9,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step74330 : Forces 14 118 12 [1,6,8,0,9,11,4,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step74331 : Forces 14 118 12 [1,6,8,0,9,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step121741 : Forces 14 118 13 [1,6,8,0,9,0,4,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step121742 : Forces 14 118 13 [1,6,8,12,9,0,4,0,10,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step121743 : Forces 14 118 13 [1,6,8,0,9,12,4,0,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step154963 : Forces 14 118 14 [1,6,8,0,9,0,4,12,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step154964 : Forces 14 118 14 [1,6,8,13,9,0,4,12,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step154965 : Forces 14 118 14 [1,6,8,0,9,13,4,12,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step154966 : Forces 14 118 14 [1,6,8,0,9,0,4,12,10,11,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step121744 : Forces 14 118 13 [1,6,8,0,9,0,4,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step154963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154964⟩, True.intro⟩, step154965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121745 : Forces 14 118 13 [1,6,8,0,9,0,4,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74332 : Forces 14 118 12 [1,6,8,0,9,0,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step121741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121742⟩, True.intro⟩, step121743⟩, True.intro⟩, step121744⟩, True.intro⟩, True.intro⟩, step121745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74333 : Forces 14 118 12 [1,6,8,0,9,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39027 : Forces 14 118 11 [1,6,8,0,9,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74329⟩, True.intro⟩, step74330⟩, True.intro⟩, step74331⟩, True.intro⟩, step74332⟩, step74333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74334 : Forces 14 118 12 [1,6,8,0,9,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step74335 : Forces 14 118 12 [1,6,8,11,9,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step74336 : Forces 14 118 12 [1,6,8,0,9,11,4,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step74337 : Forces 14 118 12 [1,6,8,0,9,0,4,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step121746 : Forces 14 118 13 [1,6,8,0,9,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step121747 : Forces 14 118 13 [1,6,8,12,9,0,4,0,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step121748 : Forces 14 118 13 [1,6,8,0,9,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step154967 : Forces 14 118 14 [1,6,8,0,9,0,4,12,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step154968 : Forces 14 118 14 [1,6,8,13,9,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step186665 : Forces 14 118 19 [1,6,8,0,9,13,4,12,11,10,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186666 : Forces 14 118 19 [1,6,8,18,9,13,4,12,11,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step186667 : Forces 14 118 19 [1,6,8,0,9,13,4,12,11,10,18,3,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step186068 : Forces 14 118 18 [1,6,8,0,9,13,4,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step186665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184155 : Forces 14 118 17 [1,6,8,0,9,13,4,12,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186068
  decide +kernel

theorem step179331 : Forces 14 118 16 [1,6,8,0,9,13,4,12,11,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184155
  decide +kernel

theorem step170811 : Forces 14 118 15 [1,6,8,0,9,13,4,12,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179331
  decide +kernel

theorem step154969 : Forces 14 118 14 [1,6,8,0,9,13,4,12,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170811
  decide +kernel

theorem step154970 : Forces 14 118 14 [1,6,8,0,9,0,4,12,11,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step121749 : Forces 14 118 13 [1,6,8,0,9,0,4,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step154967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154968⟩, True.intro⟩, step154969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121750 : Forces 14 118 13 [1,6,8,0,9,0,4,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74338 : Forces 14 118 12 [1,6,8,0,9,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step121746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121747⟩, True.intro⟩, step121748⟩, True.intro⟩, step121749⟩, True.intro⟩, True.intro⟩, step121750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74339 : Forces 14 118 12 [1,6,8,0,9,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39028 : Forces 14 118 11 [1,6,8,0,9,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74335⟩, True.intro⟩, step74336⟩, True.intro⟩, step74337⟩, step74338⟩, True.intro⟩, step74339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39029 : Forces 14 118 11 [1,6,8,0,9,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21022 : Forces 14 118 10 [1,6,8,0,9,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39024⟩, True.intro⟩, step39025⟩, True.intro⟩, step39026⟩, step39027⟩, step39028⟩, step39029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39030 : Forces 14 118 11 [1,6,8,0,0,9,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step39031 : Forces 14 118 11 [1,6,8,10,0,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b6d54c941c420c3c62902946),(1,p 0xdaeaa64a0e21061e2948)] ?_
  decide +kernel

theorem step74340 : Forces 14 118 12 [1,6,8,0,10,9,4,0,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6d7290712830841478c41852082902),(2,p 0x36daaa92838841868841842082102),(2,p 0x1b5534c841c2108)] ?_
  decide +kernel

theorem step74341 : Forces 14 118 12 [1,6,8,11,10,9,4,0,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step74342 : Forces 14 118 12 [1,6,8,0,10,9,4,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step121751 : Forces 14 118 13 [1,6,8,0,10,9,4,0,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step121752 : Forces 14 118 13 [1,6,8,12,10,9,4,0,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step121753 : Forces 14 118 13 [1,6,8,0,10,9,4,12,11,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step121754 : Forces 14 118 13 [1,6,8,0,10,9,4,0,11,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step121755 : Forces 14 118 13 [1,6,8,0,10,9,4,0,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74343 : Forces 14 118 12 [1,6,8,0,10,9,4,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121753⟩, True.intro⟩, step121754⟩, step121755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121756 : Forces 14 118 13 [1,6,8,0,10,9,4,0,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step121757 : Forces 14 118 13 [1,6,8,12,10,9,4,0,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step121758 : Forces 14 118 13 [1,6,8,0,10,9,4,12,0,11,0,3,2] [] Required := by
  refine priced 9997 [(571,p 0xd9ab51b292814938949878e41862083102),(1429,p 0x1ab5894a42108),(571,p 0x16b5894a42108),(2286,p 0x4a52)] ?_
  decide +kernel

theorem step121759 : Forces 14 118 13 [1,6,8,0,10,9,4,0,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step121760 : Forces 14 118 13 [1,6,8,0,10,9,4,0,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74344 : Forces 14 118 12 [1,6,8,0,10,9,4,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121758⟩, step121759⟩, True.intro⟩, step121760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74345 : Forces 14 118 12 [1,6,8,0,10,9,4,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39032 : Forces 14 118 11 [1,6,8,0,10,9,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74342⟩, step74343⟩, step74344⟩, step74345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39033 : Forces 14 118 11 [1,6,8,0,0,9,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step74346 : Forces 14 118 12 [1,6,8,0,0,9,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step74347 : Forces 14 118 12 [1,6,8,11,0,9,4,0,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb652924c941c420c3c62902946),(1,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step121761 : Forces 14 118 13 [1,6,8,0,11,9,4,0,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step121762 : Forces 14 118 13 [1,6,8,12,11,9,4,0,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step121763 : Forces 14 118 13 [1,6,8,0,11,9,4,12,10,0,0,3,2] [] Required := by
  refine priced 9999 [(606,p 0xdb66a92294814a38a51878e41862083102),(1515,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step184156 : Forces 14 118 17 [1,6,8,0,11,9,4,0,10,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step184157 : Forces 14 118 17 [1,6,8,16,11,9,4,0,10,12,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step184158 : Forces 14 118 17 [1,6,8,0,11,9,4,16,10,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step184159 : Forces 14 118 17 [1,6,8,0,11,9,4,0,10,12,16,3,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2108)] ?_
  decide +kernel

theorem step179332 : Forces 14 118 16 [1,6,8,0,11,9,4,0,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step184156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184158⟩, True.intro⟩, True.intro⟩, step184159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170812 : Forces 14 118 15 [1,6,8,0,11,9,4,0,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179332
  decide +kernel

theorem step154971 : Forces 14 118 14 [1,6,8,0,11,9,4,0,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170812
  decide +kernel

theorem step121764 : Forces 14 118 13 [1,6,8,0,11,9,4,0,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154971
  decide +kernel

theorem step121765 : Forces 14 118 13 [1,6,8,0,11,9,4,0,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74348 : Forces 14 118 12 [1,6,8,0,11,9,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step121761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121763⟩, True.intro⟩, step121764⟩, step121765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74349 : Forces 14 118 12 [1,6,8,0,0,9,4,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step121766 : Forces 14 118 13 [1,6,8,0,0,9,4,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step184160 : Forces 14 118 17 [1,6,8,12,0,9,4,0,10,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step186069 : Forces 14 118 18 [1,6,8,12,16,9,4,0,10,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step186070 : Forces 14 118 18 [1,6,8,12,16,9,4,17,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step186071 : Forces 14 118 18 [1,6,8,12,16,9,4,0,10,11,17,3,2] [] Required := by
  refine collision 2 4 10 12 20 ?_
  decide +kernel

theorem step184161 : Forces 14 118 17 [1,6,8,12,16,9,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step186069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186070⟩, True.intro⟩, True.intro⟩, step186071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184162 : Forces 14 118 17 [1,6,8,12,0,9,4,16,10,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 26 ?_
  decide +kernel

theorem step184163 : Forces 14 118 17 [1,6,8,12,0,9,4,0,10,11,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step179333 : Forces 14 118 16 [1,6,8,12,0,9,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step184160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184161⟩, True.intro⟩, True.intro⟩, step184162⟩, True.intro⟩, True.intro⟩, step184163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170813 : Forces 14 118 15 [1,6,8,12,0,9,4,0,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179333
  decide +kernel

theorem step154972 : Forces 14 118 14 [1,6,8,12,0,9,4,0,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170813
  decide +kernel

theorem step121767 : Forces 14 118 13 [1,6,8,12,0,9,4,0,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154972
  decide +kernel

theorem step121768 : Forces 14 118 13 [1,6,8,0,12,9,4,0,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step121769 : Forces 14 118 13 [1,6,8,0,0,9,4,12,10,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1e68841842082102),(1,p 0x356b1a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step121770 : Forces 14 118 13 [1,6,8,0,0,9,4,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74350 : Forces 14 118 12 [1,6,8,0,0,9,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step121766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121767⟩, step121768⟩, True.intro⟩, True.intro⟩, step121769⟩, True.intro⟩, True.intro⟩, step121770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74351 : Forces 14 118 12 [1,6,8,0,0,9,4,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39034 : Forces 14 118 11 [1,6,8,0,0,9,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74347⟩, step74348⟩, True.intro⟩, True.intro⟩, step74349⟩, True.intro⟩, step74350⟩, step74351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74352 : Forces 14 118 12 [1,6,8,0,0,9,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step74353 : Forces 14 118 12 [1,6,8,11,0,9,4,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab5154c941c420c3c52902946),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step121771 : Forces 14 118 13 [1,6,8,0,11,9,4,0,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step121772 : Forces 14 118 13 [1,6,8,12,11,9,4,0,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step121773 : Forces 14 118 13 [1,6,8,0,11,9,4,12,0,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step184164 : Forces 14 118 17 [1,6,8,0,11,9,4,0,12,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step184165 : Forces 14 118 17 [1,6,8,16,11,9,4,0,12,10,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step184166 : Forces 14 118 17 [1,6,8,0,11,9,4,16,12,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step184167 : Forces 14 118 17 [1,6,8,0,11,9,4,0,12,10,16,3,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2108)] ?_
  decide +kernel

theorem step179334 : Forces 14 118 16 [1,6,8,0,11,9,4,0,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step184164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184166⟩, True.intro⟩, True.intro⟩, step184167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170814 : Forces 14 118 15 [1,6,8,0,11,9,4,0,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179334
  decide +kernel

theorem step154973 : Forces 14 118 14 [1,6,8,0,11,9,4,0,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170814
  decide +kernel

theorem step121774 : Forces 14 118 13 [1,6,8,0,11,9,4,0,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154973
  decide +kernel

theorem step121775 : Forces 14 118 13 [1,6,8,0,11,9,4,0,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74354 : Forces 14 118 12 [1,6,8,0,11,9,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step121771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121773⟩, step121774⟩, True.intro⟩, step121775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74355 : Forces 14 118 12 [1,6,8,0,0,9,4,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step121776 : Forces 14 118 13 [1,6,8,0,0,9,4,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step121777 : Forces 14 118 13 [1,6,8,12,0,9,4,0,11,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a264a0e21061e2948),(1666,p 0x8420294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step121778 : Forces 14 118 13 [1,6,8,0,12,9,4,0,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step121779 : Forces 14 118 13 [1,6,8,0,0,9,4,12,11,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1e68841842082102),(1,p 0x356b1a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step121780 : Forces 14 118 13 [1,6,8,0,0,9,4,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74356 : Forces 14 118 12 [1,6,8,0,0,9,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step121776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121777⟩, step121778⟩, True.intro⟩, True.intro⟩, step121779⟩, True.intro⟩, True.intro⟩, step121780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74357 : Forces 14 118 12 [1,6,8,0,0,9,4,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39035 : Forces 14 118 11 [1,6,8,0,0,9,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74353⟩, step74354⟩, True.intro⟩, True.intro⟩, step74355⟩, step74356⟩, True.intro⟩, step74357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39036 : Forces 14 118 11 [1,6,8,0,0,9,4,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21023 : Forces 14 118 10 [1,6,8,0,0,9,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39031⟩, step39032⟩, True.intro⟩, True.intro⟩, step39033⟩, step39034⟩, step39035⟩, step39036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39037 : Forces 14 118 11 [1,6,8,0,0,0,4,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a278c41852082902),(2,p 0xdb6a94940949c89e68841842082102),(2,p 0x6d54c94a079a2108)] ?_
  decide +kernel

theorem step39038 : Forces 14 118 11 [1,6,8,10,0,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db5494a04a4e44f18a40a51852882942),(1667,p 0xdaaa92940949c8962948)] ?_
  decide +kernel

theorem step74358 : Forces 14 118 12 [1,6,8,0,10,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step74359 : Forces 14 118 12 [1,6,8,11,10,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step74360 : Forces 14 118 12 [1,6,8,0,10,11,4,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step121781 : Forces 14 118 13 [1,6,8,0,10,0,4,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step121782 : Forces 14 118 13 [1,6,8,12,10,0,4,9,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step121783 : Forces 14 118 13 [1,6,8,0,10,12,4,9,11,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6ca5282108),(6667,p 0xa5282108)] ?_
  decide +kernel

theorem step184168 : Forces 14 118 17 [1,6,8,0,10,0,4,9,11,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step184169 : Forces 14 118 17 [1,6,8,16,10,0,4,9,11,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step184170 : Forces 14 118 17 [1,6,8,0,10,16,4,9,11,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step184171 : Forces 14 118 17 [1,6,8,0,10,0,4,9,11,12,16,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x44731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step179335 : Forces 14 118 16 [1,6,8,0,10,0,4,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step184168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184169⟩, True.intro⟩, step184170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170815 : Forces 14 118 15 [1,6,8,0,10,0,4,9,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179335
  decide +kernel

theorem step154974 : Forces 14 118 14 [1,6,8,0,10,0,4,9,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170815
  decide +kernel

theorem step121784 : Forces 14 118 13 [1,6,8,0,10,0,4,9,11,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step154974
  decide +kernel

theorem step121785 : Forces 14 118 13 [1,6,8,0,10,0,4,9,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74361 : Forces 14 118 12 [1,6,8,0,10,0,4,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121782⟩, True.intro⟩, step121783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121784⟩, step121785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121786 : Forces 14 118 13 [1,6,8,0,10,0,4,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step121787 : Forces 14 118 13 [1,6,8,12,10,0,4,9,0,11,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step121788 : Forces 14 118 13 [1,6,8,0,10,12,4,9,0,11,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cd5a8a94940949c68a41852082902),(3333,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step121789 : Forces 14 118 13 [1,6,8,0,10,0,4,9,12,11,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad444731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step121790 : Forces 14 118 13 [1,6,8,0,10,0,4,9,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74362 : Forces 14 118 12 [1,6,8,0,10,0,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121787⟩, True.intro⟩, step121788⟩, True.intro⟩, True.intro⟩, step121789⟩, True.intro⟩, step121790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74363 : Forces 14 118 12 [1,6,8,0,10,0,4,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39039 : Forces 14 118 11 [1,6,8,0,10,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74359⟩, True.intro⟩, step74360⟩, True.intro⟩, True.intro⟩, step74361⟩, step74362⟩, step74363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39040 : Forces 14 118 11 [1,6,8,0,0,10,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step39041 : Forces 14 118 11 [1,6,8,0,0,0,4,9,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6d529491e5922106),(3334,p 0xa5286962108)] ?_
  decide +kernel

theorem step39042 : Forces 14 118 11 [1,6,8,0,0,0,4,9,0,10,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a8a94940a49c8a258a41842082102),(555,p 0x6cd5a8a94940a49c89e58a41842082102),(556,p 0x6cd5a8a94940949c89e58a41842082102),(555,p 0x25291e294a)] ?_
  decide +kernel

theorem step39043 : Forces 14 118 11 [1,6,8,0,0,0,4,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21024 : Forces 14 118 10 [1,6,8,0,0,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39038⟩, step39039⟩, step39040⟩, True.intro⟩, True.intro⟩, step39041⟩, step39042⟩, step39043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39044 : Forces 14 118 11 [1,6,8,0,0,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step39045 : Forces 14 118 11 [1,6,8,10,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35492a520e4cf1ca40a51852882942),(666,p 0xdaa52924c941c79a2948),(667,p 0xdaa52924c841c79a2948),(667,p 0xa528318c)] ?_
  decide +kernel

theorem step74364 : Forces 14 118 12 [1,6,8,0,10,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step74365 : Forces 14 118 12 [1,6,8,11,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step74366 : Forces 14 118 12 [1,6,8,0,10,11,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step74367 : Forces 14 118 12 [1,6,8,0,10,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step121791 : Forces 14 118 13 [1,6,8,0,10,0,4,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step121792 : Forces 14 118 13 [1,6,8,12,10,0,4,0,9,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step154975 : Forces 14 118 14 [1,6,8,0,10,12,4,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154976 : Forces 14 118 14 [1,6,8,13,10,12,4,0,9,11,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xd9ab50d5a4a94838a418420a),(312,p 0x6cd5a86ad254a41c4a0c),(625,p 0x6cd5a85ad254941c4a0c)] ?_
  decide +kernel

theorem step154977 : Forces 14 118 14 [1,6,8,0,10,12,4,13,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step154978 : Forces 14 118 14 [1,6,8,0,10,12,4,0,9,11,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step121793 : Forces 14 118 13 [1,6,8,0,10,12,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step154975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154977⟩, True.intro⟩, True.intro⟩, step154978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154979 : Forces 14 118 14 [1,6,8,0,10,0,4,12,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step154980 : Forces 14 118 14 [1,6,8,13,10,0,4,12,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186668 : Forces 14 118 19 [1,6,8,0,10,13,4,12,9,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186669 : Forces 14 118 19 [1,6,8,18,10,13,4,12,9,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step186670 : Forces 14 118 19 [1,6,8,0,10,13,4,12,9,11,18,3,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step186072 : Forces 14 118 18 [1,6,8,0,10,13,4,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step186668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184172 : Forces 14 118 17 [1,6,8,0,10,13,4,12,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186072
  decide +kernel

theorem step179336 : Forces 14 118 16 [1,6,8,0,10,13,4,12,9,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184172
  decide +kernel

theorem step170816 : Forces 14 118 15 [1,6,8,0,10,13,4,12,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179336
  decide +kernel

theorem step154981 : Forces 14 118 14 [1,6,8,0,10,13,4,12,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170816
  decide +kernel

theorem step154982 : Forces 14 118 14 [1,6,8,0,10,0,4,12,9,11,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step121794 : Forces 14 118 13 [1,6,8,0,10,0,4,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step154979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154980⟩, True.intro⟩, step154981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121795 : Forces 14 118 13 [1,6,8,0,10,0,4,0,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74368 : Forces 14 118 12 [1,6,8,0,10,0,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step121791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121792⟩, True.intro⟩, step121793⟩, True.intro⟩, step121794⟩, True.intro⟩, True.intro⟩, step121795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74369 : Forces 14 118 12 [1,6,8,0,10,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39046 : Forces 14 118 11 [1,6,8,0,10,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74365⟩, True.intro⟩, step74366⟩, True.intro⟩, step74367⟩, True.intro⟩, step74368⟩, step74369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39047 : Forces 14 118 11 [1,6,8,0,0,10,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step39048 : Forces 14 118 11 [1,6,8,0,0,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step74370 : Forces 14 118 12 [1,6,8,0,0,0,4,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step74371 : Forces 14 118 12 [1,6,8,11,0,0,4,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step121796 : Forces 14 118 13 [1,6,8,0,11,0,4,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step121797 : Forces 14 118 13 [1,6,8,12,11,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step154983 : Forces 14 118 14 [1,6,8,0,11,12,4,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154984 : Forces 14 118 14 [1,6,8,13,11,12,4,0,9,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step186671 : Forces 14 118 19 [1,6,8,0,11,12,4,13,9,10,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186672 : Forces 14 118 19 [1,6,8,18,11,12,4,13,9,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step186673 : Forces 14 118 19 [1,6,8,0,11,12,4,13,9,10,18,3,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step186073 : Forces 14 118 18 [1,6,8,0,11,12,4,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step186671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184173 : Forces 14 118 17 [1,6,8,0,11,12,4,13,9,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186073
  decide +kernel

theorem step179337 : Forces 14 118 16 [1,6,8,0,11,12,4,13,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184173
  decide +kernel

theorem step170817 : Forces 14 118 15 [1,6,8,0,11,12,4,13,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179337
  decide +kernel

theorem step154985 : Forces 14 118 14 [1,6,8,0,11,12,4,13,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170817
  decide +kernel

theorem step154986 : Forces 14 118 14 [1,6,8,0,11,12,4,0,9,10,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step121798 : Forces 14 118 13 [1,6,8,0,11,12,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step154983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154985⟩, True.intro⟩, True.intro⟩, step154986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154987 : Forces 14 118 14 [1,6,8,0,11,0,4,12,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step154988 : Forces 14 118 14 [1,6,8,13,11,0,4,12,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186674 : Forces 14 118 19 [1,6,8,0,11,13,4,12,9,10,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186675 : Forces 14 118 19 [1,6,8,18,11,13,4,12,9,10,0,3,2] [] Required := by
  refine collision 3 5 5 8 29 ?_
  decide +kernel

theorem step186676 : Forces 14 118 19 [1,6,8,0,11,13,4,12,9,10,18,3,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step186074 : Forces 14 118 18 [1,6,8,0,11,13,4,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step186674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184174 : Forces 14 118 17 [1,6,8,0,11,13,4,12,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186074
  decide +kernel

theorem step179338 : Forces 14 118 16 [1,6,8,0,11,13,4,12,9,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184174
  decide +kernel

theorem step170818 : Forces 14 118 15 [1,6,8,0,11,13,4,12,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179338
  decide +kernel

theorem step154989 : Forces 14 118 14 [1,6,8,0,11,13,4,12,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170818
  decide +kernel

theorem step154990 : Forces 14 118 14 [1,6,8,0,11,0,4,12,9,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step121799 : Forces 14 118 13 [1,6,8,0,11,0,4,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step154987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154988⟩, True.intro⟩, step154989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121800 : Forces 14 118 13 [1,6,8,0,11,0,4,0,9,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74372 : Forces 14 118 12 [1,6,8,0,11,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step121796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121797⟩, True.intro⟩, step121798⟩, True.intro⟩, step121799⟩, True.intro⟩, True.intro⟩, step121800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74373 : Forces 14 118 12 [1,6,8,0,0,11,4,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step74374 : Forces 14 118 12 [1,6,8,0,0,0,4,11,9,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step74375 : Forces 14 118 12 [1,6,8,0,0,0,4,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39049 : Forces 14 118 11 [1,6,8,0,0,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step74370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74371⟩, step74372⟩, step74373⟩, True.intro⟩, step74374⟩, True.intro⟩, True.intro⟩, step74375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39050 : Forces 14 118 11 [1,6,8,0,0,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21025 : Forces 14 118 10 [1,6,8,0,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39045⟩, step39046⟩, step39047⟩, True.intro⟩, step39048⟩, True.intro⟩, step39049⟩, step39050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39051 : Forces 14 118 11 [1,6,8,0,0,0,4,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step39052 : Forces 14 118 11 [1,6,8,10,0,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x6cd5a8daa520e4d11ca40c51852882942),(953,p 0x1b356a2aa9283913c52902946),(476,p 0x94a4318c)] ?_
  decide +kernel

theorem step74376 : Forces 14 118 12 [1,6,8,0,10,0,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step74377 : Forces 14 118 12 [1,6,8,11,10,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step74378 : Forces 14 118 12 [1,6,8,0,10,11,4,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step74379 : Forces 14 118 12 [1,6,8,0,10,0,4,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step121801 : Forces 14 118 13 [1,6,8,0,10,0,4,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step121802 : Forces 14 118 13 [1,6,8,12,10,0,4,0,11,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step154991 : Forces 14 118 14 [1,6,8,0,10,12,4,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154992 : Forces 14 118 14 [1,6,8,13,10,12,4,0,11,9,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xd9ab50d5a4a94838a418420a),(312,p 0x6cd5a86ad254a41c4a0c),(625,p 0x6cd5a85ad254941c4a0c)] ?_
  decide +kernel

theorem step186677 : Forces 14 118 19 [1,6,8,0,10,12,4,13,11,9,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186678 : Forces 14 118 19 [1,6,8,18,10,12,4,13,11,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step186816 : Forces 14 118 20 [1,6,8,0,10,12,4,13,11,9,18,3,2] [19] Required := by
  refine priced 58 [(4,p 0x78c41852082902),(2,p 0x68841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step186817 : Forces 14 118 20 [1,6,8,19,10,12,4,13,11,9,18,3,2] [] Required := by
  refine collision 2 4 9 11 27 ?_
  decide +kernel

theorem step186679 : Forces 14 118 19 [1,6,8,0,10,12,4,13,11,9,18,3,2] [] Required := by
  refine splitGap ?_ step186816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186075 : Forces 14 118 18 [1,6,8,0,10,12,4,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step186677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184175 : Forces 14 118 17 [1,6,8,0,10,12,4,13,11,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186075
  decide +kernel

theorem step179339 : Forces 14 118 16 [1,6,8,0,10,12,4,13,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184175
  decide +kernel

theorem step170819 : Forces 14 118 15 [1,6,8,0,10,12,4,13,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179339
  decide +kernel

theorem step154993 : Forces 14 118 14 [1,6,8,0,10,12,4,13,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170819
  decide +kernel

theorem step154994 : Forces 14 118 14 [1,6,8,0,10,12,4,0,11,9,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step121803 : Forces 14 118 13 [1,6,8,0,10,12,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step154991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154993⟩, True.intro⟩, True.intro⟩, step154994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154995 : Forces 14 118 14 [1,6,8,0,10,0,4,12,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step154996 : Forces 14 118 14 [1,6,8,13,10,0,4,12,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step154997 : Forces 14 118 14 [1,6,8,0,10,13,4,12,11,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step154998 : Forces 14 118 14 [1,6,8,0,10,0,4,12,11,9,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step121804 : Forces 14 118 13 [1,6,8,0,10,0,4,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step154995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154996⟩, True.intro⟩, step154997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121805 : Forces 14 118 13 [1,6,8,0,10,0,4,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74380 : Forces 14 118 12 [1,6,8,0,10,0,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step121801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121802⟩, True.intro⟩, step121803⟩, True.intro⟩, step121804⟩, True.intro⟩, True.intro⟩, step121805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74381 : Forces 14 118 12 [1,6,8,0,10,0,4,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39053 : Forces 14 118 11 [1,6,8,0,10,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74377⟩, True.intro⟩, step74378⟩, True.intro⟩, step74379⟩, step74380⟩, True.intro⟩, step74381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39054 : Forces 14 118 11 [1,6,8,0,0,10,4,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step39055 : Forces 14 118 11 [1,6,8,0,0,0,4,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step74382 : Forces 14 118 12 [1,6,8,0,0,0,4,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step74383 : Forces 14 118 12 [1,6,8,11,0,0,4,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step121806 : Forces 14 118 13 [1,6,8,0,11,0,4,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step121807 : Forces 14 118 13 [1,6,8,12,11,0,4,0,10,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step154999 : Forces 14 118 14 [1,6,8,0,11,12,4,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155000 : Forces 14 118 14 [1,6,8,13,11,12,4,0,10,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step155001 : Forces 14 118 14 [1,6,8,0,11,12,4,13,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step155002 : Forces 14 118 14 [1,6,8,0,11,12,4,0,10,9,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step121808 : Forces 14 118 13 [1,6,8,0,11,12,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step154999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155001⟩, True.intro⟩, True.intro⟩, step155002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155003 : Forces 14 118 14 [1,6,8,0,11,0,4,12,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155004 : Forces 14 118 14 [1,6,8,13,11,0,4,12,10,9,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a86ad24c83143988),(715,p 0x1b316a22398a)] ?_
  decide +kernel

theorem step186680 : Forces 14 118 19 [1,6,8,0,11,13,4,12,10,9,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186681 : Forces 14 118 19 [1,6,8,18,11,13,4,12,10,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step186682 : Forces 14 118 19 [1,6,8,0,11,13,4,12,10,9,18,3,2] [] Required := by
  refine collision 4 8 8 12 40 ?_
  decide +kernel

theorem step186076 : Forces 14 118 18 [1,6,8,0,11,13,4,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step186680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184176 : Forces 14 118 17 [1,6,8,0,11,13,4,12,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186076
  decide +kernel

theorem step179340 : Forces 14 118 16 [1,6,8,0,11,13,4,12,10,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184176
  decide +kernel

theorem step170820 : Forces 14 118 15 [1,6,8,0,11,13,4,12,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179340
  decide +kernel

theorem step155005 : Forces 14 118 14 [1,6,8,0,11,13,4,12,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170820
  decide +kernel

theorem step155006 : Forces 14 118 14 [1,6,8,0,11,0,4,12,10,9,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step121809 : Forces 14 118 13 [1,6,8,0,11,0,4,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step155003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155004⟩, True.intro⟩, step155005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121810 : Forces 14 118 13 [1,6,8,0,11,0,4,0,10,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step74384 : Forces 14 118 12 [1,6,8,0,11,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step121806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121807⟩, True.intro⟩, step121808⟩, True.intro⟩, step121809⟩, True.intro⟩, True.intro⟩, step121810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74385 : Forces 14 118 12 [1,6,8,0,0,11,4,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step74386 : Forces 14 118 12 [1,6,8,0,0,0,4,11,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step74387 : Forces 14 118 12 [1,6,8,0,0,0,4,0,10,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39056 : Forces 14 118 11 [1,6,8,0,0,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step74382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74383⟩, step74384⟩, step74385⟩, True.intro⟩, step74386⟩, True.intro⟩, True.intro⟩, step74387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39057 : Forces 14 118 11 [1,6,8,0,0,0,4,0,0,9,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21026 : Forces 14 118 10 [1,6,8,0,0,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39052⟩, step39053⟩, step39054⟩, True.intro⟩, step39055⟩, step39056⟩, True.intro⟩, step39057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21027 : Forces 14 118 10 [1,6,8,0,0,0,4,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step11220 : Forces 14 118 9 [1,6,8,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21021⟩, step21022⟩, step21023⟩, True.intro⟩, step21024⟩, step21025⟩, step21026⟩, step21027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21028 : Forces 14 118 10 [1,6,0,8,0,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step21029 : Forces 14 118 10 [1,6,9,8,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(132,p 0xdb6daa520e4d11ca40c51852882942),(131,p 0xdb6daa520e4cf1ca40c51852882942),(132,p 0xdb6baa520e4cf1ca40a51852882942),(789,p 0x36daaa9283913c62902946),(658,p 0x1b5554c841c7962948),(263,p 0x5494a4318c),(132,p 0x94a4318c)] ?_
  decide +kernel

end Pure14L118
