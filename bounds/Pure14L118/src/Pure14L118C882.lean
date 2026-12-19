import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11387 : Forces 14 118 9 [1,0,7,0,0,0,4,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39587 : Forces 14 118 11 [1,8,7,0,0,0,4,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step39588 : Forces 14 118 11 [1,8,7,10,0,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8caa520e4cf1ca40a51852882942),(1,p 0x1b356a2aa9283913c62902946),(1,p 0x1b356a2aa9283913c52902946),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step75674 : Forces 14 118 12 [1,8,7,0,10,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75675 : Forces 14 118 12 [1,8,7,11,10,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c99062873103186),(1,p 0x6cd5a8aaa4a0e4473143188)] ?_
  decide +kernel

theorem step75676 : Forces 14 118 12 [1,8,7,0,10,11,4,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step75677 : Forces 14 118 12 [1,8,7,0,10,0,4,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step75678 : Forces 14 118 12 [1,8,7,0,10,0,4,0,11,6,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x366ad435692a520e4c831478a41852082902),(278,p 0x366ad435692a520e4c831458a41842082102)] ?_
  decide +kernel

theorem step75679 : Forces 14 118 12 [1,8,7,0,10,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39589 : Forces 14 118 11 [1,8,7,0,10,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75675⟩, True.intro⟩, step75676⟩, True.intro⟩, step75677⟩, step75678⟩, True.intro⟩, step75679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75680 : Forces 14 118 12 [1,8,7,0,0,10,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step75681 : Forces 14 118 12 [1,8,7,11,0,10,4,0,0,6,0,3,2] [] Required := by
  refine priced 10004 [(227,p 0x366ad46d529071483111ca40c51852882942),(228,p 0x366ad46d529071283111ca40c51852882942),(227,p 0xd9ab51954a41c420c3c72902946),(682,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step123334 : Forces 14 118 13 [1,8,7,0,11,10,4,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step123335 : Forces 14 118 13 [1,8,7,12,11,10,4,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step123336 : Forces 14 118 13 [1,8,7,0,11,10,4,12,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155906 : Forces 14 118 14 [1,8,7,0,11,10,4,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155907 : Forces 14 118 14 [1,8,7,13,11,10,4,0,12,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step155908 : Forces 14 118 14 [1,8,7,0,11,10,4,13,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step155909 : Forces 14 118 14 [1,8,7,0,11,10,4,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step123337 : Forces 14 118 13 [1,8,7,0,11,10,4,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step155906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155908⟩, True.intro⟩, True.intro⟩, step155909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123338 : Forces 14 118 13 [1,8,7,0,11,10,4,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75682 : Forces 14 118 12 [1,8,7,0,11,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123336⟩, step123337⟩, True.intro⟩, step123338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75683 : Forces 14 118 12 [1,8,7,0,0,10,4,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step123339 : Forces 14 118 13 [1,8,7,0,0,10,4,0,11,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step123340 : Forces 14 118 13 [1,8,7,12,0,10,4,0,11,6,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step155910 : Forces 14 118 14 [1,8,7,0,12,10,4,0,11,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155911 : Forces 14 118 14 [1,8,7,13,12,10,4,0,11,6,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a94838a418420a),(715,p 0x3662d44c841c420c)] ?_
  decide +kernel

theorem step155912 : Forces 14 118 14 [1,8,7,0,12,10,4,13,11,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step155913 : Forces 14 118 14 [1,8,7,0,12,10,4,0,11,6,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123341 : Forces 14 118 13 [1,8,7,0,12,10,4,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step155910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155912⟩, True.intro⟩, True.intro⟩, step155913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123342 : Forces 14 118 13 [1,8,7,0,0,10,4,12,11,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step123343 : Forces 14 118 13 [1,8,7,0,0,10,4,0,11,6,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step75684 : Forces 14 118 12 [1,8,7,0,0,10,4,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step123339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123340⟩, step123341⟩, True.intro⟩, True.intro⟩, step123342⟩, True.intro⟩, True.intro⟩, step123343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75685 : Forces 14 118 12 [1,8,7,0,0,10,4,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39590 : Forces 14 118 11 [1,8,7,0,0,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75681⟩, step75682⟩, True.intro⟩, True.intro⟩, step75683⟩, step75684⟩, True.intro⟩, step75685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39591 : Forces 14 118 11 [1,8,7,0,0,0,4,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step39592 : Forces 14 118 11 [1,8,7,0,0,0,4,0,10,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step39593 : Forces 14 118 11 [1,8,7,0,0,0,4,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21284 : Forces 14 118 10 [1,8,7,0,0,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step39587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39588⟩, step39589⟩, step39590⟩, True.intro⟩, step39591⟩, step39592⟩, True.intro⟩, step39593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11388 : Forces 14 118 9 [1,8,7,0,0,0,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21284
  decide +kernel

theorem step11389 : Forces 14 118 9 [1,0,7,8,0,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c99e394818a3162882),(666,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step21285 : Forces 14 118 10 [1,0,7,0,8,0,4,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75686 : Forces 14 118 12 [1,9,7,0,8,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75687 : Forces 14 118 12 [1,9,7,11,8,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step123344 : Forces 14 118 13 [1,9,7,0,8,11,4,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step123345 : Forces 14 118 13 [1,9,7,12,8,11,4,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step123346 : Forces 14 118 13 [1,9,7,0,8,11,4,12,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step123347 : Forces 14 118 13 [1,9,7,0,8,11,4,0,12,6,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab495290712830841478c41852082902),(555,p 0x1b356a1ab495290712830841468a41842082102)] ?_
  decide +kernel

theorem step123348 : Forces 14 118 13 [1,9,7,0,8,11,4,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75688 : Forces 14 118 12 [1,9,7,0,8,11,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123346⟩, step123347⟩, True.intro⟩, step123348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75689 : Forces 14 118 12 [1,9,7,0,8,0,4,11,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step75690 : Forces 14 118 12 [1,9,7,0,8,0,4,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step75691 : Forces 14 118 12 [1,9,7,0,8,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39594 : Forces 14 118 11 [1,9,7,0,8,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75687⟩, True.intro⟩, step75688⟩, True.intro⟩, step75689⟩, step75690⟩, True.intro⟩, step75691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21286 : Forces 14 118 10 [1,9,7,0,8,0,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39594
  decide +kernel

theorem step21287 : Forces 14 118 10 [1,0,7,9,8,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21288 : Forces 14 118 10 [1,0,7,0,8,9,4,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8daa520e290612828f1c83162882),(666,p 0x366ad4553210710830b10830e1882)] ?_
  decide +kernel

theorem step21289 : Forces 14 118 10 [1,0,7,0,8,0,4,9,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step21290 : Forces 14 118 10 [1,0,7,0,8,0,4,0,9,6,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21291 : Forces 14 118 10 [1,0,7,0,8,0,4,0,0,6,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11390 : Forces 14 118 9 [1,0,7,0,8,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21286⟩, True.intro⟩, step21287⟩, True.intro⟩, step21288⟩, True.intro⟩, step21289⟩, step21290⟩, True.intro⟩, step21291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11391 : Forces 14 118 9 [1,0,7,0,0,8,4,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f1883162882),(333,p 0xd9ab51554941c420c3cb1083122082),(333,p 0xd9ab5154c841c420c3cb10830e1882)] ?_
  decide +kernel

theorem step11392 : Forces 14 118 9 [1,0,7,0,0,0,4,8,0,6,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11393 : Forces 14 118 9 [1,0,7,0,0,0,4,0,8,6,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11394 : Forces 14 118 9 [1,0,7,0,0,0,4,0,0,6,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f1483162882),(357,p 0x2a99283913cb1083122082),(358,p 0x2a99283913cb10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4821 : Forces 14 118 8 [1,0,7,0,0,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11388⟩, True.intro⟩, step11389⟩, step11390⟩, step11391⟩, True.intro⟩, step11392⟩, step11393⟩, True.intro⟩, step11394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4822 : Forces 14 118 8 [1,0,0,7,0,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x1b356a36a9483934482905962882),(334,p 0x1b356a36a9483933c72905922082),(666,p 0x1b356a2aa9283913c62905922082)] ?_
  decide +kernel

theorem step11395 : Forces 14 118 9 [1,0,0,0,7,0,4,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839320c51e6962882),(2,p 0x1b356a2aa9283911cc51a4922082),(2,p 0x356b26990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39595 : Forces 14 118 11 [1,8,0,0,7,0,4,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75692 : Forces 14 118 12 [1,8,10,0,7,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75693 : Forces 14 118 12 [1,8,10,11,7,0,4,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step75694 : Forces 14 118 12 [1,8,10,0,7,11,4,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step123349 : Forces 14 118 13 [1,8,10,0,7,0,4,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step123350 : Forces 14 118 13 [1,8,10,12,7,0,4,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step123351 : Forces 14 118 13 [1,8,10,0,7,12,4,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123352 : Forces 14 118 13 [1,8,10,0,7,0,4,11,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step123353 : Forces 14 118 13 [1,8,10,0,7,0,4,11,0,6,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75695 : Forces 14 118 12 [1,8,10,0,7,0,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123350⟩, True.intro⟩, step123351⟩, True.intro⟩, True.intro⟩, step123352⟩, True.intro⟩, step123353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75696 : Forces 14 118 12 [1,8,10,0,7,0,4,0,11,6,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x366ad435692a520e4c831478a41852082902),(278,p 0x366ad435692a520e4c831458a41842082102)] ?_
  decide +kernel

theorem step75697 : Forces 14 118 12 [1,8,10,0,7,0,4,0,0,6,11,3,2] [] Required := by
  refine priced 25 [(1,p 0xdaa520e44831478a41852082902),(1,p 0xaa64a0e44731458a41842082102),(3,p 0x2a992838f1cc5162106)] ?_
  decide +kernel

theorem step39596 : Forces 14 118 11 [1,8,10,0,7,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75693⟩, True.intro⟩, step75694⟩, True.intro⟩, step75695⟩, step75696⟩, True.intro⟩, step75697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39597 : Forces 14 118 11 [1,8,0,10,7,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step39598 : Forces 14 118 11 [1,8,0,0,7,10,4,0,0,6,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x6cd5a8daa520e290612828f34518828c2),(513,p 0x6cd5a8daa520e250610828f34518828c2),(257,p 0x6cd5a8aa64a0e210610828b24318818c2),(256,p 0x366ad4553210710830b24318818c2)] ?_
  decide +kernel

theorem step39599 : Forces 14 118 11 [1,8,0,0,7,0,4,10,0,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step39600 : Forces 14 118 11 [1,8,0,0,7,0,4,0,10,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41c990628f34518828c2),(527,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step39601 : Forces 14 118 11 [1,8,0,0,7,0,4,0,0,6,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21292 : Forces 14 118 10 [1,8,0,0,7,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step39595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39596⟩, step39597⟩, True.intro⟩, step39598⟩, True.intro⟩, step39599⟩, step39600⟩, True.intro⟩, step39601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11396 : Forces 14 118 9 [1,8,0,0,7,0,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21292
  decide +kernel

theorem step11397 : Forces 14 118 9 [1,0,8,0,7,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(323,p 0xd9ab51b54a41c990628f1883162882),(322,p 0xd9ab51b54a41c990628f1483162882),(323,p 0xd9ab51754a41c890628d1483122082),(322,p 0xd9ab5154c941c88e628b10830e1882)] ?_
  decide +kernel

theorem step11398 : Forces 14 118 9 [1,0,0,8,7,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 10003 [(787,p 0xd9ab51b5ca41c99062873106962882),(224,p 0xd9ab51754941c89062873105962882),(113,p 0x6cc5a8890838631838a1082)] ?_
  decide +kernel

theorem step11399 : Forces 14 118 9 [1,0,0,0,7,8,4,0,0,6,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0xd9ab51b6cd41c5a0c29052289e3882),(370,p 0xd9ab51b54a41c4a0c21051e7962882),(93,p 0x6cd5a8aa2420e21061648e1882),(278,p 0x366ad455121071238e1882),(277,p 0x38a1082)] ?_
  decide +kernel

theorem step11400 : Forces 14 118 9 [1,0,0,0,7,0,4,8,0,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11401 : Forces 14 118 9 [1,0,0,0,7,0,4,0,8,6,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11402 : Forces 14 118 9 [1,0,0,0,7,0,4,0,0,6,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839320c51e5962882),(357,p 0x2a99283911cc5164922082),(358,p 0x2a99283911cc51648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4823 : Forces 14 118 8 [1,0,0,0,7,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11396⟩, step11397⟩, step11398⟩, True.intro⟩, step11399⟩, True.intro⟩, step11400⟩, step11401⟩, True.intro⟩, step11402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11403 : Forces 14 118 9 [1,0,0,0,0,7,4,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94838941889e6962882),(2,p 0x1b356a2aa92838841879a4922082),(2,p 0x1ab5934c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39602 : Forces 14 118 11 [1,8,0,0,0,7,4,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step123354 : Forces 14 118 13 [1,8,10,0,0,7,4,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step123355 : Forces 14 118 13 [1,8,10,12,0,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(333,p 0x366ad46d529071483111ca40c51852882942),(334,p 0xd9ab51b54a41c520c4472903146),(333,p 0x6cd5a8aaa4a0e21061e3148),(333,p 0x6cd5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step123356 : Forces 14 118 13 [1,8,10,0,12,7,4,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123357 : Forces 14 118 13 [1,8,10,0,0,7,4,12,0,6,0,3,2] [] Required := by
  refine priced 9998 [(135,p 0x366ad464a4a0524e29262278a41842082102),(811,p 0x366ad45ca4a0524e25262278a41842082102),(270,p 0x1b356a2a525025271e68841842082102),(270,p 0x366ad45494a07962106)] ?_
  decide +kernel

theorem step123358 : Forces 14 118 13 [1,8,10,0,0,7,4,0,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step123359 : Forces 14 118 13 [1,8,10,0,0,7,4,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step75698 : Forces 14 118 12 [1,8,10,0,0,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123355⟩, step123356⟩, True.intro⟩, True.intro⟩, step123357⟩, step123358⟩, True.intro⟩, step123359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39603 : Forces 14 118 11 [1,8,10,0,0,7,4,0,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step75698
  decide +kernel

theorem step39604 : Forces 14 118 11 [1,8,0,10,0,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(189,p 0x6cd5a8daa520e29062241483c518828c2),(377,p 0x6cd5a8daa520e25062239482c418820c2),(377,p 0x6cd5a8baa4a0e21061e39482c418820c2),(378,p 0x6cd5a8aaa4a0e21061e314824418820c2),(377,p 0x18c6)] ?_
  decide +kernel

theorem step39605 : Forces 14 118 11 [1,8,0,0,10,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x6cd5a8daa520e290612828f34518828c2),(513,p 0x6cd5a8daa520e250610828f34518828c2),(257,p 0x6cd5a8aa64a0e210610828b24318818c2),(256,p 0x366ad4553210710830b24318818c2)] ?_
  decide +kernel

theorem step39606 : Forces 14 118 11 [1,8,0,0,0,7,4,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step39607 : Forces 14 118 11 [1,8,0,0,0,7,4,0,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step39608 : Forces 14 118 11 [1,8,0,0,0,7,4,0,0,6,10,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b5ca41c4a0c44f24418820c2),(1,p 0x1554941c420c3cd24418820c2),(2,p 0xaa2420e3cb24318818c2)] ?_
  decide +kernel

theorem step21293 : Forces 14 118 10 [1,8,0,0,0,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step39602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39603⟩, step39604⟩, step39605⟩, True.intro⟩, True.intro⟩, step39606⟩, step39607⟩, True.intro⟩, step39608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11404 : Forces 14 118 9 [1,8,0,0,0,7,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21293
  decide +kernel

theorem step11405 : Forces 14 118 9 [1,0,8,0,0,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f1883162882),(333,p 0xd9ab51554941c420c3cb1083122082),(333,p 0xd9ab5154c841c420c3cb10830e1882)] ?_
  decide +kernel

theorem step11406 : Forces 14 118 9 [1,0,0,8,0,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c4a0c4472906962882),(1,p 0xd9ab51554941c420c3c62904922082)] ?_
  decide +kernel

theorem step11407 : Forces 14 118 9 [1,0,0,0,8,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0xd9ab51b6cd41c5a0c29052289e3882),(370,p 0xd9ab51b54a41c4a0c21051e7962882),(93,p 0x6cd5a8aa2420e21061648e1882),(278,p 0x366ad455121071238e1882),(277,p 0x38a1082)] ?_
  decide +kernel

theorem step11408 : Forces 14 118 9 [1,0,0,0,0,7,4,8,0,6,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11409 : Forces 14 118 9 [1,0,0,0,0,7,4,0,8,6,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11410 : Forces 14 118 9 [1,0,0,0,0,7,4,0,0,6,8,3,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step4824 : Forces 14 118 8 [1,0,0,0,0,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11404⟩, step11405⟩, step11406⟩, step11407⟩, True.intro⟩, True.intro⟩, step11408⟩, step11409⟩, True.intro⟩, step11410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4825 : Forces 14 118 8 [1,0,0,0,0,0,4,7,0,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272289a5922082)] ?_
  decide +kernel

theorem step4826 : Forces 14 118 8 [1,0,0,0,0,0,4,0,7,6,0,3,2] [] Required := by
  refine priced 10002 [(283,p 0x1b356a1ab49729072a89e6962882),(377,p 0x1b356a1ab49729072689e6962882),(283,p 0x1b356a1ab49529072689e5922082),(95,p 0x1b356a1ab4952507227964922082),(47,p 0x3c529438a1082)] ?_
  decide +kernel

theorem step4827 : Forces 14 118 8 [1,0,0,0,0,0,4,0,0,6,7,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6d529072689e5962882),(357,p 0x5532507227964922082),(358,p 0x55325072279648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step2083 : Forces 14 118 7 [1,0,0,0,0,0,4,0,0,0,6,3,2] [] Required := by
  refine priced 10001 [(238,p 0x1b6d529072689e5962882),(238,p 0x1b6d529072689e5922082),(476,p 0x1b5d325072279a5922082),(477,p 0x1b55325071e79648e1882),(476,p 0x4d121071a59238a1082),(476,p 0x1321081a59238a1082)] ?_
  decide +kernel

theorem step2084 : Forces 14 118 7 [1,0,0,0,0,0,0,4,0,0,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0aa689e6962882),(2,p 0x6db54a4a09a279a4922082),(2,p 0x6d54c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11411 : Forces 14 118 9 [1,6,0,0,0,0,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f34518828c2),(2,p 0x36daa52504d13cd24418820c2),(2,p 0x36aa64a5044f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
