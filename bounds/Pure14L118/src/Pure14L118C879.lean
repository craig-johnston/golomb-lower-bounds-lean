import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11354 : Forces 14 118 9 [1,0,7,0,0,0,4,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f1883162882),(2,p 0x1b6ca524a9283913cd1083122082),(2,p 0x1b294a26420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39535 : Forces 14 118 11 [1,8,7,0,0,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step39536 : Forces 14 118 11 [1,8,7,10,0,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35492a520e4cf1ca40a51852882942),(666,p 0xdaa52924c941c79a2948),(667,p 0xdaa52924c841c79a2948),(667,p 0xa528318c)] ?_
  decide +kernel

theorem step75575 : Forces 14 118 12 [1,8,7,0,10,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75576 : Forces 14 118 12 [1,8,7,11,10,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4c83143988),(1,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step75577 : Forces 14 118 12 [1,8,7,0,10,11,4,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step75578 : Forces 14 118 12 [1,8,7,0,10,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step75579 : Forces 14 118 12 [1,8,7,0,10,0,4,0,6,11,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e4c831478a41852082902),(370,p 0x366ad435692a520e4c831468a41842082102)] ?_
  decide +kernel

theorem step75580 : Forces 14 118 12 [1,8,7,0,10,0,4,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39537 : Forces 14 118 11 [1,8,7,0,10,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75576⟩, True.intro⟩, step75577⟩, True.intro⟩, step75578⟩, True.intro⟩, step75579⟩, step75580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75581 : Forces 14 118 12 [1,8,7,0,0,10,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step75582 : Forces 14 118 12 [1,8,7,11,0,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa495290712830f1ca40c51852882942),(417,p 0x6d52949264a0e21061a2948),(417,p 0xdaa52924c841c294a)] ?_
  decide +kernel

theorem step123246 : Forces 14 118 13 [1,8,7,0,11,10,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step123247 : Forces 14 118 13 [1,8,7,12,11,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step123248 : Forces 14 118 13 [1,8,7,0,11,10,4,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155856 : Forces 14 118 14 [1,8,7,0,11,10,4,0,6,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155857 : Forces 14 118 14 [1,8,7,13,11,10,4,0,6,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step155858 : Forces 14 118 14 [1,8,7,0,11,10,4,13,6,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step155859 : Forces 14 118 14 [1,8,7,0,11,10,4,0,6,12,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step123249 : Forces 14 118 13 [1,8,7,0,11,10,4,0,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step155856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155858⟩, True.intro⟩, True.intro⟩, step155859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123250 : Forces 14 118 13 [1,8,7,0,11,10,4,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75583 : Forces 14 118 12 [1,8,7,0,11,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123248⟩, True.intro⟩, step123249⟩, step123250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75584 : Forces 14 118 12 [1,8,7,0,0,10,4,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step123251 : Forces 14 118 13 [1,8,7,0,0,10,4,0,6,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step123252 : Forces 14 118 13 [1,8,7,12,0,10,4,0,6,11,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step155860 : Forces 14 118 14 [1,8,7,0,12,10,4,0,6,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155861 : Forces 14 118 14 [1,8,7,13,12,10,4,0,6,11,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xd9ab50d5a4a94838a418420a),(312,p 0x6cd5a86ad254a41c4a0c),(625,p 0x6cd5a85ad254941c4a0c)] ?_
  decide +kernel

theorem step155862 : Forces 14 118 14 [1,8,7,0,12,10,4,13,6,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step155863 : Forces 14 118 14 [1,8,7,0,12,10,4,0,6,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123253 : Forces 14 118 13 [1,8,7,0,12,10,4,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step155860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155862⟩, True.intro⟩, True.intro⟩, step155863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123254 : Forces 14 118 13 [1,8,7,0,0,10,4,12,6,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step123255 : Forces 14 118 13 [1,8,7,0,0,10,4,0,6,11,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step75585 : Forces 14 118 12 [1,8,7,0,0,10,4,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step123251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123252⟩, step123253⟩, True.intro⟩, True.intro⟩, step123254⟩, True.intro⟩, True.intro⟩, step123255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75586 : Forces 14 118 12 [1,8,7,0,0,10,4,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39538 : Forces 14 118 11 [1,8,7,0,0,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75582⟩, step75583⟩, True.intro⟩, True.intro⟩, step75584⟩, True.intro⟩, step75585⟩, step75586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39539 : Forces 14 118 11 [1,8,7,0,0,0,4,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step39540 : Forces 14 118 11 [1,8,7,0,0,0,4,0,6,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step39541 : Forces 14 118 11 [1,8,7,0,0,0,4,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21251 : Forces 14 118 10 [1,8,7,0,0,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step39535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39536⟩, step39537⟩, step39538⟩, True.intro⟩, step39539⟩, True.intro⟩, step39540⟩, step39541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11355 : Forces 14 118 9 [1,8,7,0,0,0,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21251
  decide +kernel

theorem step11356 : Forces 14 118 9 [1,0,7,8,0,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step21252 : Forces 14 118 10 [1,0,7,0,8,0,4,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75587 : Forces 14 118 12 [1,9,7,0,8,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75588 : Forces 14 118 12 [1,9,7,11,8,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step75589 : Forces 14 118 12 [1,9,7,0,8,11,4,0,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa495290712830941478c41852082902),(217,p 0xdae52924c841c2108)] ?_
  decide +kernel

theorem step75590 : Forces 14 118 12 [1,9,7,0,8,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step75591 : Forces 14 118 12 [1,9,7,0,8,0,4,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step75592 : Forces 14 118 12 [1,9,7,0,8,0,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39542 : Forces 14 118 11 [1,9,7,0,8,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75588⟩, True.intro⟩, step75589⟩, True.intro⟩, step75590⟩, True.intro⟩, step75591⟩, step75592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21253 : Forces 14 118 10 [1,9,7,0,8,0,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39542
  decide +kernel

theorem step21254 : Forces 14 118 10 [1,0,7,9,8,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21255 : Forces 14 118 10 [1,0,7,0,8,9,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21256 : Forces 14 118 10 [1,0,7,0,8,0,4,9,6,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21257 : Forces 14 118 10 [1,0,7,0,8,0,4,0,6,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21258 : Forces 14 118 10 [1,0,7,0,8,0,4,0,6,0,9,3,2] [] Required := by
  refine priced 13 [(1,p 0x366a9254a41c990628f1483162882),(1,p 0x2e52924c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step11357 : Forces 14 118 9 [1,0,7,0,8,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step21252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21253⟩, True.intro⟩, step21254⟩, True.intro⟩, step21255⟩, True.intro⟩, step21256⟩, True.intro⟩, step21257⟩, step21258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21259 : Forces 14 118 10 [1,0,7,0,0,8,4,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75593 : Forces 14 118 12 [1,9,7,0,0,8,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step75594 : Forces 14 118 12 [1,9,7,11,0,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa495290712830f1ca40c51852882942),(417,p 0x6d52949264a0e21061a2948),(417,p 0xdaa52924c841c294a)] ?_
  decide +kernel

theorem step75595 : Forces 14 118 12 [1,9,7,0,11,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x36d9aa495290712830941478e41852082902),(1111,p 0x36a94a4932107122106),(555,p 0x36a94a4912107122106),(1111,p 0x5294)] ?_
  decide +kernel

theorem step75596 : Forces 14 118 12 [1,9,7,0,0,8,4,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step75597 : Forces 14 118 12 [1,9,7,0,0,8,4,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step75598 : Forces 14 118 12 [1,9,7,0,0,8,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39543 : Forces 14 118 11 [1,9,7,0,0,8,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75594⟩, step75595⟩, True.intro⟩, True.intro⟩, step75596⟩, True.intro⟩, step75597⟩, step75598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21260 : Forces 14 118 10 [1,9,7,0,0,8,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39543
  decide +kernel

theorem step21261 : Forces 14 118 10 [1,0,7,9,0,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x6db35492a520e250622394818a3122082),(230,p 0x6db31492a520e250622394818a3122082),(230,p 0x6db31492a4a0e25061e394818a3122082),(115,p 0x6db3149264a0e25061e394818a3122082),(229,p 0x36d94a493250712830f18a4122082),(230,p 0x36b94a493250710830f14a4122082),(862,p 0xa1082)] ?_
  decide +kernel

theorem step21262 : Forces 14 118 10 [1,0,7,0,9,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21263 : Forces 14 118 10 [1,0,7,0,0,8,4,9,6,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step21264 : Forces 14 118 10 [1,0,7,0,0,8,4,0,6,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21265 : Forces 14 118 10 [1,0,7,0,0,8,4,0,6,0,9,3,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step11358 : Forces 14 118 9 [1,0,7,0,0,8,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step21259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21260⟩, True.intro⟩, step21261⟩, step21262⟩, True.intro⟩, True.intro⟩, step21263⟩, True.intro⟩, step21264⟩, step21265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11359 : Forces 14 118 9 [1,0,7,0,0,0,4,8,6,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0xdb66a922d4814a3954cf1883162882),(227,p 0xdb66a92294814a39344d1483162882),(454,p 0x36a94a4912cb10830e1882),(228,p 0x36a94a48f2cb10830e1882),(454,p 0x36a94a48f2c910830e1882)] ?_
  decide +kernel

theorem step11360 : Forces 14 118 9 [1,0,7,0,0,0,4,0,6,8,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11361 : Forces 14 118 9 [1,0,7,0,0,0,4,0,6,0,8,3,2] [] Required := by
  refine priced 10000 [(278,p 0x6cd524a94839344f1883162882),(278,p 0x6cd52499283933cd1483122082),(277,p 0x6cc52499283913cb1483122082),(556,p 0x5ca524992838f3cb10830e1882),(278,p 0x5ca524992838f34b10830e1882),(277,p 0x54a524992838f34b10830e1882)] ?_
  decide +kernel

theorem step4812 : Forces 14 118 8 [1,0,7,0,0,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step11354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11355⟩, True.intro⟩, step11356⟩, step11357⟩, step11358⟩, True.intro⟩, step11359⟩, True.intro⟩, step11360⟩, step11361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11362 : Forces 14 118 9 [1,0,0,7,0,0,4,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b9483934472906962882),(2,p 0x1b6ca524a9283913c62904922082),(2,p 0x1b294a26420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39544 : Forces 14 118 11 [1,8,0,7,0,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39545 : Forces 14 118 11 [1,8,10,7,0,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step39546 : Forces 14 118 11 [1,8,0,7,10,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 9998 [(227,p 0x6db35492a520e4c8314418834518828c2),(682,p 0x6db35492a520e4c831439882c518828c2),(227,p 0x6d92949264a0e44731431882c418820c2),(455,p 0xb5ac4210)] ?_
  decide +kernel

theorem step75599 : Forces 14 118 12 [1,8,0,7,0,10,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step75600 : Forces 14 118 12 [1,8,11,7,0,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa495290712830f1ca40c51852882942),(1,p 0xdb6629254941c4a0c3c72902946),(1,p 0x6d52949264a0e21061a2948)] ?_
  decide +kernel

theorem step75601 : Forces 14 118 12 [1,8,0,7,11,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step75602 : Forces 14 118 12 [1,8,0,7,0,10,4,11,6,0,0,3,2] [] Required := by
  refine priced 9999 [(95,p 0x36d9aa48d5206a8e294626494844718838c2),(667,p 0x1b6cd524529029472239482c418820c2),(190,p 0x6d529491e294824418820c2),(667,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step75603 : Forces 14 118 12 [1,8,0,7,0,10,4,0,6,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e25062239483c518828c2),(833,p 0x366ad435692a520e25062239482c418820c2)] ?_
  decide +kernel

theorem step75604 : Forces 14 118 12 [1,8,0,7,0,10,4,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39547 : Forces 14 118 11 [1,8,0,7,0,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75600⟩, True.intro⟩, step75601⟩, True.intro⟩, True.intro⟩, step75602⟩, True.intro⟩, step75603⟩, step75604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39548 : Forces 14 118 11 [1,8,0,7,0,0,4,10,6,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x6db35491aa40d51caa649483c618830c2),(953,p 0x1b54a524796294824318818c2)] ?_
  decide +kernel

theorem step39549 : Forces 14 118 11 [1,8,0,7,0,0,4,0,6,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step75605 : Forces 14 118 12 [1,8,0,7,0,0,4,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step75606 : Forces 14 118 12 [1,8,11,7,0,0,4,0,6,0,10,3,2] [] Required := by
  refine priced 10001 [(769,p 0x6cc52499283913c62902946),(1539,p 0x2e52924c941c79a2948),(769,p 0x1a294a)] ?_
  decide +kernel

theorem step75607 : Forces 14 118 12 [1,8,0,7,11,0,4,0,6,0,10,3,2] [] Required := by
  refine priced 10001 [(440,p 0x1b35492a520e4c8314398834518828c2),(549,p 0x1b35492a520e4c831439882c518828c2),(110,p 0x52944c941c398c24318818c2),(220,p 0x990838731818c6)] ?_
  decide +kernel

theorem step75608 : Forces 14 118 12 [1,8,0,7,0,11,4,0,6,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step75609 : Forces 14 118 12 [1,8,0,7,0,0,4,11,6,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75610 : Forces 14 118 12 [1,8,0,7,0,0,4,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39550 : Forces 14 118 11 [1,8,0,7,0,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step75605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75606⟩, True.intro⟩, step75607⟩, step75608⟩, True.intro⟩, step75609⟩, True.intro⟩, step75610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21266 : Forces 14 118 10 [1,8,0,7,0,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step39544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39545⟩, True.intro⟩, step39546⟩, step39547⟩, True.intro⟩, step39548⟩, True.intro⟩, step39549⟩, step39550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11363 : Forces 14 118 9 [1,8,0,7,0,0,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21266
  decide +kernel

theorem step11364 : Forces 14 118 9 [1,0,8,7,0,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step11365 : Forces 14 118 9 [1,0,0,7,8,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(112,p 0xdb66a925ca41c99262883107962882),(675,p 0xdb66a925ca41c99062873106962882),(112,p 0xdb66a9254a41c99062873106962882),(225,p 0x1b294a264a0e3c631448e1882),(449,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11366 : Forces 14 118 9 [1,0,0,7,0,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11367 : Forces 14 118 9 [1,0,0,7,0,0,4,8,6,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11368 : Forces 14 118 9 [1,0,0,7,0,0,4,0,6,8,0,3,2] [] Required := by
  refine priced 50 [(1,p 0xd9ab50d5a4b9483954472906962882),(3,p 0xd9ab50d5a4b9483934472906962882),(1,p 0xd9ab50d5a4b9483933c72904922082)] ?_
  decide +kernel

theorem step11369 : Forces 14 118 9 [1,0,0,7,0,0,4,0,6,0,8,3,2] [] Required := by
  refine priced 10000 [(544,p 0x6cd524a9483934472905962882),(340,p 0x6cd524a9283933c72905922082),(204,p 0x6cb52499283933c72905922082),(273,p 0xa528992838f2c529048e1882),(204,p 0x22420e34529438a1082)] ?_
  decide +kernel

theorem step4813 : Forces 14 118 8 [1,0,0,7,0,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step11362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11363⟩, step11364⟩, True.intro⟩, step11365⟩, step11366⟩, True.intro⟩, step11367⟩, True.intro⟩, step11368⟩, step11369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11370 : Forces 14 118 9 [1,0,0,0,7,0,4,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839320c51e6962882),(2,p 0x1b6ca524a9283911cc51a4922082),(2,p 0x6ca528990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39551 : Forces 14 118 11 [1,8,0,0,7,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75611 : Forces 14 118 12 [1,8,10,0,7,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75612 : Forces 14 118 12 [1,8,10,11,7,0,4,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step75613 : Forces 14 118 12 [1,8,10,0,7,11,4,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step75614 : Forces 14 118 12 [1,8,10,0,7,0,4,11,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa48a520528e4c831468a41852082902),(834,p 0x36a94a48f1cc5162106)] ?_
  decide +kernel

theorem step75615 : Forces 14 118 12 [1,8,10,0,7,0,4,0,6,11,0,3,2] [] Required := by
  refine priced 10002 [(132,p 0x366ad435692a520e4c931478c41852082902),(657,p 0x366ad435692a520e4c831478a41852082902),(264,p 0x366ad435692a520e4c831468a41842082102),(131,p 0x1b2d6a26420e3c73142108)] ?_
  decide +kernel

theorem step123256 : Forces 14 118 13 [1,8,10,0,7,0,4,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step123257 : Forces 14 118 13 [1,8,10,12,7,0,4,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step123258 : Forces 14 118 13 [1,8,10,0,7,12,4,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step123259 : Forces 14 118 13 [1,8,10,0,7,0,4,12,6,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123260 : Forces 14 118 13 [1,8,10,0,7,0,4,0,6,12,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step75616 : Forces 14 118 12 [1,8,10,0,7,0,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step123256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123257⟩, True.intro⟩, step123258⟩, True.intro⟩, step123259⟩, True.intro⟩, step123260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39552 : Forces 14 118 11 [1,8,10,0,7,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75612⟩, True.intro⟩, step75613⟩, True.intro⟩, step75614⟩, True.intro⟩, step75615⟩, step75616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39553 : Forces 14 118 11 [1,8,0,10,7,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35492a520e4c9314398834518828c2),(1,p 0x6db35492a520e4c831439882c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step39554 : Forces 14 118 11 [1,8,0,0,7,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(769,p 0x6db35492a520e250612828f34518828c2),(193,p 0x1b6cb524990838b1c318818c2),(576,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step39555 : Forces 14 118 11 [1,8,0,0,7,0,4,10,6,0,0,3,2] [] Required := by
  refine priced 10000 [(111,p 0x6db35491aa40d51c992629134518828c2),(778,p 0x6db354914a40a51c992628f2c518828c2),(222,p 0x6ca52878c628b1c318818c2),(222,p 0x1b294a0c630b1c318818c2),(556,p 0x18c6)] ?_
  decide +kernel

theorem step39556 : Forces 14 118 11 [1,8,0,0,7,0,4,0,6,10,0,3,2] [] Required := by
  refine priced 5002 [(156,p 0x6cd5a86ad254a41c992628f2c518828c2),(313,p 0x6cd5a86ad254a41c990628f2c518828c2),(156,p 0x3662d44c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step75617 : Forces 14 118 12 [1,8,0,0,7,0,4,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step123261 : Forces 14 118 13 [1,8,11,0,7,0,4,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step123262 : Forces 14 118 13 [1,8,11,12,7,0,4,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step123263 : Forces 14 118 13 [1,8,11,0,7,12,4,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step123264 : Forces 14 118 13 [1,8,11,0,7,0,4,12,6,0,10,3,2] [] Required := by
  refine priced 9999 [(588,p 0xd9aa48b520528e4c831478a41852082902),(588,p 0xa94a48f18c5162106),(589,p 0x2a52923c63142908),(588,p 0xa94a4873182908)] ?_
  decide +kernel

theorem step123265 : Forces 14 118 13 [1,8,11,0,7,0,4,0,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step75618 : Forces 14 118 12 [1,8,11,0,7,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step123261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123262⟩, True.intro⟩, step123263⟩, True.intro⟩, step123264⟩, True.intro⟩, step123265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75619 : Forces 14 118 12 [1,8,0,11,7,0,4,0,6,0,10,3,2] [] Required := by
  refine priced 10001 [(440,p 0x1b35492a520e4c8314398834518828c2),(549,p 0x1b35492a520e4c831439882c518828c2),(110,p 0x52944c941c398c24318818c2),(220,p 0x990838731818c6)] ?_
  decide +kernel

theorem step75620 : Forces 14 118 12 [1,8,0,0,7,11,4,0,6,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step75621 : Forces 14 118 12 [1,8,0,0,7,0,4,11,6,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75622 : Forces 14 118 12 [1,8,0,0,7,0,4,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39557 : Forces 14 118 11 [1,8,0,0,7,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step75617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75618⟩, step75619⟩, True.intro⟩, step75620⟩, True.intro⟩, step75621⟩, True.intro⟩, step75622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21267 : Forces 14 118 10 [1,8,0,0,7,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step39551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39552⟩, step39553⟩, True.intro⟩, step39554⟩, True.intro⟩, step39555⟩, True.intro⟩, step39556⟩, step39557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11371 : Forces 14 118 9 [1,8,0,0,7,0,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21267
  decide +kernel

theorem step11372 : Forces 14 118 9 [1,0,8,0,7,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a9254a41c990628f1483162882),(1,p 0xdae52924c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step11373 : Forces 14 118 9 [1,0,0,8,7,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(112,p 0xdb66a925ca41c99262883107962882),(675,p 0xdb66a925ca41c99062873106962882),(112,p 0xdb66a9254a41c99062873106962882),(225,p 0x1b294a264a0e3c631448e1882),(449,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11374 : Forces 14 118 9 [1,0,0,0,7,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(388,p 0xdb66a9254a41c520c25051e7962882),(116,p 0xdb66a9254941c4a0c25051e7962882),(387,p 0xdb66a9254941c4a0c25051e6922082),(156,p 0x6d5294926420e21061238e1882),(310,p 0x36529421081238a1082),(271,p 0xb94a50842038a1082),(310,p 0x5ca52838a1082),(620,p 0xa1082)] ?_
  decide +kernel

theorem step11375 : Forces 14 118 9 [1,0,0,0,7,0,4,8,6,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step11376 : Forces 14 118 9 [1,0,0,0,7,0,4,0,6,8,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11377 : Forces 14 118 9 [1,0,0,0,7,0,4,0,6,0,8,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd524a94839320c51e5962882),(1,p 0x5ca524992838f1cc51648e1882)] ?_
  decide +kernel

theorem step4814 : Forces 14 118 8 [1,0,0,0,7,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step11370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11371⟩, step11372⟩, step11373⟩, True.intro⟩, step11374⟩, True.intro⟩, step11375⟩, True.intro⟩, step11376⟩, step11377⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
