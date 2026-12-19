import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11245 : Forces 14 118 9 [1,0,6,0,0,0,4,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f1883162882),(2,p 0x1b6ca524a9283913cd1083122082),(2,p 0x1b294a26420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39370 : Forces 14 118 11 [1,8,6,0,0,0,4,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step39371 : Forces 14 118 11 [1,8,6,10,0,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35492a520e4cf1ca40a51852882942),(666,p 0xdaa52924c941c79a2948),(667,p 0xdaa52924c841c79a2948),(667,p 0xa528318c)] ?_
  decide +kernel

theorem step75160 : Forces 14 118 12 [1,8,6,0,10,0,4,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75161 : Forces 14 118 12 [1,8,6,11,10,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4c83143988),(1,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step75162 : Forces 14 118 12 [1,8,6,0,10,11,4,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step75163 : Forces 14 118 12 [1,8,6,0,10,0,4,11,7,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step122770 : Forces 14 118 13 [1,8,6,0,10,0,4,0,7,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122771 : Forces 14 118 13 [1,8,6,12,10,0,4,0,7,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step155534 : Forces 14 118 14 [1,8,6,0,10,12,4,0,7,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155535 : Forces 14 118 14 [1,8,6,13,10,12,4,0,7,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step155536 : Forces 14 118 14 [1,8,6,0,10,12,4,13,7,11,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0xd9ab50d5a478e41852082902),(1666,p 0x356b122106)] ?_
  decide +kernel

theorem step155537 : Forces 14 118 14 [1,8,6,0,10,12,4,0,7,11,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step122772 : Forces 14 118 13 [1,8,6,0,10,12,4,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step155534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155536⟩, True.intro⟩, True.intro⟩, step155537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122773 : Forces 14 118 13 [1,8,6,0,10,0,4,12,7,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step122774 : Forces 14 118 13 [1,8,6,0,10,0,4,0,7,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75164 : Forces 14 118 12 [1,8,6,0,10,0,4,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step122770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122771⟩, True.intro⟩, step122772⟩, True.intro⟩, step122773⟩, True.intro⟩, True.intro⟩, step122774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75165 : Forces 14 118 12 [1,8,6,0,10,0,4,0,7,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39372 : Forces 14 118 11 [1,8,6,0,10,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step75160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75161⟩, True.intro⟩, step75162⟩, True.intro⟩, step75163⟩, True.intro⟩, step75164⟩, step75165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39373 : Forces 14 118 11 [1,8,6,0,0,10,4,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step39374 : Forces 14 118 11 [1,8,6,0,0,0,4,10,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step75166 : Forces 14 118 12 [1,8,6,0,0,0,4,0,7,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step75167 : Forces 14 118 12 [1,8,6,11,0,0,4,0,7,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step122775 : Forces 14 118 13 [1,8,6,0,11,0,4,0,7,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122776 : Forces 14 118 13 [1,8,6,12,11,0,4,0,7,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step155538 : Forces 14 118 14 [1,8,6,0,11,12,4,0,7,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155539 : Forces 14 118 14 [1,8,6,13,11,12,4,0,7,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step155540 : Forces 14 118 14 [1,8,6,0,11,12,4,13,7,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step155541 : Forces 14 118 14 [1,8,6,0,11,12,4,0,7,10,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step122777 : Forces 14 118 13 [1,8,6,0,11,12,4,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step155538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155540⟩, True.intro⟩, True.intro⟩, step155541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122778 : Forces 14 118 13 [1,8,6,0,11,0,4,12,7,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step122779 : Forces 14 118 13 [1,8,6,0,11,0,4,0,7,10,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step75168 : Forces 14 118 12 [1,8,6,0,11,0,4,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step122775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122776⟩, True.intro⟩, step122777⟩, True.intro⟩, step122778⟩, True.intro⟩, True.intro⟩, step122779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75169 : Forces 14 118 12 [1,8,6,0,0,11,4,0,7,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step75170 : Forces 14 118 12 [1,8,6,0,0,0,4,11,7,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75171 : Forces 14 118 12 [1,8,6,0,0,0,4,0,7,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39375 : Forces 14 118 11 [1,8,6,0,0,0,4,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step75166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75167⟩, step75168⟩, step75169⟩, True.intro⟩, step75170⟩, True.intro⟩, True.intro⟩, step75171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39376 : Forces 14 118 11 [1,8,6,0,0,0,4,0,7,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21129 : Forces 14 118 10 [1,8,6,0,0,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step39370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39371⟩, step39372⟩, step39373⟩, True.intro⟩, step39374⟩, True.intro⟩, step39375⟩, step39376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11246 : Forces 14 118 9 [1,8,6,0,0,0,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21129
  decide +kernel

theorem step11247 : Forces 14 118 9 [1,0,6,8,0,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step21130 : Forces 14 118 10 [1,0,6,0,8,0,4,0,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75172 : Forces 14 118 12 [1,9,6,0,8,0,4,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75173 : Forces 14 118 12 [1,9,6,11,8,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step75174 : Forces 14 118 12 [1,9,6,0,8,11,4,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step75175 : Forces 14 118 12 [1,9,6,0,8,0,4,11,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step75176 : Forces 14 118 12 [1,9,6,0,8,0,4,0,7,11,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e4c831478a41852082902),(370,p 0x366ad435692a520e4c831468a41842082102)] ?_
  decide +kernel

theorem step75177 : Forces 14 118 12 [1,9,6,0,8,0,4,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39377 : Forces 14 118 11 [1,9,6,0,8,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step75172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75173⟩, True.intro⟩, step75174⟩, True.intro⟩, step75175⟩, True.intro⟩, step75176⟩, step75177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21131 : Forces 14 118 10 [1,9,6,0,8,0,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39377
  decide +kernel

theorem step21132 : Forces 14 118 10 [1,0,6,9,8,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21133 : Forces 14 118 10 [1,0,6,0,8,9,4,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21134 : Forces 14 118 10 [1,0,6,0,8,0,4,9,7,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21135 : Forces 14 118 10 [1,0,6,0,8,0,4,0,7,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21136 : Forces 14 118 10 [1,0,6,0,8,0,4,0,7,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step11248 : Forces 14 118 9 [1,0,6,0,8,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step21130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21131⟩, True.intro⟩, step21132⟩, True.intro⟩, step21133⟩, True.intro⟩, step21134⟩, True.intro⟩, step21135⟩, step21136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21137 : Forces 14 118 10 [1,0,6,0,0,8,4,0,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75178 : Forces 14 118 12 [1,9,6,0,0,8,4,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step75179 : Forces 14 118 12 [1,9,6,11,0,8,4,0,7,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x36d9aa49529071283111ca40e51852882942),(1250,p 0x6d92949264a0e21061e2948),(833,p 0x5294)] ?_
  decide +kernel

theorem step75180 : Forces 14 118 12 [1,9,6,0,11,8,4,0,7,0,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x36d9aa495290712830941478e41852082902),(1111,p 0x36a94a4932107122106),(555,p 0x36a94a4912107122106),(1111,p 0x5294)] ?_
  decide +kernel

theorem step75181 : Forces 14 118 12 [1,9,6,0,0,8,4,11,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step75182 : Forces 14 118 12 [1,9,6,0,0,8,4,0,7,11,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad435692a520e29062278e41852082902),(371,p 0x366ad435692a520e25062278a41842082102),(370,p 0x366ad435692a520e25061e68a41842082102),(370,p 0x294a)] ?_
  decide +kernel

theorem step75183 : Forces 14 118 12 [1,9,6,0,0,8,4,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39378 : Forces 14 118 11 [1,9,6,0,0,8,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step75178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75179⟩, step75180⟩, True.intro⟩, True.intro⟩, step75181⟩, True.intro⟩, step75182⟩, step75183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21138 : Forces 14 118 10 [1,9,6,0,0,8,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39378
  decide +kernel

theorem step21139 : Forces 14 118 10 [1,0,6,9,0,8,4,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step21140 : Forces 14 118 10 [1,0,6,0,9,8,4,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21141 : Forces 14 118 10 [1,0,6,0,0,8,4,9,7,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step21142 : Forces 14 118 10 [1,0,6,0,0,8,4,0,7,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21143 : Forces 14 118 10 [1,0,6,0,0,8,4,0,7,0,9,3,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step11249 : Forces 14 118 9 [1,0,6,0,0,8,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step21137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21138⟩, True.intro⟩, step21139⟩, step21140⟩, True.intro⟩, True.intro⟩, step21141⟩, True.intro⟩, step21142⟩, step21143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11250 : Forces 14 118 9 [1,0,6,0,0,0,4,8,7,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0xdb66a922d4814a3954cf1883162882),(227,p 0xdb66a92294814a39344d1483162882),(454,p 0x36a94a4912cb10830e1882),(228,p 0x36a94a48f2cb10830e1882),(454,p 0x36a94a48f2c910830e1882)] ?_
  decide +kernel

theorem step11251 : Forces 14 118 9 [1,0,6,0,0,0,4,0,7,8,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11252 : Forces 14 118 9 [1,0,6,0,0,0,4,0,7,0,8,3,2] [] Required := by
  refine priced 10003 [(455,p 0x6cd524b94839344f1883162882),(454,p 0x6cc52499283913cb1483122082),(455,p 0x5ca524992838f3cb10830e1882),(454,p 0xa528990838f34910830e1882)] ?_
  decide +kernel

theorem step4771 : Forces 14 118 8 [1,0,6,0,0,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11246⟩, True.intro⟩, step11247⟩, step11248⟩, step11249⟩, True.intro⟩, step11250⟩, True.intro⟩, step11251⟩, step11252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11253 : Forces 14 118 9 [1,0,6,0,0,0,4,0,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39379 : Forces 14 118 11 [1,8,6,0,0,0,4,0,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step39380 : Forces 14 118 11 [1,8,6,10,0,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8caa520e4cf1ca40a51852882942),(1,p 0x1b356a2aa9283913c62902946),(1,p 0x1b356a2aa9283913c52902946),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step75184 : Forces 14 118 12 [1,8,6,0,10,0,4,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75185 : Forces 14 118 12 [1,8,6,11,10,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8aaa4a0e4473143188)] ?_
  decide +kernel

theorem step75186 : Forces 14 118 12 [1,8,6,0,10,11,4,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step75187 : Forces 14 118 12 [1,8,6,0,10,0,4,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step122780 : Forces 14 118 13 [1,8,6,0,10,0,4,0,11,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122781 : Forces 14 118 13 [1,8,6,12,10,0,4,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step155542 : Forces 14 118 14 [1,8,6,0,10,12,4,0,11,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155543 : Forces 14 118 14 [1,8,6,13,10,12,4,0,11,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step186821 : Forces 14 118 20 [1,8,6,0,10,12,4,13,11,7,0,3,2] [19] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186822 : Forces 14 118 20 [1,8,6,19,10,12,4,13,11,7,0,3,2] [] Required := by
  refine collision 2 5 6 10 35 ?_
  decide +kernel

theorem step186823 : Forces 14 118 20 [1,8,6,0,10,12,4,13,11,7,19,3,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step186703 : Forces 14 118 19 [1,8,6,0,10,12,4,13,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step186821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186131 : Forces 14 118 18 [1,8,6,0,10,12,4,13,11,7,0,3,2] [] Required := by
  refine advance 8 10 ?_ step186703
  decide +kernel

theorem step184266 : Forces 14 118 17 [1,8,6,0,10,12,4,13,11,7,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186131
  decide +kernel

theorem step179580 : Forces 14 118 16 [1,8,6,0,10,12,4,13,11,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184266
  decide +kernel

theorem step171206 : Forces 14 118 15 [1,8,6,0,10,12,4,13,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179580
  decide +kernel

theorem step155544 : Forces 14 118 14 [1,8,6,0,10,12,4,13,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171206
  decide +kernel

theorem step155545 : Forces 14 118 14 [1,8,6,0,10,12,4,0,11,7,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step122782 : Forces 14 118 13 [1,8,6,0,10,12,4,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step155542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155544⟩, True.intro⟩, True.intro⟩, step155545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122783 : Forces 14 118 13 [1,8,6,0,10,0,4,12,11,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444731458a41842082102)] ?_
  decide +kernel

theorem step122784 : Forces 14 118 13 [1,8,6,0,10,0,4,0,11,7,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75188 : Forces 14 118 12 [1,8,6,0,10,0,4,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step122780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122781⟩, True.intro⟩, step122782⟩, True.intro⟩, step122783⟩, True.intro⟩, True.intro⟩, step122784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75189 : Forces 14 118 12 [1,8,6,0,10,0,4,0,0,7,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39381 : Forces 14 118 11 [1,8,6,0,10,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step75184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75185⟩, True.intro⟩, step75186⟩, True.intro⟩, step75187⟩, step75188⟩, True.intro⟩, step75189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39382 : Forces 14 118 11 [1,8,6,0,0,10,4,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step39383 : Forces 14 118 11 [1,8,6,0,0,0,4,10,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step75190 : Forces 14 118 12 [1,8,6,0,0,0,4,0,10,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step75191 : Forces 14 118 12 [1,8,6,11,0,0,4,0,10,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step122785 : Forces 14 118 13 [1,8,6,0,11,0,4,0,10,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122786 : Forces 14 118 13 [1,8,6,12,11,0,4,0,10,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step155546 : Forces 14 118 14 [1,8,6,0,11,12,4,0,10,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155547 : Forces 14 118 14 [1,8,6,13,11,12,4,0,10,7,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step155548 : Forces 14 118 14 [1,8,6,0,11,12,4,13,10,7,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step155549 : Forces 14 118 14 [1,8,6,0,11,12,4,0,10,7,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step122787 : Forces 14 118 13 [1,8,6,0,11,12,4,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step155546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155548⟩, True.intro⟩, True.intro⟩, step155549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122788 : Forces 14 118 13 [1,8,6,0,11,0,4,12,10,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444731458a41842082102)] ?_
  decide +kernel

theorem step122789 : Forces 14 118 13 [1,8,6,0,11,0,4,0,10,7,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step75192 : Forces 14 118 12 [1,8,6,0,11,0,4,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step122785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122786⟩, True.intro⟩, step122787⟩, True.intro⟩, step122788⟩, True.intro⟩, True.intro⟩, step122789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75193 : Forces 14 118 12 [1,8,6,0,0,11,4,0,10,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step75194 : Forces 14 118 12 [1,8,6,0,0,0,4,11,10,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75195 : Forces 14 118 12 [1,8,6,0,0,0,4,0,10,7,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39384 : Forces 14 118 11 [1,8,6,0,0,0,4,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step75190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75191⟩, step75192⟩, step75193⟩, True.intro⟩, step75194⟩, True.intro⟩, True.intro⟩, step75195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39385 : Forces 14 118 11 [1,8,6,0,0,0,4,0,0,7,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21144 : Forces 14 118 10 [1,8,6,0,0,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step39379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39380⟩, step39381⟩, step39382⟩, True.intro⟩, step39383⟩, step39384⟩, True.intro⟩, step39385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11254 : Forces 14 118 9 [1,8,6,0,0,0,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21144
  decide +kernel

theorem step11255 : Forces 14 118 9 [1,0,6,8,0,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c99e394818a3162882),(666,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step21145 : Forces 14 118 10 [1,0,6,0,8,0,4,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75196 : Forces 14 118 12 [1,9,6,0,8,0,4,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75197 : Forces 14 118 12 [1,9,6,11,8,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step75198 : Forces 14 118 12 [1,9,6,0,8,11,4,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step75199 : Forces 14 118 12 [1,9,6,0,8,0,4,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step75200 : Forces 14 118 12 [1,9,6,0,8,0,4,0,11,7,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e4c831478a41852082902),(370,p 0x366ad435692a520e4c831468a41842082102)] ?_
  decide +kernel

theorem step75201 : Forces 14 118 12 [1,9,6,0,8,0,4,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39386 : Forces 14 118 11 [1,9,6,0,8,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step75196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75197⟩, True.intro⟩, step75198⟩, True.intro⟩, step75199⟩, step75200⟩, True.intro⟩, step75201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21146 : Forces 14 118 10 [1,9,6,0,8,0,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39386
  decide +kernel

theorem step21147 : Forces 14 118 10 [1,0,6,9,8,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21148 : Forces 14 118 10 [1,0,6,0,8,9,4,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8daa520e290612828f1c83162882),(666,p 0x366ad4553210710830b10830e1882)] ?_
  decide +kernel

theorem step21149 : Forces 14 118 10 [1,0,6,0,8,0,4,9,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step21150 : Forces 14 118 10 [1,0,6,0,8,0,4,0,9,7,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21151 : Forces 14 118 10 [1,0,6,0,8,0,4,0,0,7,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11256 : Forces 14 118 9 [1,0,6,0,8,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step21145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21146⟩, True.intro⟩, step21147⟩, True.intro⟩, step21148⟩, True.intro⟩, step21149⟩, step21150⟩, True.intro⟩, step21151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21152 : Forces 14 118 10 [1,0,6,0,0,8,4,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75202 : Forces 14 118 12 [1,9,6,0,0,8,4,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step75203 : Forces 14 118 12 [1,9,6,11,0,8,4,0,0,7,0,3,2] [] Required := by
  refine priced 10001 [(541,p 0x366ad46d529071483111ca40c51852882942),(270,p 0x6cd5a8baa4a0e21061e3148),(270,p 0x6cd5a8aaa4a0e21061e3148),(270,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step75204 : Forces 14 118 12 [1,9,6,0,11,8,4,0,0,7,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46d5290714830841478e41852082902),(333,p 0x6cd5a8aa6420e2106162106),(500,p 0x6cb5a8aa6420e2106122106)] ?_
  decide +kernel

theorem step75205 : Forces 14 118 12 [1,9,6,0,0,8,4,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step75206 : Forces 14 118 12 [1,9,6,0,0,8,4,0,11,7,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad435692a520e29062278e41852082902),(371,p 0x366ad435692a520e25062278a41842082102),(370,p 0x366ad435692a520e25061e68a41842082102),(370,p 0x294a)] ?_
  decide +kernel

theorem step75207 : Forces 14 118 12 [1,9,6,0,0,8,4,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39387 : Forces 14 118 11 [1,9,6,0,0,8,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step75202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75203⟩, step75204⟩, True.intro⟩, True.intro⟩, step75205⟩, step75206⟩, True.intro⟩, step75207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21153 : Forces 14 118 10 [1,9,6,0,0,8,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39387
  decide +kernel

theorem step21154 : Forces 14 118 10 [1,0,6,9,0,8,4,0,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step21155 : Forces 14 118 10 [1,0,6,0,9,8,4,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8daa520e290612828f1c83162882),(666,p 0x366ad4553210710830b10830e1882)] ?_
  decide +kernel

theorem step21156 : Forces 14 118 10 [1,0,6,0,0,8,4,9,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21157 : Forces 14 118 10 [1,0,6,0,0,8,4,0,9,7,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21158 : Forces 14 118 10 [1,0,6,0,0,8,4,0,0,7,9,3,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step11257 : Forces 14 118 9 [1,0,6,0,0,8,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step21152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21153⟩, True.intro⟩, step21154⟩, step21155⟩, True.intro⟩, True.intro⟩, step21156⟩, step21157⟩, True.intro⟩, step21158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11258 : Forces 14 118 9 [1,0,6,0,0,0,4,8,0,7,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11259 : Forces 14 118 9 [1,0,6,0,0,0,4,0,8,7,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11260 : Forces 14 118 9 [1,0,6,0,0,0,4,0,0,7,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f1483162882),(357,p 0x2a99283913cb1083122082),(358,p 0x2a99283913cb10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4772 : Forces 14 118 8 [1,0,6,0,0,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step11253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11254⟩, True.intro⟩, step11255⟩, step11256⟩, step11257⟩, True.intro⟩, step11258⟩, step11259⟩, True.intro⟩, step11260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4773 : Forces 14 118 8 [1,0,6,0,0,0,4,0,0,0,7,3,2] [] Required := by
  refine priced 10001 [(357,p 0xdb6b94839344f1883162882),(357,p 0xdae99283913cb1483122082),(357,p 0xdaa99283913cb1483122082),(358,p 0xdaa99283913cb14830e1882),(357,p 0x2a9a6420e3cd10840e1882)] ?_
  decide +kernel

theorem step4774 : Forces 14 118 8 [1,0,0,6,0,0,4,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b9483934472906962882),(2,p 0x36daaa9283913c62904922082),(2,p 0xdaa9a6420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
