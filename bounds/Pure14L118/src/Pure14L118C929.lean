import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11605 : Forces 14 118 9 [1,0,6,0,7,0,0,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f1883162882),(2,p 0x1b6ca524aa688e628d1083122082),(2,p 0x1b294a2689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40476 : Forces 14 118 11 [1,8,6,0,7,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step40477 : Forces 14 118 11 [1,8,6,10,7,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step77765 : Forces 14 118 12 [1,8,6,0,7,10,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step77766 : Forces 14 118 12 [1,8,6,11,7,10,0,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step77767 : Forces 14 118 12 [1,8,6,0,7,10,11,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step77768 : Forces 14 118 12 [1,8,6,0,7,10,0,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77769 : Forces 14 118 12 [1,8,6,0,7,10,0,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77770 : Forces 14 118 12 [1,8,6,0,7,10,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40478 : Forces 14 118 11 [1,8,6,0,7,10,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77766⟩, True.intro⟩, True.intro⟩, step77767⟩, step77768⟩, True.intro⟩, step77769⟩, step77770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77771 : Forces 14 118 12 [1,8,6,0,7,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77772 : Forces 14 118 12 [1,8,6,11,7,0,10,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step125814 : Forces 14 118 13 [1,8,6,0,7,11,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125815 : Forces 14 118 13 [1,8,6,12,7,11,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step125816 : Forces 14 118 13 [1,8,6,0,7,11,10,12,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step125817 : Forces 14 118 13 [1,8,6,0,7,11,10,0,4,12,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0x1b356a1ab497290712830941468c41852082902),(645,p 0x1b356a1ab495290712830841468c41852082902),(322,p 0x1ab5894202108)] ?_
  decide +kernel

theorem step125818 : Forces 14 118 13 [1,8,6,0,7,11,10,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77773 : Forces 14 118 12 [1,8,6,0,7,11,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125816⟩, True.intro⟩, step125817⟩, step125818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77774 : Forces 14 118 12 [1,8,6,0,7,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77775 : Forces 14 118 12 [1,8,6,0,7,0,10,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77776 : Forces 14 118 12 [1,8,6,0,7,0,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40479 : Forces 14 118 11 [1,8,6,0,7,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77772⟩, True.intro⟩, step77773⟩, True.intro⟩, step77774⟩, True.intro⟩, step77775⟩, step77776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40480 : Forces 14 118 11 [1,8,6,0,7,0,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step40481 : Forces 14 118 11 [1,8,6,0,7,0,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40482 : Forces 14 118 11 [1,8,6,0,7,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21659 : Forces 14 118 10 [1,8,6,0,7,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40477⟩, True.intro⟩, step40478⟩, step40479⟩, step40480⟩, True.intro⟩, step40481⟩, step40482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11606 : Forces 14 118 9 [1,8,6,0,7,0,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21659
  decide +kernel

theorem step11607 : Forces 14 118 9 [1,0,6,8,7,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398818c3162882),(2,p 0x6db29492a9a2398a18c4122082),(2,p 0xd94a51344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11608 : Forces 14 118 9 [1,0,6,0,7,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step21660 : Forces 14 118 10 [1,0,6,0,7,0,8,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step77777 : Forces 14 118 12 [1,9,6,0,7,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77778 : Forces 14 118 12 [1,9,6,11,7,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step77779 : Forces 14 118 12 [1,9,6,0,7,11,8,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step77780 : Forces 14 118 12 [1,9,6,0,7,0,8,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77781 : Forces 14 118 12 [1,9,6,0,7,0,8,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77782 : Forces 14 118 12 [1,9,6,0,7,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40483 : Forces 14 118 11 [1,9,6,0,7,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77778⟩, True.intro⟩, step77779⟩, True.intro⟩, step77780⟩, True.intro⟩, step77781⟩, step77782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21661 : Forces 14 118 10 [1,9,6,0,7,0,8,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40483
  decide +kernel

theorem step21662 : Forces 14 118 10 [1,0,6,9,7,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21663 : Forces 14 118 10 [1,0,6,0,7,9,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21664 : Forces 14 118 10 [1,0,6,0,7,0,8,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21665 : Forces 14 118 10 [1,0,6,0,7,0,8,0,4,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step40484 : Forces 14 118 11 [1,0,6,0,7,0,8,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f1883162882),(2,p 0x36529254941c88e628d1083122082),(2,p 0x14a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step157274 : Forces 14 118 14 [1,10,6,0,7,0,8,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step157275 : Forces 14 118 14 [1,10,6,13,7,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step180092 : Forces 14 118 16 [1,10,6,0,7,13,8,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step180093 : Forces 14 118 16 [1,10,6,15,7,13,8,0,4,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step180094 : Forces 14 118 16 [1,10,6,0,7,13,8,15,4,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x152949162106),(1,p 0x54a5242108)] ?_
  decide +kernel

theorem step180095 : Forces 14 118 16 [1,10,6,0,7,13,8,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step172152 : Forces 14 118 15 [1,10,6,0,7,13,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180094⟩, True.intro⟩, step180095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157276 : Forces 14 118 14 [1,10,6,0,7,13,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172152
  decide +kernel

theorem step157277 : Forces 14 118 14 [1,10,6,0,7,0,8,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step157278 : Forces 14 118 14 [1,10,6,0,7,0,8,0,4,13,9,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step125819 : Forces 14 118 13 [1,10,6,0,7,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157275⟩, True.intro⟩, step157276⟩, True.intro⟩, step157277⟩, True.intro⟩, step157278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77783 : Forces 14 118 12 [1,10,6,0,7,0,8,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125819
  decide +kernel

theorem step40485 : Forces 14 118 11 [1,10,6,0,7,0,8,0,4,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step77783
  decide +kernel

theorem step40486 : Forces 14 118 11 [1,0,6,10,7,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398818c3162882),(2,p 0xd94a495250722398a18c4122082),(2,p 0xa528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40487 : Forces 14 118 11 [1,0,6,0,7,10,8,0,4,0,9,3,2] [] Required := by
  refine priced 10000 [(76,p 0x1b354932520e250612828f18831a3082),(382,p 0x1b35492e520e250612828f1883162882),(76,p 0xd9aa495250712830f1883162882),(229,p 0xd9aa495250712830d1483122082),(153,p 0xd98a495250712830d1483122082),(382,p 0x54a524992838b10830e1882),(76,p 0x15294912840910830e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step40488 : Forces 14 118 11 [1,0,6,0,7,0,8,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40489 : Forces 14 118 11 [1,0,6,0,7,0,8,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21666 : Forces 14 118 10 [1,0,6,0,7,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40485⟩, True.intro⟩, step40486⟩, True.intro⟩, step40487⟩, True.intro⟩, step40488⟩, True.intro⟩, step40489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11609 : Forces 14 118 9 [1,0,6,0,7,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21661⟩, True.intro⟩, step21662⟩, True.intro⟩, step21663⟩, True.intro⟩, step21664⟩, True.intro⟩, step21665⟩, step21666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11610 : Forces 14 118 9 [1,0,6,0,7,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(203,p 0xdb66a9235482aa9262911c831a3082),(67,p 0xdb66a9235482a992629118831a3082),(406,p 0xdb66a9231482a992628d1883162882),(540,p 0x6d529492668c628b10830e1882),(338,p 0x64a52889a318a10840e1882)] ?_
  decide +kernel

theorem step11611 : Forces 14 118 9 [1,0,6,0,7,0,0,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step11612 : Forces 14 118 9 [1,0,6,0,7,0,0,0,4,0,8,3,2] [] Required := by
  refine priced 9999 [(167,p 0x6cd524caa992628f1883162882),(166,p 0x6cd524aa6990628d1883162882),(500,p 0x6cd524aa698e628d1483122082),(1000,p 0x54a5249a278c628b10830e1882),(167,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step4896 : Forces 14 118 8 [1,0,6,0,7,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11606⟩, True.intro⟩, step11607⟩, True.intro⟩, step11608⟩, step11609⟩, step11610⟩, True.intro⟩, step11611⟩, step11612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11613 : Forces 14 118 9 [1,0,6,0,0,7,0,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f1883162882),(2,p 0x1b6ca524aa641cc3cd1083122082),(2,p 0x1b294a2688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40490 : Forces 14 118 11 [1,8,6,0,0,7,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step40491 : Forces 14 118 11 [1,8,6,10,0,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6db35492aa92730f18a40c51852882942),(333,p 0xdaa52925531ce61a2948),(1000,p 0xdaa52924d11ce61a2948),(333,p 0xa52839ce)] ?_
  decide +kernel

theorem step40492 : Forces 14 118 11 [1,8,6,0,10,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(114,p 0x6db354936a94730939478e41862083102),(113,p 0x6db354936a94730939478c41862083102),(114,p 0x6db35492ea94730939478c41862083102),(341,p 0x6db35492aa92730939478c41862083102),(1023,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step77784 : Forces 14 118 12 [1,8,6,0,0,7,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step77785 : Forces 14 118 12 [1,8,6,11,0,7,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step77786 : Forces 14 118 12 [1,8,6,0,11,7,10,0,4,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x36d9aa497290714830941478e41862083102),(2,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step77787 : Forces 14 118 12 [1,8,6,0,0,7,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77788 : Forces 14 118 12 [1,8,6,0,0,7,10,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77789 : Forces 14 118 12 [1,8,6,0,0,7,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40493 : Forces 14 118 11 [1,8,6,0,0,7,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77785⟩, step77786⟩, True.intro⟩, True.intro⟩, step77787⟩, True.intro⟩, step77788⟩, step77789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40494 : Forces 14 118 11 [1,8,6,0,0,7,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step40495 : Forces 14 118 11 [1,8,6,0,0,7,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40496 : Forces 14 118 11 [1,8,6,0,0,7,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21667 : Forces 14 118 10 [1,8,6,0,0,7,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40491⟩, step40492⟩, True.intro⟩, step40493⟩, step40494⟩, True.intro⟩, step40495⟩, step40496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11614 : Forces 14 118 9 [1,8,6,0,0,7,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21667
  decide +kernel

theorem step11615 : Forces 14 118 9 [1,0,6,8,0,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 10001 [(215,p 0xdb66a926d528e62641481ca31a3082),(753,p 0xdb6629255324e61e314818a3122082),(107,p 0x6d7294926890730d14a4122082),(215,p 0x6d5294926890730d14a4122082),(108,p 0x6d529492678e730d14a4122082)] ?_
  decide +kernel

theorem step11616 : Forces 14 118 9 [1,0,6,0,8,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step21668 : Forces 14 118 10 [1,0,6,0,0,7,8,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21669 : Forces 14 118 10 [1,9,6,0,0,7,8,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21670 : Forces 14 118 10 [1,0,6,9,0,7,8,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step21671 : Forces 14 118 10 [1,0,6,0,9,7,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21672 : Forces 14 118 10 [1,0,6,0,0,7,8,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step21673 : Forces 14 118 10 [1,0,6,0,0,7,8,0,4,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21674 : Forces 14 118 10 [1,0,6,0,0,7,8,0,4,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step11617 : Forces 14 118 9 [1,0,6,0,0,7,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21669⟩, True.intro⟩, step21670⟩, step21671⟩, True.intro⟩, True.intro⟩, step21672⟩, True.intro⟩, step21673⟩, step21674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11618 : Forces 14 118 9 [1,0,6,0,0,7,0,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(238,p 0xdb66a9235482a51cc4d118831a3082),(238,p 0xdb66a9235482a51cc4cf18831a3082),(238,p 0xdb6529229482641cc34d1483122082),(953,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step11619 : Forces 14 118 9 [1,0,6,0,0,7,0,0,4,8,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step11620 : Forces 14 118 9 [1,0,6,0,0,7,0,0,4,0,8,3,2] [] Required := by
  refine priced 10000 [(114,p 0x6cd524baa49cc44f18831a3082),(57,p 0x6cd524aa649cc44f18831a3082),(115,p 0x6cd524aa649cc44f1883162882),(714,p 0x6cd524aa649cc3cd1883122082),(29,p 0xa5289a239cc34910830e1882),(714,p 0x294a2688e730d10840e1882),(28,p 0x294a2688e730b10840e1882)] ?_
  decide +kernel

theorem step4897 : Forces 14 118 8 [1,0,6,0,0,7,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11614⟩, True.intro⟩, step11615⟩, step11616⟩, True.intro⟩, step11617⟩, step11618⟩, True.intro⟩, step11619⟩, step11620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11621 : Forces 14 118 9 [1,0,6,0,0,0,7,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f1883162882),(2,p 0x1b6ca524a9283913cd1083122082),(2,p 0x1b294a26420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40497 : Forces 14 118 11 [1,8,6,0,0,0,7,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step40498 : Forces 14 118 11 [1,8,6,10,0,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step77790 : Forces 14 118 12 [1,8,6,0,10,0,7,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77791 : Forces 14 118 12 [1,8,6,11,10,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step125820 : Forces 14 118 13 [1,8,6,0,10,11,7,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125821 : Forces 14 118 13 [1,8,6,12,10,11,7,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step125822 : Forces 14 118 13 [1,8,6,0,10,11,7,12,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb66a92314814a38a51878e41862083102),(3,p 0x6d52949122106),(1,p 0x5294)] ?_
  decide +kernel

theorem step157279 : Forces 14 118 14 [1,8,6,0,10,11,7,0,4,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157280 : Forces 14 118 14 [1,8,6,13,10,11,7,0,4,12,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step157281 : Forces 14 118 14 [1,8,6,0,10,11,7,13,4,12,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step157282 : Forces 14 118 14 [1,8,6,0,10,11,7,0,4,12,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step125823 : Forces 14 118 13 [1,8,6,0,10,11,7,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step157279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157281⟩, True.intro⟩, True.intro⟩, step157282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125824 : Forces 14 118 13 [1,8,6,0,10,11,7,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77792 : Forces 14 118 12 [1,8,6,0,10,11,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125822⟩, True.intro⟩, step125823⟩, step125824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77793 : Forces 14 118 12 [1,8,6,0,10,0,7,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77794 : Forces 14 118 12 [1,8,6,0,10,0,7,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77795 : Forces 14 118 12 [1,8,6,0,10,0,7,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40499 : Forces 14 118 11 [1,8,6,0,10,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77791⟩, True.intro⟩, step77792⟩, True.intro⟩, step77793⟩, True.intro⟩, step77794⟩, step77795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77796 : Forces 14 118 12 [1,8,6,0,0,10,7,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step77797 : Forces 14 118 12 [1,8,6,11,0,10,7,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step125825 : Forces 14 118 13 [1,8,6,0,11,10,7,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125826 : Forces 14 118 13 [1,8,6,12,11,10,7,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step125827 : Forces 14 118 13 [1,8,6,0,11,10,7,12,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb66a92314814a38a51878e41862083102),(3,p 0x6d52949122106),(1,p 0x5294)] ?_
  decide +kernel

theorem step157283 : Forces 14 118 14 [1,8,6,0,11,10,7,0,4,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157284 : Forces 14 118 14 [1,8,6,13,11,10,7,0,4,12,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step157285 : Forces 14 118 14 [1,8,6,0,11,10,7,13,4,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step157286 : Forces 14 118 14 [1,8,6,0,11,10,7,0,4,12,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step125828 : Forces 14 118 13 [1,8,6,0,11,10,7,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step157283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157285⟩, True.intro⟩, True.intro⟩, step157286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125829 : Forces 14 118 13 [1,8,6,0,11,10,7,0,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77798 : Forces 14 118 12 [1,8,6,0,11,10,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125827⟩, True.intro⟩, step125828⟩, step125829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77799 : Forces 14 118 12 [1,8,6,0,0,10,7,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77800 : Forces 14 118 12 [1,8,6,0,0,10,7,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77801 : Forces 14 118 12 [1,8,6,0,0,10,7,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40500 : Forces 14 118 11 [1,8,6,0,0,10,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77797⟩, step77798⟩, True.intro⟩, True.intro⟩, step77799⟩, True.intro⟩, step77800⟩, step77801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40501 : Forces 14 118 11 [1,8,6,0,0,0,7,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step40502 : Forces 14 118 11 [1,8,6,0,0,0,7,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40503 : Forces 14 118 11 [1,8,6,0,0,0,7,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21675 : Forces 14 118 10 [1,8,6,0,0,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40498⟩, step40499⟩, step40500⟩, True.intro⟩, step40501⟩, True.intro⟩, step40502⟩, step40503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11622 : Forces 14 118 9 [1,8,6,0,0,0,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21675
  decide +kernel

theorem step11623 : Forces 14 118 9 [1,0,6,8,0,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step21676 : Forces 14 118 10 [1,0,6,0,8,0,7,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step77802 : Forces 14 118 12 [1,9,6,0,8,0,7,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77803 : Forces 14 118 12 [1,9,6,11,8,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step77804 : Forces 14 118 12 [1,9,6,0,8,11,7,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step77805 : Forces 14 118 12 [1,9,6,0,8,0,7,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77806 : Forces 14 118 12 [1,9,6,0,8,0,7,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77807 : Forces 14 118 12 [1,9,6,0,8,0,7,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40504 : Forces 14 118 11 [1,9,6,0,8,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77803⟩, True.intro⟩, step77804⟩, True.intro⟩, step77805⟩, True.intro⟩, step77806⟩, step77807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21677 : Forces 14 118 10 [1,9,6,0,8,0,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40504
  decide +kernel

theorem step21678 : Forces 14 118 10 [1,0,6,9,8,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21679 : Forces 14 118 10 [1,0,6,0,8,9,7,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21680 : Forces 14 118 10 [1,0,6,0,8,0,7,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21681 : Forces 14 118 10 [1,0,6,0,8,0,7,0,4,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step40505 : Forces 14 118 11 [1,0,6,0,8,0,7,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f1883162882),(2,p 0x36529254941c88e628d1083122082),(2,p 0x14a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step157287 : Forces 14 118 14 [1,10,6,0,8,0,7,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step157288 : Forces 14 118 14 [1,10,6,13,8,0,7,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4473143188),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step180096 : Forces 14 118 16 [1,10,6,0,8,13,7,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step180097 : Forces 14 118 16 [1,10,6,15,8,13,7,0,4,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step180098 : Forces 14 118 16 [1,10,6,0,8,13,7,15,4,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x152949162106),(1,p 0x54a5242108)] ?_
  decide +kernel

theorem step180099 : Forces 14 118 16 [1,10,6,0,8,13,7,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step172153 : Forces 14 118 15 [1,10,6,0,8,13,7,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180098⟩, True.intro⟩, step180099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157289 : Forces 14 118 14 [1,10,6,0,8,13,7,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172153
  decide +kernel

theorem step157290 : Forces 14 118 14 [1,10,6,0,8,0,7,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step157291 : Forces 14 118 14 [1,10,6,0,8,0,7,0,4,13,9,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step125830 : Forces 14 118 13 [1,10,6,0,8,0,7,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157288⟩, True.intro⟩, step157289⟩, True.intro⟩, step157290⟩, True.intro⟩, step157291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77808 : Forces 14 118 12 [1,10,6,0,8,0,7,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125830
  decide +kernel

theorem step40506 : Forces 14 118 11 [1,10,6,0,8,0,7,0,4,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step77808
  decide +kernel

theorem step40507 : Forces 14 118 11 [1,0,6,10,8,0,7,0,4,0,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398818c3162882),(2,p 0xd94a495250722398a18c4122082),(2,p 0xa528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40508 : Forces 14 118 11 [1,0,6,0,8,10,7,0,4,0,9,3,2] [] Required := by
  refine priced 10000 [(76,p 0x1b354932520e250612828f18831a3082),(382,p 0x1b35492e520e250612828f1883162882),(76,p 0xd9aa495250712830f1883162882),(229,p 0xd9aa495250712830d1483122082),(153,p 0xd98a495250712830d1483122082),(382,p 0x54a524992838b10830e1882),(76,p 0x15294912840910830e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step40509 : Forces 14 118 11 [1,0,6,0,8,0,7,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40510 : Forces 14 118 11 [1,0,6,0,8,0,7,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21682 : Forces 14 118 10 [1,0,6,0,8,0,7,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40506⟩, True.intro⟩, step40507⟩, True.intro⟩, step40508⟩, True.intro⟩, step40509⟩, True.intro⟩, step40510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11624 : Forces 14 118 9 [1,0,6,0,8,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21677⟩, True.intro⟩, step21678⟩, True.intro⟩, step21679⟩, True.intro⟩, step21680⟩, True.intro⟩, step21681⟩, step21682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21683 : Forces 14 118 10 [1,0,6,0,0,8,7,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21684 : Forces 14 118 10 [1,9,6,0,0,8,7,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21685 : Forces 14 118 10 [1,0,6,9,0,8,7,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step21686 : Forces 14 118 10 [1,0,6,0,9,8,7,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21687 : Forces 14 118 10 [1,0,6,0,0,8,7,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step21688 : Forces 14 118 10 [1,0,6,0,0,8,7,0,4,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21689 : Forces 14 118 10 [1,0,6,0,0,8,7,0,4,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step11625 : Forces 14 118 9 [1,0,6,0,0,8,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21684⟩, True.intro⟩, step21685⟩, step21686⟩, True.intro⟩, True.intro⟩, step21687⟩, True.intro⟩, step21688⟩, step21689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11626 : Forces 14 118 9 [1,0,6,0,0,0,7,8,4,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0xdb66a922d4814a3954cf1883162882),(227,p 0xdb66a92294814a39344d1483162882),(454,p 0x36a94a4912cb10830e1882),(228,p 0x36a94a48f2cb10830e1882),(454,p 0x36a94a48f2c910830e1882)] ?_
  decide +kernel

theorem step11627 : Forces 14 118 9 [1,0,6,0,0,0,7,0,4,8,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11628 : Forces 14 118 9 [1,0,6,0,0,0,7,0,4,0,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd52499283933cd1483122082),(1,p 0x54a524992838f34b10830e1882)] ?_
  decide +kernel

theorem step4898 : Forces 14 118 8 [1,0,6,0,0,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11622⟩, True.intro⟩, step11623⟩, step11624⟩, step11625⟩, True.intro⟩, step11626⟩, True.intro⟩, step11627⟩, step11628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4899 : Forces 14 118 8 [1,0,6,0,0,0,0,7,4,0,0,3,2] [] Required := by
  refine priced 10001 [(162,p 0x1b6cd5246a905554cf18831a3082),(73,p 0x1b6cd5246a905534cf18831a3082),(427,p 0x1b6cd5245a9055344d1883162882),(117,p 0x1b54a52452904cf34b1083122082),(353,p 0xdaa52924cf34b10830e1882),(500,p 0xdaa529244f34910830e1882),(30,p 0x14a50f34b10840e1882)] ?_
  decide +kernel

theorem step4900 : Forces 14 118 8 [1,0,6,0,0,0,0,0,4,7,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab49755544f1883162882),(263,p 0x1b356a1ab49755344f1883162882),(263,p 0x1b356a1ab49555344d1883162882),(264,p 0x1b356a1ab4955513cb1483122082),(263,p 0x113cd14a50e1882),(526,p 0x18c60a1082)] ?_
  decide +kernel

theorem step4901 : Forces 14 118 8 [1,0,6,0,0,0,0,0,4,0,7,3,2] [] Required := by
  refine priced 10001 [(455,p 0xd9aa4954d344d1883162882),(454,p 0xd9aa4954d33cd1483122082),(455,p 0xb94a4934cf34b10830e1882),(454,p 0x14a51344f34910830e1882)] ?_
  decide +kernel

theorem step4902 : Forces 14 118 8 [1,0,0,6,0,0,0,0,4,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa4975534472906962882),(2,p 0x36d94a4954d13c62904922082),(2,p 0x3652944d13c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21690 : Forces 14 118 10 [1,7,0,6,0,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step21691 : Forces 14 118 10 [1,7,9,6,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a925d54cf1ca40c51852882942),(1,p 0xdb66a925554cf18a40a51852882942),(2,p 0x1b54a5249a679a2948)] ?_
  decide +kernel

theorem step21692 : Forces 14 118 10 [1,7,0,6,9,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10001 [(81,p 0xdb66a926d54c931449883c618830c2),(732,p 0xdb66a925d54c8314398834518828c2),(81,p 0xdb66a925534c8314398834518828c2),(82,p 0xdaa52924d33c631431882c418820c2),(244,p 0x1ab5933c631818c6)] ?_
  decide +kernel

end Pure14L118
