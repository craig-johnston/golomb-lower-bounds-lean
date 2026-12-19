import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11705 : Forces 14 118 9 [1,0,7,0,0,0,6,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f1883162882),(2,p 0x1b6ca524a9283913cd1083122082),(2,p 0x1b294a26420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40704 : Forces 14 118 11 [1,8,7,0,0,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step40705 : Forces 14 118 11 [1,8,7,10,0,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step78231 : Forces 14 118 12 [1,8,7,0,10,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step78232 : Forces 14 118 12 [1,8,7,11,10,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step126248 : Forces 14 118 13 [1,8,7,0,10,11,6,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step126249 : Forces 14 118 13 [1,8,7,12,10,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step126250 : Forces 14 118 13 [1,8,7,0,10,11,6,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step126251 : Forces 14 118 13 [1,8,7,0,10,11,6,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126252 : Forces 14 118 13 [1,8,7,0,10,11,6,0,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78233 : Forces 14 118 12 [1,8,7,0,10,11,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126250⟩, True.intro⟩, step126251⟩, step126252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78234 : Forces 14 118 12 [1,8,7,0,10,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step78235 : Forces 14 118 12 [1,8,7,0,10,0,6,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78236 : Forces 14 118 12 [1,8,7,0,10,0,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40706 : Forces 14 118 11 [1,8,7,0,10,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78232⟩, True.intro⟩, step78233⟩, True.intro⟩, step78234⟩, True.intro⟩, step78235⟩, step78236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40707 : Forces 14 118 11 [1,8,7,0,0,10,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step40708 : Forces 14 118 11 [1,8,7,0,0,0,6,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step40709 : Forces 14 118 11 [1,8,7,0,0,0,6,0,4,10,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x6cd5a86ad25ca41caa678c41852082902),(545,p 0x6cd5a86ad254a41c9a278a41852082902),(364,p 0x6cd5a86ad254a41c99e68a41842082102),(182,p 0x1a294a)] ?_
  decide +kernel

theorem step40710 : Forces 14 118 11 [1,8,7,0,0,0,6,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21759 : Forces 14 118 10 [1,8,7,0,0,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40705⟩, step40706⟩, step40707⟩, True.intro⟩, step40708⟩, True.intro⟩, step40709⟩, step40710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11706 : Forces 14 118 9 [1,8,7,0,0,0,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21759
  decide +kernel

theorem step11707 : Forces 14 118 9 [1,0,7,8,0,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step21760 : Forces 14 118 10 [1,0,7,0,8,0,6,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78237 : Forces 14 118 12 [1,9,7,0,8,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step78238 : Forces 14 118 12 [1,9,7,11,8,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step78239 : Forces 14 118 12 [1,9,7,0,8,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step78240 : Forces 14 118 12 [1,9,7,0,8,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step78241 : Forces 14 118 12 [1,9,7,0,8,0,6,0,4,11,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x366ad435692e520e54931478c41852082902),(545,p 0x366ad435692a520e4c831478a41852082902),(364,p 0x366ad435692a520e4c731468a41842082102)] ?_
  decide +kernel

theorem step78242 : Forces 14 118 12 [1,9,7,0,8,0,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40711 : Forces 14 118 11 [1,9,7,0,8,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78238⟩, True.intro⟩, step78239⟩, True.intro⟩, step78240⟩, True.intro⟩, step78241⟩, step78242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21761 : Forces 14 118 10 [1,9,7,0,8,0,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40711
  decide +kernel

theorem step21762 : Forces 14 118 10 [1,0,7,9,8,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21763 : Forces 14 118 10 [1,0,7,0,8,9,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21764 : Forces 14 118 10 [1,0,7,0,8,0,6,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21765 : Forces 14 118 10 [1,0,7,0,8,0,6,0,4,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step40712 : Forces 14 118 11 [1,0,7,0,8,0,6,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f1883162882),(2,p 0x36529254941c88e628d1083122082),(2,p 0x14a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step157444 : Forces 14 118 14 [1,10,7,0,8,0,6,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step157445 : Forces 14 118 14 [1,10,7,13,8,0,6,0,4,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143188),(1,p 0xa94a49325071e318a),(1,p 0x318c)] ?_
  decide +kernel

theorem step157446 : Forces 14 118 14 [1,10,7,0,8,13,6,0,4,0,9,3,2] [] Required := by
  refine priced 9999 [(217,p 0xd9aa495250712830841478c41852082902),(435,p 0x6cd524992838841868a41842082102),(1522,p 0xb94a4932507162106)] ?_
  decide +kernel

theorem step157447 : Forces 14 118 14 [1,10,7,0,8,0,6,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step157448 : Forces 14 118 14 [1,10,7,0,8,0,6,0,4,13,9,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step126253 : Forces 14 118 13 [1,10,7,0,8,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157445⟩, True.intro⟩, step157446⟩, True.intro⟩, step157447⟩, True.intro⟩, step157448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78243 : Forces 14 118 12 [1,10,7,0,8,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step126253
  decide +kernel

theorem step40713 : Forces 14 118 11 [1,10,7,0,8,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step78243
  decide +kernel

theorem step40714 : Forces 14 118 11 [1,0,7,10,8,0,6,0,4,0,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398818c3162882),(2,p 0xd94a495250722398a18c4122082),(2,p 0xa528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40715 : Forces 14 118 11 [1,0,7,0,8,10,6,0,4,0,9,3,2] [] Required := by
  refine priced 10000 [(76,p 0x1b354932520e250612828f18831a3082),(382,p 0x1b35492e520e250612828f1883162882),(76,p 0xd9aa495250712830f1883162882),(229,p 0xd9aa495250712830d1483122082),(153,p 0xd98a495250712830d1483122082),(382,p 0x54a524992838b10830e1882),(76,p 0x15294912840910830e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step40716 : Forces 14 118 11 [1,0,7,0,8,0,6,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40717 : Forces 14 118 11 [1,0,7,0,8,0,6,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21766 : Forces 14 118 10 [1,0,7,0,8,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40713⟩, True.intro⟩, step40714⟩, True.intro⟩, step40715⟩, True.intro⟩, step40716⟩, True.intro⟩, step40717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11708 : Forces 14 118 9 [1,0,7,0,8,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21761⟩, True.intro⟩, step21762⟩, True.intro⟩, step21763⟩, True.intro⟩, step21764⟩, True.intro⟩, step21765⟩, step21766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21767 : Forces 14 118 10 [1,0,7,0,0,8,6,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78244 : Forces 14 118 12 [1,9,7,0,0,8,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step78245 : Forces 14 118 12 [1,9,7,11,0,8,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa495290712830f1ca40c51852882942),(417,p 0x36a94a49325071a2948),(417,p 0xdaa52924c941c294a)] ?_
  decide +kernel

theorem step78246 : Forces 14 118 12 [1,9,7,0,11,8,6,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step78247 : Forces 14 118 12 [1,9,7,0,0,8,6,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step78248 : Forces 14 118 12 [1,9,7,0,0,8,6,0,4,11,0,3,2] [] Required := by
  refine priced 4999 [(86,p 0x366ad435692e520e29062678c41852082902),(259,p 0x366ad435692e520e25062278c41852082902),(172,p 0x366ad435692a520e25061e68a41842082102)] ?_
  decide +kernel

theorem step78249 : Forces 14 118 12 [1,9,7,0,0,8,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40718 : Forces 14 118 11 [1,9,7,0,0,8,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78245⟩, step78246⟩, True.intro⟩, True.intro⟩, step78247⟩, True.intro⟩, step78248⟩, step78249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21768 : Forces 14 118 10 [1,9,7,0,0,8,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40718
  decide +kernel

theorem step21769 : Forces 14 118 10 [1,0,7,9,0,8,6,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step21770 : Forces 14 118 10 [1,0,7,0,9,8,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21771 : Forces 14 118 10 [1,0,7,0,0,8,6,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step21772 : Forces 14 118 10 [1,0,7,0,0,8,6,0,4,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21773 : Forces 14 118 10 [1,0,7,0,0,8,6,0,4,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step11709 : Forces 14 118 9 [1,0,7,0,0,8,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21768⟩, True.intro⟩, step21769⟩, step21770⟩, True.intro⟩, True.intro⟩, step21771⟩, True.intro⟩, step21772⟩, step21773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11710 : Forces 14 118 9 [1,0,7,0,0,0,6,8,4,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0xdb66a922d4814a3954cf1883162882),(227,p 0xdb66a92294814a39344d1483162882),(454,p 0x36a94a4912cb10830e1882),(228,p 0x36a94a48f2cb10830e1882),(454,p 0x36a94a48f2c910830e1882)] ?_
  decide +kernel

theorem step11711 : Forces 14 118 9 [1,0,7,0,0,0,6,0,4,8,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11712 : Forces 14 118 9 [1,0,7,0,0,0,6,0,4,0,8,3,2] [] Required := by
  refine priced 10000 [(278,p 0x6cd524a94839344f1883162882),(278,p 0x6cd52499283933cd1483122082),(277,p 0x6cc52499283913cb1483122082),(556,p 0x5ca524992838f3cb10830e1882),(278,p 0x5ca524992838f34b10830e1882),(277,p 0x54a524992838f34b10830e1882)] ?_
  decide +kernel

theorem step4931 : Forces 14 118 8 [1,0,7,0,0,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11706⟩, True.intro⟩, step11707⟩, step11708⟩, step11709⟩, True.intro⟩, step11710⟩, True.intro⟩, step11711⟩, step11712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11713 : Forces 14 118 9 [1,0,0,7,0,0,6,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b9483934472906962882),(2,p 0x1b6ca524a9283913c62904922082),(2,p 0x1b294a26420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40719 : Forces 14 118 11 [1,8,0,7,0,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40720 : Forces 14 118 11 [1,8,10,7,0,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step40721 : Forces 14 118 11 [1,8,0,7,10,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35492a520e4c9314398834518828c2),(1,p 0x6db35492a520e4c831439882c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step78250 : Forces 14 118 12 [1,8,0,7,0,10,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78251 : Forces 14 118 12 [1,8,11,7,0,10,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa495290712830f1ca40c51852882942),(417,p 0x36a94a49325071a2948),(417,p 0xdaa52924c941c294a)] ?_
  decide +kernel

theorem step78252 : Forces 14 118 12 [1,8,0,7,11,10,6,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78253 : Forces 14 118 12 [1,8,0,7,0,10,6,11,4,0,0,3,2] [] Required := by
  refine priced 10006 [(233,p 0x36d9aa48d5206a8e29462649483c618830c2),(465,p 0x1b6cc524529029471e39482c418820c2),(930,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step78254 : Forces 14 118 12 [1,8,0,7,0,10,6,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78255 : Forces 14 118 12 [1,8,0,7,0,10,6,0,4,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step40722 : Forces 14 118 11 [1,8,0,7,0,10,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78251⟩, True.intro⟩, step78252⟩, True.intro⟩, True.intro⟩, step78253⟩, True.intro⟩, step78254⟩, step78255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40723 : Forces 14 118 11 [1,8,0,7,0,0,6,10,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x6db35491aa40d51caa649483c618830c2),(953,p 0x1b54a524796294824318818c2)] ?_
  decide +kernel

theorem step40724 : Forces 14 118 11 [1,8,0,7,0,0,6,0,4,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step78256 : Forces 14 118 12 [1,8,0,7,0,0,6,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step78257 : Forces 14 118 12 [1,8,11,7,0,0,6,0,4,0,10,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b35492a4a0e4cf1ca40a51852882942),(1,p 0x6cd52499283933c62902946),(4,p 0x2a52924c841c7962948),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step78258 : Forces 14 118 12 [1,8,0,7,11,0,6,0,4,0,10,3,2] [] Required := by
  refine priced 10004 [(385,p 0x1b35492a520e4c8314398834518828c2),(577,p 0x1b35492a520e4c831439882c518828c2),(192,p 0xa94a49325071e318a24318818c2),(192,p 0x990838731818c6)] ?_
  decide +kernel

theorem step126254 : Forces 14 118 13 [1,8,0,7,0,11,6,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step126255 : Forces 14 118 13 [1,8,12,7,0,11,6,0,4,0,10,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9aa495250712830f1ca40c51852882942),(851,p 0x36629254941c4a0c3c72902946),(638,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step126256 : Forces 14 118 13 [1,8,0,7,12,11,6,0,4,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step126257 : Forces 14 118 13 [1,8,0,7,0,11,6,12,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9229481e39482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step126258 : Forces 14 118 13 [1,8,0,7,0,11,6,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78259 : Forces 14 118 12 [1,8,0,7,0,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126255⟩, True.intro⟩, step126256⟩, True.intro⟩, True.intro⟩, step126257⟩, True.intro⟩, step126258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78260 : Forces 14 118 12 [1,8,0,7,0,0,6,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step78261 : Forces 14 118 12 [1,8,0,7,0,0,6,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40725 : Forces 14 118 11 [1,8,0,7,0,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step78256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78257⟩, True.intro⟩, step78258⟩, step78259⟩, True.intro⟩, step78260⟩, True.intro⟩, step78261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21774 : Forces 14 118 10 [1,8,0,7,0,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40720⟩, True.intro⟩, step40721⟩, step40722⟩, True.intro⟩, step40723⟩, True.intro⟩, step40724⟩, step40725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11714 : Forces 14 118 9 [1,8,0,7,0,0,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21774
  decide +kernel

theorem step11715 : Forces 14 118 9 [1,0,8,7,0,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step11716 : Forces 14 118 9 [1,0,0,7,8,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(112,p 0xdb66a925ca41c99262883107962882),(675,p 0xdb66a925ca41c99062873106962882),(112,p 0xdb66a9254a41c99062873106962882),(225,p 0x1b294a264a0e3c631448e1882),(449,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11717 : Forces 14 118 9 [1,0,0,7,0,8,6,0,4,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11718 : Forces 14 118 9 [1,0,0,7,0,0,6,8,4,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11719 : Forces 14 118 9 [1,0,0,7,0,0,6,0,4,8,0,3,2] [] Required := by
  refine priced 50 [(1,p 0xd9ab50d5a4b9483954472906962882),(3,p 0xd9ab50d5a4b9483934472906962882),(1,p 0xd9ab50d5a4b9483933c72904922082)] ?_
  decide +kernel

theorem step11720 : Forces 14 118 9 [1,0,0,7,0,0,6,0,4,0,8,3,2] [] Required := by
  refine priced 10002 [(323,p 0x6cd524b9483934472906962882),(161,p 0x6cd524b9483933c72905962882),(484,p 0x6cd524a9283933c72905922082),(161,p 0x54a524992838f2c529048e1882),(1290,p 0x421034529438a1082)] ?_
  decide +kernel

theorem step4932 : Forces 14 118 8 [1,0,0,7,0,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11714⟩, step11715⟩, True.intro⟩, step11716⟩, step11717⟩, True.intro⟩, step11718⟩, True.intro⟩, step11719⟩, step11720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11721 : Forces 14 118 9 [1,0,0,0,7,0,6,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839320c51e6962882),(2,p 0x1b6ca524a9283911cc51a4922082),(2,p 0x6ca528990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40726 : Forces 14 118 11 [1,8,0,0,7,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step78262 : Forces 14 118 12 [1,8,10,0,7,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step78263 : Forces 14 118 12 [1,8,10,11,7,0,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step78264 : Forces 14 118 12 [1,8,10,0,7,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step78265 : Forces 14 118 12 [1,8,10,0,7,0,6,11,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48d520528e4c931478c41852082902),(357,p 0x36d9aa48b520528e4c931478c41852082902),(715,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step78266 : Forces 14 118 12 [1,8,10,0,7,0,6,0,4,11,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x366ad435692e520e54931478c41852082902),(545,p 0x366ad435692a520e4c831478a41852082902),(364,p 0x366ad435692a520e4c731468a41842082102)] ?_
  decide +kernel

theorem step126259 : Forces 14 118 13 [1,8,10,0,7,0,6,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step126260 : Forces 14 118 13 [1,8,10,12,7,0,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step126261 : Forces 14 118 13 [1,8,10,0,7,12,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step126262 : Forces 14 118 13 [1,8,10,0,7,0,6,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126263 : Forces 14 118 13 [1,8,10,0,7,0,6,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78267 : Forces 14 118 12 [1,8,10,0,7,0,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126260⟩, True.intro⟩, step126261⟩, True.intro⟩, step126262⟩, True.intro⟩, step126263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40727 : Forces 14 118 11 [1,8,10,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78263⟩, True.intro⟩, step78264⟩, True.intro⟩, step78265⟩, True.intro⟩, step78266⟩, step78267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40728 : Forces 14 118 11 [1,8,0,10,7,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35492a520e4c9314398834518828c2),(1,p 0x6db35492a520e4c831439882c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step40729 : Forces 14 118 11 [1,8,0,0,7,10,6,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(758,p 0x6db35492a520e250612828f34518828c2),(151,p 0x6db35492a520e250612828f2c418820c2),(455,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step40730 : Forces 14 118 11 [1,8,0,0,7,0,6,10,4,0,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x6db35491aa40a51c992628f34518828c2),(357,p 0x6db354916a40a51c992628f34518828c2),(715,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step40731 : Forces 14 118 11 [1,8,0,0,7,0,6,0,4,10,0,3,2] [] Required := by
  refine priced 9997 [(120,p 0x6cd5a86ad264a41ca92628f34518828c2),(482,p 0x6cd5a86ad254a41c990628f2c518828c2),(241,p 0x6cd5a86ad254a41c990628d2c518828c2),(241,p 0x6cd5a86ad254a41c98e628d2c418820c2),(603,p 0x631818c6)] ?_
  decide +kernel

theorem step78268 : Forces 14 118 12 [1,8,0,0,7,0,6,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step126264 : Forces 14 118 13 [1,8,11,0,7,0,6,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step126265 : Forces 14 118 13 [1,8,11,12,7,0,6,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step126266 : Forces 14 118 13 [1,8,11,0,7,12,6,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step126267 : Forces 14 118 13 [1,8,11,0,7,0,6,12,4,0,10,3,2] [] Required := by
  refine priced 9999 [(588,p 0xd9aa48b520528e4c831478a41852082902),(588,p 0xa94a48f18c5162106),(589,p 0x2a52923c63142908),(588,p 0xa94a4873182908)] ?_
  decide +kernel

theorem step126268 : Forces 14 118 13 [1,8,11,0,7,0,6,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step78269 : Forces 14 118 12 [1,8,11,0,7,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126265⟩, True.intro⟩, step126266⟩, True.intro⟩, step126267⟩, True.intro⟩, step126268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78270 : Forces 14 118 12 [1,8,0,11,7,0,6,0,4,0,10,3,2] [] Required := by
  refine priced 10004 [(385,p 0x1b35492a520e4c8314398834518828c2),(577,p 0x1b35492a520e4c831439882c518828c2),(192,p 0xa94a49325071e318a24318818c2),(192,p 0x990838731818c6)] ?_
  decide +kernel

theorem step126269 : Forces 14 118 13 [1,8,0,0,7,11,6,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step172255 : Forces 14 118 15 [1,8,12,0,7,11,6,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step172256 : Forces 14 118 15 [1,8,12,14,7,11,6,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step172257 : Forces 14 118 15 [1,8,12,0,7,11,6,14,4,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172258 : Forces 14 118 15 [1,8,12,0,7,11,6,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step157449 : Forces 14 118 14 [1,8,12,0,7,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172257⟩, True.intro⟩, step172258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126270 : Forces 14 118 13 [1,8,12,0,7,11,6,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157449
  decide +kernel

theorem step126271 : Forces 14 118 13 [1,8,0,12,7,11,6,0,4,0,10,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd524a9483894184a0a34518828c2),(527,p 0x6cd524a9283894184a0a2c518828c2)] ?_
  decide +kernel

theorem step126272 : Forces 14 118 13 [1,8,0,0,7,11,6,12,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step126273 : Forces 14 118 13 [1,8,0,0,7,11,6,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step78271 : Forces 14 118 12 [1,8,0,0,7,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126270⟩, step126271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126272⟩, True.intro⟩, step126273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78272 : Forces 14 118 12 [1,8,0,0,7,0,6,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step78273 : Forces 14 118 12 [1,8,0,0,7,0,6,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40732 : Forces 14 118 11 [1,8,0,0,7,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step78268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78269⟩, step78270⟩, True.intro⟩, step78271⟩, True.intro⟩, step78272⟩, True.intro⟩, step78273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21775 : Forces 14 118 10 [1,8,0,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40727⟩, step40728⟩, True.intro⟩, step40729⟩, True.intro⟩, step40730⟩, True.intro⟩, step40731⟩, step40732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11722 : Forces 14 118 9 [1,8,0,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21775
  decide +kernel

theorem step21776 : Forces 14 118 10 [1,0,8,0,7,0,6,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78274 : Forces 14 118 12 [1,9,8,0,7,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step78275 : Forces 14 118 12 [1,9,8,11,7,0,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step78276 : Forces 14 118 12 [1,9,8,0,7,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step78277 : Forces 14 118 12 [1,9,8,0,7,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step78278 : Forces 14 118 12 [1,9,8,0,7,0,6,0,4,11,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x366ad435692e520e54931478c41852082902),(545,p 0x366ad435692a520e4c831478a41852082902),(364,p 0x366ad435692a520e4c731468a41842082102)] ?_
  decide +kernel

theorem step126274 : Forces 14 118 13 [1,9,8,0,7,0,6,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step126275 : Forces 14 118 13 [1,9,8,12,7,0,6,0,4,0,11,3,2] [] Required := by
  refine priced 9998 [(233,p 0x366a9254a41c99062873103186),(465,p 0x1b35492a520e4c83143988),(232,p 0x1b35492a4a0e4c83143988),(465,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step126276 : Forces 14 118 13 [1,9,8,0,7,12,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step126277 : Forces 14 118 13 [1,9,8,0,7,0,6,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126278 : Forces 14 118 13 [1,9,8,0,7,0,6,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78279 : Forces 14 118 12 [1,9,8,0,7,0,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126275⟩, True.intro⟩, step126276⟩, True.intro⟩, step126277⟩, True.intro⟩, step126278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40733 : Forces 14 118 11 [1,9,8,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78275⟩, True.intro⟩, step78276⟩, True.intro⟩, step78277⟩, True.intro⟩, step78278⟩, step78279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21777 : Forces 14 118 10 [1,9,8,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40733
  decide +kernel

theorem step21778 : Forces 14 118 10 [1,0,8,9,7,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21779 : Forces 14 118 10 [1,0,8,0,7,9,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21780 : Forces 14 118 10 [1,0,8,0,7,0,6,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21781 : Forces 14 118 10 [1,0,8,0,7,0,6,0,4,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21782 : Forces 14 118 10 [1,0,8,0,7,0,6,0,4,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x366a925ca41c992628f1883162882)] ?_
  decide +kernel

theorem step11723 : Forces 14 118 9 [1,0,8,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21777⟩, True.intro⟩, step21778⟩, True.intro⟩, step21779⟩, True.intro⟩, step21780⟩, True.intro⟩, step21781⟩, step21782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11724 : Forces 14 118 9 [1,0,0,8,7,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(112,p 0xdb66a925ca41c99262883107962882),(675,p 0xdb66a925ca41c99062873106962882),(112,p 0xdb66a9254a41c99062873106962882),(225,p 0x1b294a264a0e3c631448e1882),(449,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11725 : Forces 14 118 9 [1,0,0,0,7,8,6,0,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a925ca41c4a0c21051e6962882),(1,p 0x36a94a49321071638e1882)] ?_
  decide +kernel

theorem step11726 : Forces 14 118 9 [1,0,0,0,7,0,6,8,4,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step11727 : Forces 14 118 9 [1,0,0,0,7,0,6,0,4,8,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11728 : Forces 14 118 9 [1,0,0,0,7,0,6,0,4,0,8,3,2] [] Required := by
  refine priced 10000 [(909,p 0x6cd524b94839324c51e6962882),(909,p 0x38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step4933 : Forces 14 118 8 [1,0,0,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11722⟩, step11723⟩, step11724⟩, True.intro⟩, step11725⟩, True.intro⟩, step11726⟩, True.intro⟩, step11727⟩, step11728⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
