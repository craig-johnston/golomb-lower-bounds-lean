import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11655 : Forces 14 118 9 [1,0,7,0,6,0,0,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f1883162882),(2,p 0x1b6ca524aa688e628d1083122082),(2,p 0x1b294a2689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40582 : Forces 14 118 11 [1,8,7,0,6,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step40583 : Forces 14 118 11 [1,8,7,10,6,0,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step40584 : Forces 14 118 11 [1,8,7,0,6,10,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step77966 : Forces 14 118 12 [1,8,7,0,6,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77967 : Forces 14 118 12 [1,8,7,11,6,0,10,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step77968 : Forces 14 118 12 [1,8,7,0,6,11,10,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step77969 : Forces 14 118 12 [1,8,7,0,6,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77970 : Forces 14 118 12 [1,8,7,0,6,0,10,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77971 : Forces 14 118 12 [1,8,7,0,6,0,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40585 : Forces 14 118 11 [1,8,7,0,6,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77967⟩, True.intro⟩, step77968⟩, True.intro⟩, step77969⟩, True.intro⟩, step77970⟩, step77971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40586 : Forces 14 118 11 [1,8,7,0,6,0,0,10,4,0,0,3,2] [] Required := by
  refine priced 10003 [(333,p 0x6db35491aa4154c931478c41862083102),(334,p 0x6db35491aa4154c931478c41852082902),(666,p 0xdaa52924cf18c5162106)] ?_
  decide +kernel

theorem step40587 : Forces 14 118 11 [1,8,7,0,6,0,0,0,4,10,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x6cd5a86ad26d54c931478c41852082902),(637,p 0x6cd5a86ad25d54c831478c41852082902),(63,p 0x1b356a1ab4954cf1cc5162106)] ?_
  decide +kernel

theorem step40588 : Forces 14 118 11 [1,8,7,0,6,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21716 : Forces 14 118 10 [1,8,7,0,6,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40583⟩, True.intro⟩, step40584⟩, step40585⟩, step40586⟩, True.intro⟩, step40587⟩, step40588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11656 : Forces 14 118 9 [1,8,7,0,6,0,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21716
  decide +kernel

theorem step11657 : Forces 14 118 9 [1,0,7,8,6,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398818c3162882),(2,p 0x6db29492a9a2398a18c4122082),(2,p 0xd94a51344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11658 : Forces 14 118 9 [1,0,7,0,6,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step21717 : Forces 14 118 10 [1,0,7,0,6,0,8,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step77972 : Forces 14 118 12 [1,9,7,0,6,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77973 : Forces 14 118 12 [1,9,7,11,6,0,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step77974 : Forces 14 118 12 [1,9,7,0,6,11,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step77975 : Forces 14 118 12 [1,9,7,0,6,0,8,11,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48d520528e4c931478c41852082902),(357,p 0x36d9aa48b520528e4c931478c41852082902),(715,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step77976 : Forces 14 118 12 [1,9,7,0,6,0,8,0,4,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x366ad4356932520e4c931478c41852082902),(1,p 0x366ad435692a520e4c731468a41852082902)] ?_
  decide +kernel

theorem step77977 : Forces 14 118 12 [1,9,7,0,6,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40589 : Forces 14 118 11 [1,9,7,0,6,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77973⟩, True.intro⟩, step77974⟩, True.intro⟩, step77975⟩, True.intro⟩, step77976⟩, step77977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21718 : Forces 14 118 10 [1,9,7,0,6,0,8,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40589
  decide +kernel

theorem step21719 : Forces 14 118 10 [1,0,7,9,6,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21720 : Forces 14 118 10 [1,0,7,0,6,9,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21721 : Forces 14 118 10 [1,0,7,0,6,0,8,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21722 : Forces 14 118 10 [1,0,7,0,6,0,8,0,4,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21723 : Forces 14 118 10 [1,0,7,0,6,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x366a925ca41c992628f1883162882)] ?_
  decide +kernel

theorem step11659 : Forces 14 118 9 [1,0,7,0,6,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21718⟩, True.intro⟩, step21719⟩, True.intro⟩, step21720⟩, True.intro⟩, step21721⟩, True.intro⟩, step21722⟩, step21723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11660 : Forces 14 118 9 [1,0,7,0,6,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(203,p 0xdb66a9235482aa9262911c831a3082),(67,p 0xdb66a9235482a992629118831a3082),(406,p 0xdb66a9231482a992628d1883162882),(540,p 0x6d529492668c628b10830e1882),(338,p 0x64a52889a318a10840e1882)] ?_
  decide +kernel

theorem step11661 : Forces 14 118 9 [1,0,7,0,6,0,0,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step11662 : Forces 14 118 9 [1,0,7,0,6,0,0,0,4,0,8,3,2] [] Required := by
  refine priced 10004 [(610,p 0x6cd524baa992628f1883162882),(366,p 0x6cd524aa688e628d1483162882),(1097,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step4913 : Forces 14 118 8 [1,0,7,0,6,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11656⟩, True.intro⟩, step11657⟩, True.intro⟩, step11658⟩, step11659⟩, step11660⟩, True.intro⟩, step11661⟩, step11662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4914 : Forces 14 118 8 [1,0,0,7,6,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(11,p 0x1b6cd524daa992628931079a3082),(723,p 0x1b6cd524baa99062873106962882),(234,p 0x1b6cc524aa699062873105962882),(33,p 0x6ca5289a678c62863105922082),(67,p 0xd5ac9a268c628631048a1082),(89,p 0x1ab59344631838a1082),(67,p 0x1ab5933c631838a1082)] ?_
  decide +kernel

theorem step4915 : Forces 14 118 8 [1,0,0,0,6,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x1b6cd524daa49cc24e51e69a3082),(208,p 0x1b6cd524aa649cc24e51e6962882),(208,p 0x1b6cd524aa649cc24e51e6922082),(417,p 0x1b54a52499e39cc1ce51238e1882)] ?_
  decide +kernel

theorem step11663 : Forces 14 118 9 [1,0,0,0,6,0,7,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839320c51e6962882),(2,p 0x1b6ca524a9283911cc51a4922082),(2,p 0x6ca528990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40590 : Forces 14 118 11 [1,8,0,0,6,0,7,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step77978 : Forces 14 118 12 [1,8,10,0,6,0,7,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77979 : Forces 14 118 12 [1,8,10,11,6,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step77980 : Forces 14 118 12 [1,8,10,0,6,11,7,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step77981 : Forces 14 118 12 [1,8,10,0,6,0,7,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step77982 : Forces 14 118 12 [1,8,10,0,6,0,7,0,4,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x366ad4356932520e4c931478c41852082902),(1,p 0x366ad435692a520e4c731468a41852082902)] ?_
  decide +kernel

theorem step125990 : Forces 14 118 13 [1,8,10,0,6,0,7,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step125991 : Forces 14 118 13 [1,8,10,12,6,0,7,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step125992 : Forces 14 118 13 [1,8,10,0,6,12,7,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step125993 : Forces 14 118 13 [1,8,10,0,6,0,7,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125994 : Forces 14 118 13 [1,8,10,0,6,0,7,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77983 : Forces 14 118 12 [1,8,10,0,6,0,7,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125991⟩, True.intro⟩, step125992⟩, True.intro⟩, step125993⟩, True.intro⟩, step125994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40591 : Forces 14 118 11 [1,8,10,0,6,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77979⟩, True.intro⟩, step77980⟩, True.intro⟩, step77981⟩, True.intro⟩, step77982⟩, step77983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40592 : Forces 14 118 11 [1,8,0,10,6,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35492a520e4c9314398834518828c2),(1,p 0x6db35492a520e4c831439882c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step40593 : Forces 14 118 11 [1,8,0,0,6,10,7,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(758,p 0x6db35492a520e250612828f34518828c2),(151,p 0x6db35492a520e250612828f2c418820c2),(455,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step40594 : Forces 14 118 11 [1,8,0,0,6,0,7,10,4,0,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x6db35491aa40a51c992628f34518828c2),(357,p 0x6db354916a40a51c992628f34518828c2),(715,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step40595 : Forces 14 118 11 [1,8,0,0,6,0,7,0,4,10,0,3,2] [] Required := by
  refine priced 9997 [(120,p 0x6cd5a86ad264a41ca92628f34518828c2),(482,p 0x6cd5a86ad254a41c990628f2c518828c2),(241,p 0x6cd5a86ad254a41c990628d2c518828c2),(241,p 0x6cd5a86ad254a41c98e628d2c418820c2),(603,p 0x631818c6)] ?_
  decide +kernel

theorem step77984 : Forces 14 118 12 [1,8,0,0,6,0,7,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step125995 : Forces 14 118 13 [1,8,11,0,6,0,7,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step125996 : Forces 14 118 13 [1,8,11,12,6,0,7,0,4,0,10,3,2] [] Required := by
  refine priced 9998 [(233,p 0x366a9254a41c99062873103186),(465,p 0x1b35492a520e4c83143988),(232,p 0x1b35492a4a0e4c83143988),(465,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step125997 : Forces 14 118 13 [1,8,11,0,6,12,7,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step125998 : Forces 14 118 13 [1,8,11,0,6,0,7,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step125999 : Forces 14 118 13 [1,8,11,0,6,0,7,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step77985 : Forces 14 118 12 [1,8,11,0,6,0,7,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125996⟩, True.intro⟩, step125997⟩, True.intro⟩, step125998⟩, True.intro⟩, step125999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77986 : Forces 14 118 12 [1,8,0,11,6,0,7,0,4,0,10,3,2] [] Required := by
  refine priced 5001 [(119,p 0x1b354932520e4c9314398834518828c2),(357,p 0x1b35492a4a0e4c831439882c518828c2),(40,p 0x1b35492a4a0e44731431882c518828c2),(238,p 0x12840631818c6)] ?_
  decide +kernel

theorem step77987 : Forces 14 118 12 [1,8,0,0,6,11,7,0,4,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492e520e250612828f34518828c2)] ?_
  decide +kernel

theorem step77988 : Forces 14 118 12 [1,8,0,0,6,0,7,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77989 : Forces 14 118 12 [1,8,0,0,6,0,7,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40596 : Forces 14 118 11 [1,8,0,0,6,0,7,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77985⟩, step77986⟩, True.intro⟩, step77987⟩, True.intro⟩, step77988⟩, True.intro⟩, step77989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21724 : Forces 14 118 10 [1,8,0,0,6,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40591⟩, step40592⟩, True.intro⟩, step40593⟩, True.intro⟩, step40594⟩, True.intro⟩, step40595⟩, step40596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11664 : Forces 14 118 9 [1,8,0,0,6,0,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21724
  decide +kernel

theorem step11665 : Forces 14 118 9 [1,0,8,0,6,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xdb66a925ca41c992628f1883162882),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11666 : Forces 14 118 9 [1,0,0,8,6,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(112,p 0xdb66a925ca41c99262883107962882),(675,p 0xdb66a925ca41c99062873106962882),(112,p 0xdb66a9254a41c99062873106962882),(225,p 0x1b294a264a0e3c631448e1882),(449,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11667 : Forces 14 118 9 [1,0,0,0,6,8,7,0,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a925ca41c4a0c21051e6962882),(1,p 0x36a94a49321071638e1882)] ?_
  decide +kernel

theorem step11668 : Forces 14 118 9 [1,0,0,0,6,0,7,8,4,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step11669 : Forces 14 118 9 [1,0,0,0,6,0,7,0,4,8,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11670 : Forces 14 118 9 [1,0,0,0,6,0,7,0,4,0,8,3,2] [] Required := by
  refine priced 10000 [(909,p 0x6cd524b94839324c51e6962882),(909,p 0x38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step4916 : Forces 14 118 8 [1,0,0,0,6,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11664⟩, step11665⟩, step11666⟩, True.intro⟩, step11667⟩, True.intro⟩, step11668⟩, True.intro⟩, step11669⟩, step11670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4917 : Forces 14 118 8 [1,0,0,0,6,0,0,7,4,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x1b6cd5246a9055324c52269a3082),(371,p 0x1b6cd5246a9055324c51e6962882),(370,p 0x36529444d18c51638e1882),(741,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4918 : Forces 14 118 8 [1,0,0,0,6,0,0,0,4,7,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x1b356a1ab49b55524c51e6962882),(658,p 0x1b356a1ab49755320c51e6962882),(64,p 0x1b356a1ab49755320c51a6962882),(191,p 0x1b356a1ab49555320c51a5922082),(42,p 0x1b356a16b49544f1cc51638e1882),(191,p 0xf34631438a1082)] ?_
  decide +kernel

theorem step4919 : Forces 14 118 8 [1,0,0,0,6,0,0,0,4,0,7,3,2] [] Required := by
  refine priced 10001 [(227,p 0xd9aa49b55324c51e6962882),(228,p 0xd9aa49955324c51e6962882),(227,p 0xd9aa4974d320c51e6962882),(227,p 0xd9aa4954d11cc51a5922082),(909,p 0x44f18c61238a1082),(455,p 0x3c631838a1082),(227,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4920 : Forces 14 118 8 [1,0,0,0,0,6,0,0,4,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49754939889e6962882),(2,p 0x36d94a4954c839879a4922082),(2,p 0xd94a51344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21725 : Forces 14 118 10 [1,7,0,0,0,6,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step40597 : Forces 14 118 11 [1,7,9,0,0,6,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step77990 : Forces 14 118 12 [1,7,9,10,0,6,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step77991 : Forces 14 118 12 [1,7,9,10,11,6,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step77992 : Forces 14 118 12 [1,7,9,10,0,6,11,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step126000 : Forces 14 118 13 [1,7,9,10,0,6,0,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step126001 : Forces 14 118 13 [1,7,9,10,12,6,0,11,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step126002 : Forces 14 118 13 [1,7,9,10,0,6,12,11,4,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step126003 : Forces 14 118 13 [1,7,9,10,0,6,0,11,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126004 : Forces 14 118 13 [1,7,9,10,0,6,0,11,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77993 : Forces 14 118 12 [1,7,9,10,0,6,0,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126001⟩, True.intro⟩, step126002⟩, True.intro⟩, True.intro⟩, step126003⟩, step126004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77994 : Forces 14 118 12 [1,7,9,10,0,6,0,0,4,11,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad435692ea9473111ca40c51862883142),(527,p 0xd9ab50d5a4aaa49cc3c62902946)] ?_
  decide +kernel

theorem step77995 : Forces 14 118 12 [1,7,9,10,0,6,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40598 : Forces 14 118 11 [1,7,9,10,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77991⟩, True.intro⟩, step77992⟩, step77993⟩, True.intro⟩, step77994⟩, step77995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40599 : Forces 14 118 11 [1,7,9,0,10,6,0,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step40600 : Forces 14 118 11 [1,7,9,0,0,6,10,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step77996 : Forces 14 118 12 [1,7,9,0,0,6,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step126005 : Forces 14 118 13 [1,7,9,11,0,6,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step126006 : Forces 14 118 13 [1,7,9,11,12,6,0,10,4,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa48b520a92730939439c8),(257,p 0x6d529492639cc),(512,p 0x1b54a52439ce)] ?_
  decide +kernel

theorem step126007 : Forces 14 118 13 [1,7,9,11,0,6,12,10,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step126008 : Forces 14 118 13 [1,7,9,11,0,6,0,10,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126009 : Forces 14 118 13 [1,7,9,11,0,6,0,10,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77997 : Forces 14 118 12 [1,7,9,11,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126006⟩, True.intro⟩, step126007⟩, True.intro⟩, True.intro⟩, step126008⟩, step126009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77998 : Forces 14 118 12 [1,7,9,0,11,6,0,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step77999 : Forces 14 118 12 [1,7,9,0,0,6,11,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step78000 : Forces 14 118 12 [1,7,9,0,0,6,0,10,4,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e62678c41852082902)] ?_
  decide +kernel

theorem step78001 : Forces 14 118 12 [1,7,9,0,0,6,0,10,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40601 : Forces 14 118 11 [1,7,9,0,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77997⟩, step77998⟩, True.intro⟩, step77999⟩, True.intro⟩, True.intro⟩, step78000⟩, step78001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40602 : Forces 14 118 11 [1,7,9,0,0,6,0,0,4,10,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x6cd5a86ad26d528e62678c41862083102),(1,p 0x6cd5a86ad25d528e62678c41862083102),(2,p 0x6cd5a86ad255324e61e68a41842082102)] ?_
  decide +kernel

theorem step40603 : Forces 14 118 11 [1,7,9,0,0,6,0,0,4,0,10,3,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9255324e61e68a41842082102),(1177,p 0xa94a4933c73986962106),(588,p 0xa94a4933c73986922106),(588,p 0x52944cf1ce61a2108),(588,p 0x52944cf1ce6162108)] ?_
  decide +kernel

theorem step21726 : Forces 14 118 10 [1,7,9,0,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40598⟩, step40599⟩, True.intro⟩, step40600⟩, step40601⟩, True.intro⟩, step40602⟩, step40603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40604 : Forces 14 118 11 [1,7,0,9,0,6,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step78002 : Forces 14 118 12 [1,7,10,9,0,6,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step78003 : Forces 14 118 12 [1,7,10,9,11,6,0,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step78004 : Forces 14 118 12 [1,7,10,9,0,6,11,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step126010 : Forces 14 118 13 [1,7,10,9,0,6,0,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step126011 : Forces 14 118 13 [1,7,10,9,12,6,0,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step126012 : Forces 14 118 13 [1,7,10,9,0,6,12,11,4,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step126013 : Forces 14 118 13 [1,7,10,9,0,6,0,11,4,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step126014 : Forces 14 118 13 [1,7,10,9,0,6,0,11,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78005 : Forces 14 118 12 [1,7,10,9,0,6,0,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126011⟩, True.intro⟩, step126012⟩, True.intro⟩, True.intro⟩, step126013⟩, step126014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78006 : Forces 14 118 12 [1,7,10,9,0,6,0,0,4,11,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad435692ea9473111ca40c51862883142),(527,p 0xd9ab50d5a4aaa49cc3c62902946)] ?_
  decide +kernel

theorem step78007 : Forces 14 118 12 [1,7,10,9,0,6,0,0,4,0,11,3,2] [] Required := by
  refine priced 10001 [(270,p 0x1b35492a992730f1ca40c51852882942),(541,p 0x6cd524aa649cc3c62902946),(1351,p 0x2a52924d11ce61a2948)] ?_
  decide +kernel

theorem step40605 : Forces 14 118 11 [1,7,10,9,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78003⟩, True.intro⟩, step78004⟩, step78005⟩, True.intro⟩, step78006⟩, step78007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40606 : Forces 14 118 11 [1,7,0,9,10,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db354936a92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step78008 : Forces 14 118 12 [1,7,0,9,0,6,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step126015 : Forces 14 118 13 [1,7,11,9,0,6,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126016 : Forces 14 118 13 [1,7,11,9,12,6,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step126017 : Forces 14 118 13 [1,7,11,9,0,6,10,12,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step126018 : Forces 14 118 13 [1,7,11,9,0,6,10,0,4,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step157346 : Forces 14 118 14 [1,7,11,9,0,6,10,0,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step157347 : Forces 14 118 14 [1,7,11,9,13,6,10,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step157348 : Forces 14 118 14 [1,7,11,9,0,6,10,13,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step157349 : Forces 14 118 14 [1,7,11,9,0,6,10,0,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step126019 : Forces 14 118 13 [1,7,11,9,0,6,10,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157347⟩, True.intro⟩, True.intro⟩, step157348⟩, True.intro⟩, step157349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78009 : Forces 14 118 12 [1,7,11,9,0,6,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126016⟩, True.intro⟩, True.intro⟩, step126017⟩, True.intro⟩, step126018⟩, step126019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78010 : Forces 14 118 12 [1,7,0,9,11,6,10,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step126020 : Forces 14 118 13 [1,7,0,9,0,6,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step126021 : Forces 14 118 13 [1,7,12,9,0,6,10,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126022 : Forces 14 118 13 [1,7,0,9,12,6,10,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126023 : Forces 14 118 13 [1,7,0,9,0,6,10,11,4,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step126024 : Forces 14 118 13 [1,7,0,9,0,6,10,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step78011 : Forces 14 118 12 [1,7,0,9,0,6,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126021⟩, True.intro⟩, step126022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126023⟩, step126024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78012 : Forces 14 118 12 [1,7,0,9,0,6,10,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78013 : Forces 14 118 12 [1,7,0,9,0,6,10,0,4,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step40607 : Forces 14 118 11 [1,7,0,9,0,6,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78009⟩, True.intro⟩, step78010⟩, True.intro⟩, True.intro⟩, step78011⟩, True.intro⟩, step78012⟩, step78013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78014 : Forces 14 118 12 [1,7,0,9,0,6,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step126025 : Forces 14 118 13 [1,7,11,9,0,6,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step126026 : Forces 14 118 13 [1,7,11,9,12,6,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126027 : Forces 14 118 13 [1,7,11,9,0,6,12,10,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step126028 : Forces 14 118 13 [1,7,11,9,0,6,0,10,4,12,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(1,p 0xd98b51320e61a2948)] ?_
  decide +kernel

theorem step157350 : Forces 14 118 14 [1,7,11,9,0,6,0,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step157351 : Forces 14 118 14 [1,7,11,9,13,6,0,10,4,0,12,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step157352 : Forces 14 118 14 [1,7,11,9,0,6,13,10,4,0,12,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step157353 : Forces 14 118 14 [1,7,11,9,0,6,0,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step126029 : Forces 14 118 13 [1,7,11,9,0,6,0,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157351⟩, True.intro⟩, step157352⟩, True.intro⟩, True.intro⟩, step157353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78015 : Forces 14 118 12 [1,7,11,9,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126026⟩, True.intro⟩, step126027⟩, True.intro⟩, True.intro⟩, step126028⟩, step126029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78016 : Forces 14 118 12 [1,7,0,9,11,6,0,10,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step126030 : Forces 14 118 13 [1,7,0,9,0,6,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step126031 : Forces 14 118 13 [1,7,12,9,0,6,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126032 : Forces 14 118 13 [1,7,0,9,12,6,11,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126033 : Forces 14 118 13 [1,7,0,9,0,6,11,10,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step126034 : Forces 14 118 13 [1,7,0,9,0,6,11,10,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78017 : Forces 14 118 12 [1,7,0,9,0,6,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126031⟩, True.intro⟩, step126032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126033⟩, step126034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78018 : Forces 14 118 12 [1,7,0,9,0,6,0,10,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step78019 : Forces 14 118 12 [1,7,0,9,0,6,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40608 : Forces 14 118 11 [1,7,0,9,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78015⟩, True.intro⟩, step78016⟩, True.intro⟩, step78017⟩, True.intro⟩, True.intro⟩, step78018⟩, step78019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40609 : Forces 14 118 11 [1,7,0,9,0,6,0,0,4,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step78020 : Forces 14 118 12 [1,7,0,9,0,6,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step78021 : Forces 14 118 12 [1,7,11,9,0,6,0,0,4,0,10,3,2] [] Required := by
  refine priced 10004 [(313,p 0x1b35492a992730f1ca40c51852882942),(625,p 0x6cd524aa649cc3c62902946),(1562,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step126035 : Forces 14 118 13 [1,7,0,9,11,6,0,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step126036 : Forces 14 118 13 [1,7,12,9,11,6,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step172193 : Forces 14 118 15 [1,7,0,9,11,6,12,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172194 : Forces 14 118 15 [1,7,14,9,11,6,12,0,4,0,10,3,2] [] Required := by
  refine priced 9999 [(769,p 0x6cd524a928389418420a),(769,p 0x15294926420e),(770,p 0x54a5244a10)] ?_
  decide +kernel

theorem step172195 : Forces 14 118 15 [1,7,0,9,11,6,12,14,4,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step172196 : Forces 14 118 15 [1,7,0,9,11,6,12,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step157354 : Forces 14 118 14 [1,7,0,9,11,6,12,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172195⟩, True.intro⟩, step172196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126037 : Forces 14 118 13 [1,7,0,9,11,6,12,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157354
  decide +kernel

theorem step126038 : Forces 14 118 13 [1,7,0,9,11,6,0,12,4,0,10,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730939439c834618830c2),(384,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step126039 : Forces 14 118 13 [1,7,0,9,11,6,0,0,4,12,10,3,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step78022 : Forces 14 118 12 [1,7,0,9,11,6,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126037⟩, step126038⟩, True.intro⟩, step126039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126040 : Forces 14 118 13 [1,7,0,9,0,6,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step172197 : Forces 14 118 15 [1,7,12,9,0,6,11,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step172198 : Forces 14 118 15 [1,7,12,9,14,6,11,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step172199 : Forces 14 118 15 [1,7,12,9,0,6,11,14,4,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step172200 : Forces 14 118 15 [1,7,12,9,0,6,11,0,4,14,10,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step157355 : Forces 14 118 14 [1,7,12,9,0,6,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172198⟩, True.intro⟩, True.intro⟩, step172199⟩, True.intro⟩, step172200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126041 : Forces 14 118 13 [1,7,12,9,0,6,11,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157355
  decide +kernel

theorem step172201 : Forces 14 118 15 [1,7,0,9,12,6,11,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172202 : Forces 14 118 15 [1,7,14,9,12,6,11,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step172203 : Forces 14 118 15 [1,7,0,9,12,6,11,14,4,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172204 : Forces 14 118 15 [1,7,0,9,12,6,11,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step157356 : Forces 14 118 14 [1,7,0,9,12,6,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172203⟩, True.intro⟩, step172204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126042 : Forces 14 118 13 [1,7,0,9,12,6,11,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157356
  decide +kernel

theorem step126043 : Forces 14 118 13 [1,7,0,9,0,6,11,12,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9229481e39482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step126044 : Forces 14 118 13 [1,7,0,9,0,6,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78023 : Forces 14 118 12 [1,7,0,9,0,6,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126041⟩, True.intro⟩, step126042⟩, True.intro⟩, True.intro⟩, step126043⟩, True.intro⟩, step126044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78024 : Forces 14 118 12 [1,7,0,9,0,6,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step78025 : Forces 14 118 12 [1,7,0,9,0,6,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40610 : Forces 14 118 11 [1,7,0,9,0,6,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step78020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78021⟩, True.intro⟩, step78022⟩, True.intro⟩, step78023⟩, step78024⟩, True.intro⟩, step78025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21727 : Forces 14 118 10 [1,7,0,9,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40605⟩, True.intro⟩, step40606⟩, True.intro⟩, step40607⟩, step40608⟩, True.intro⟩, step40609⟩, step40610⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
