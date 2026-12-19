import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11270 : Forces 14 118 9 [1,0,0,6,0,0,4,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b9483934472906962882),(2,p 0x1b6ca524a9283913c62904922082),(2,p 0x1b294a26420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39416 : Forces 14 118 11 [1,8,0,6,0,0,4,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39417 : Forces 14 118 11 [1,8,10,6,0,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35492a520e4cf1ca40a51852882942),(666,p 0xdaa52924c941c79a2948),(667,p 0xdaa52924c841c79a2948),(667,p 0xa528318c)] ?_
  decide +kernel

theorem step39418 : Forces 14 118 11 [1,8,0,6,10,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 9998 [(227,p 0x6db35492a520e4c8314418834518828c2),(682,p 0x6db35492a520e4c831439882c518828c2),(227,p 0x6d92949264a0e44731431882c418820c2),(455,p 0xb5ac4210)] ?_
  decide +kernel

theorem step39419 : Forces 14 118 11 [1,8,0,6,0,10,4,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step75245 : Forces 14 118 12 [1,8,0,6,0,0,4,10,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step75246 : Forces 14 118 12 [1,8,11,6,0,0,4,10,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step75247 : Forces 14 118 12 [1,8,0,6,11,0,4,10,7,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step75248 : Forces 14 118 12 [1,8,0,6,0,11,4,10,7,0,0,3,2] [] Required := by
  refine priced 10000 [(952,p 0x1b6cb524529029472239482c418820c2),(318,p 0xdb6529229481e314824418820c2),(317,p 0x1b294a16294824318818c2),(159,p 0xd94a50529418c6)] ?_
  decide +kernel

theorem step75249 : Forces 14 118 12 [1,8,0,6,0,0,4,10,7,11,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step75250 : Forces 14 118 12 [1,8,0,6,0,0,4,10,7,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39420 : Forces 14 118 11 [1,8,0,6,0,0,4,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step75245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75246⟩, True.intro⟩, step75247⟩, step75248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75249⟩, step75250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39421 : Forces 14 118 11 [1,8,0,6,0,0,4,0,7,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step75251 : Forces 14 118 12 [1,8,0,6,0,0,4,0,7,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step75252 : Forces 14 118 12 [1,8,11,6,0,0,4,0,7,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c941c79e2948)] ?_
  decide +kernel

theorem step75253 : Forces 14 118 12 [1,8,0,6,11,0,4,0,7,0,10,3,2] [] Required := by
  refine priced 10001 [(440,p 0x1b35492a520e4c8314398834518828c2),(549,p 0x1b35492a520e4c831439882c518828c2),(110,p 0x52944c941c398c24318818c2),(220,p 0x990838731818c6)] ?_
  decide +kernel

theorem step75254 : Forces 14 118 12 [1,8,0,6,0,11,4,0,7,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step75255 : Forces 14 118 12 [1,8,0,6,0,0,4,11,7,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75256 : Forces 14 118 12 [1,8,0,6,0,0,4,0,7,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39422 : Forces 14 118 11 [1,8,0,6,0,0,4,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step75251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75252⟩, True.intro⟩, step75253⟩, step75254⟩, True.intro⟩, step75255⟩, True.intro⟩, step75256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21168 : Forces 14 118 10 [1,8,0,6,0,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step39416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39417⟩, True.intro⟩, step39418⟩, step39419⟩, True.intro⟩, step39420⟩, True.intro⟩, step39421⟩, step39422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11271 : Forces 14 118 9 [1,8,0,6,0,0,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21168
  decide +kernel

theorem step11272 : Forces 14 118 9 [1,0,8,6,0,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step11273 : Forces 14 118 9 [1,0,0,6,8,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 10002 [(886,p 0xdb66a925ca41c99062873106962882),(127,p 0xdaa52924c941c88e62873105922082),(253,p 0x356b10840631838a1082)] ?_
  decide +kernel

theorem step11274 : Forces 14 118 9 [1,0,0,6,0,8,4,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11275 : Forces 14 118 9 [1,0,0,6,0,0,4,8,7,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11276 : Forces 14 118 9 [1,0,0,6,0,0,4,0,7,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4b9483934472906962882),(1,p 0x6cd5a8a9283913c62904922082)] ?_
  decide +kernel

theorem step11277 : Forces 14 118 9 [1,0,0,6,0,0,4,0,7,0,8,3,2] [] Required := by
  refine priced 10000 [(544,p 0x6cd524a9483934472905962882),(340,p 0x6cd524a9283933c72905922082),(204,p 0x6cb52499283933c72905922082),(273,p 0xa528992838f2c529048e1882),(204,p 0x22420e34529438a1082)] ?_
  decide +kernel

theorem step4780 : Forces 14 118 8 [1,0,0,6,0,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11271⟩, step11272⟩, True.intro⟩, step11273⟩, step11274⟩, True.intro⟩, step11275⟩, True.intro⟩, step11276⟩, step11277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4781 : Forces 14 118 8 [1,0,0,6,0,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x1b356a36a9483934482905962882),(334,p 0x1b356a36a9483933c72905922082),(666,p 0x1b356a2aa9283913c62905922082)] ?_
  decide +kernel

theorem step4782 : Forces 14 118 8 [1,0,0,6,0,0,4,0,0,0,7,3,2] [] Required := by
  refine priced 10003 [(484,p 0xdb6a9283933c72905922082),(81,p 0xdb6a9283913c62905922082),(645,p 0xdae99283913c62905922082),(403,p 0xaa6990838f2c529048a1082),(242,p 0xaa6890838f2c529038a1082),(403,p 0xaa6890838d2c529038a1082),(81,p 0x26890838d2c529038a1082),(242,p 0x1321080a1082)] ?_
  decide +kernel

theorem step4783 : Forces 14 118 8 [1,0,0,0,6,0,4,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839320c51e6962882),(2,p 0x36daaa9283911cc51a4922082),(2,p 0x36aa6990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21169 : Forces 14 118 10 [1,7,0,0,6,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39423 : Forces 14 118 11 [1,7,9,0,6,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step39424 : Forces 14 118 11 [1,7,9,10,6,0,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step39425 : Forces 14 118 11 [1,7,9,0,6,10,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step75257 : Forces 14 118 12 [1,7,9,0,6,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step75258 : Forces 14 118 12 [1,7,9,11,6,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step75259 : Forces 14 118 12 [1,7,9,0,6,11,4,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step122823 : Forces 14 118 13 [1,7,9,0,6,0,4,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122824 : Forces 14 118 13 [1,7,9,12,6,0,4,10,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step122825 : Forces 14 118 13 [1,7,9,0,6,12,4,10,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step155562 : Forces 14 118 14 [1,7,9,0,6,0,4,10,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155563 : Forces 14 118 14 [1,7,9,13,6,0,4,10,11,12,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a85ad24483143988),(1,p 0x1b356a22398a)] ?_
  decide +kernel

theorem step155564 : Forces 14 118 14 [1,7,9,0,6,13,4,10,11,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155565 : Forces 14 118 14 [1,7,9,0,6,0,4,10,11,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122826 : Forces 14 118 13 [1,7,9,0,6,0,4,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step155562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155563⟩, True.intro⟩, step155564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122827 : Forces 14 118 13 [1,7,9,0,6,0,4,10,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75260 : Forces 14 118 12 [1,7,9,0,6,0,4,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step122823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122824⟩, True.intro⟩, step122825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122826⟩, step122827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122828 : Forces 14 118 13 [1,7,9,0,6,0,4,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122829 : Forces 14 118 13 [1,7,9,12,6,0,4,10,0,11,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step122830 : Forces 14 118 13 [1,7,9,0,6,12,4,10,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step155566 : Forces 14 118 14 [1,7,9,0,6,0,4,10,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155567 : Forces 14 118 14 [1,7,9,13,6,0,4,10,12,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step155568 : Forces 14 118 14 [1,7,9,0,6,13,4,10,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155569 : Forces 14 118 14 [1,7,9,0,6,0,4,10,12,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122831 : Forces 14 118 13 [1,7,9,0,6,0,4,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step155566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155567⟩, True.intro⟩, step155568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122832 : Forces 14 118 13 [1,7,9,0,6,0,4,10,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75261 : Forces 14 118 12 [1,7,9,0,6,0,4,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step122828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122829⟩, True.intro⟩, step122830⟩, True.intro⟩, True.intro⟩, step122831⟩, True.intro⟩, step122832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75262 : Forces 14 118 12 [1,7,9,0,6,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39426 : Forces 14 118 11 [1,7,9,0,6,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75258⟩, True.intro⟩, step75259⟩, True.intro⟩, True.intro⟩, step75260⟩, step75261⟩, step75262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75263 : Forces 14 118 12 [1,7,9,0,6,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75264 : Forces 14 118 12 [1,7,9,11,6,0,4,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step75265 : Forces 14 118 12 [1,7,9,0,6,11,4,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step122833 : Forces 14 118 13 [1,7,9,0,6,0,4,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122834 : Forces 14 118 13 [1,7,9,12,6,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step122835 : Forces 14 118 13 [1,7,9,0,6,12,4,11,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step155570 : Forces 14 118 14 [1,7,9,0,6,0,4,11,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155571 : Forces 14 118 14 [1,7,9,13,6,0,4,11,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step155572 : Forces 14 118 14 [1,7,9,0,6,13,4,11,10,12,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step155573 : Forces 14 118 14 [1,7,9,0,6,0,4,11,10,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122836 : Forces 14 118 13 [1,7,9,0,6,0,4,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step155570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155571⟩, True.intro⟩, step155572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122837 : Forces 14 118 13 [1,7,9,0,6,0,4,11,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75266 : Forces 14 118 12 [1,7,9,0,6,0,4,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step122833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122834⟩, True.intro⟩, step122835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122836⟩, step122837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122838 : Forces 14 118 13 [1,7,9,0,6,0,4,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122839 : Forces 14 118 13 [1,7,9,12,6,0,4,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step122840 : Forces 14 118 13 [1,7,9,0,6,12,4,0,10,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step122841 : Forces 14 118 13 [1,7,9,0,6,0,4,12,10,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122842 : Forces 14 118 13 [1,7,9,0,6,0,4,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75267 : Forces 14 118 12 [1,7,9,0,6,0,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step122838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122839⟩, True.intro⟩, step122840⟩, True.intro⟩, step122841⟩, True.intro⟩, True.intro⟩, step122842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75268 : Forces 14 118 12 [1,7,9,0,6,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39427 : Forces 14 118 11 [1,7,9,0,6,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75264⟩, True.intro⟩, step75265⟩, True.intro⟩, step75266⟩, True.intro⟩, step75267⟩, step75268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75269 : Forces 14 118 12 [1,7,9,0,6,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75270 : Forces 14 118 12 [1,7,9,11,6,0,4,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step75271 : Forces 14 118 12 [1,7,9,0,6,11,4,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step122843 : Forces 14 118 13 [1,7,9,0,6,0,4,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122844 : Forces 14 118 13 [1,7,9,12,6,0,4,11,0,10,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step122845 : Forces 14 118 13 [1,7,9,0,6,12,4,11,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step155574 : Forces 14 118 14 [1,7,9,0,6,0,4,11,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155575 : Forces 14 118 14 [1,7,9,13,6,0,4,11,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step155576 : Forces 14 118 14 [1,7,9,0,6,13,4,11,12,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step155577 : Forces 14 118 14 [1,7,9,0,6,0,4,11,12,10,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122846 : Forces 14 118 13 [1,7,9,0,6,0,4,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step155574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155575⟩, True.intro⟩, step155576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122847 : Forces 14 118 13 [1,7,9,0,6,0,4,11,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75272 : Forces 14 118 12 [1,7,9,0,6,0,4,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step122843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122844⟩, True.intro⟩, step122845⟩, True.intro⟩, True.intro⟩, step122846⟩, True.intro⟩, step122847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122848 : Forces 14 118 13 [1,7,9,0,6,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122849 : Forces 14 118 13 [1,7,9,12,6,0,4,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step122850 : Forces 14 118 13 [1,7,9,0,6,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step122851 : Forces 14 118 13 [1,7,9,0,6,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122852 : Forces 14 118 13 [1,7,9,0,6,0,4,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75273 : Forces 14 118 12 [1,7,9,0,6,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step122848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122849⟩, True.intro⟩, step122850⟩, True.intro⟩, step122851⟩, True.intro⟩, True.intro⟩, step122852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75274 : Forces 14 118 12 [1,7,9,0,6,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39428 : Forces 14 118 11 [1,7,9,0,6,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75270⟩, True.intro⟩, step75271⟩, True.intro⟩, step75272⟩, step75273⟩, True.intro⟩, step75274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39429 : Forces 14 118 11 [1,7,9,0,6,0,4,0,0,0,10,3,2] [] Required := by
  refine priced 16 [(2,p 0x36aa64a0e44731458a41842082102),(1,p 0xdaa992838f1cc5162106),(1,p 0xaa689083873182108)] ?_
  decide +kernel

theorem step21170 : Forces 14 118 10 [1,7,9,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39424⟩, True.intro⟩, step39425⟩, True.intro⟩, step39426⟩, step39427⟩, step39428⟩, step39429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21171 : Forces 14 118 10 [1,7,0,9,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(805,p 0xdb6daa520e4c831439882c518828c2),(115,p 0xdb6baa4a0e44831439882c518828c2),(229,p 0xdb6aa64a0e44831439882c418820c2),(115,p 0x1ab59344841c18c6),(230,p 0x2d6b264210)] ?_
  decide +kernel

theorem step21172 : Forces 14 118 10 [1,7,0,0,6,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(735,p 0xdb6daa520e250612828f34518828c2),(221,p 0xdb6aa64a0e210610828d24318818c2),(147,p 0x36baa990838b1c318818c2),(147,p 0x36baa890838b1c318818c2),(147,p 0x36aa6890838b1c318818c2),(147,p 0x36aa689083891c318818c2)] ?_
  decide +kernel

theorem step39430 : Forces 14 118 11 [1,7,0,0,6,0,4,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step75275 : Forces 14 118 12 [1,7,10,0,6,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step75276 : Forces 14 118 12 [1,7,10,11,6,0,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step75277 : Forces 14 118 12 [1,7,10,0,6,11,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step122853 : Forces 14 118 13 [1,7,10,0,6,0,4,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122854 : Forces 14 118 13 [1,7,10,12,6,0,4,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step122855 : Forces 14 118 13 [1,7,10,0,6,12,4,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step171213 : Forces 14 118 15 [1,7,10,0,6,0,4,9,11,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171214 : Forces 14 118 15 [1,7,10,14,6,0,4,9,11,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step171215 : Forces 14 118 15 [1,7,10,0,6,14,4,9,11,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step171216 : Forces 14 118 15 [1,7,10,0,6,0,4,9,11,12,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155578 : Forces 14 118 14 [1,7,10,0,6,0,4,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step171213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171214⟩, True.intro⟩, step171215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122856 : Forces 14 118 13 [1,7,10,0,6,0,4,9,11,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155578
  decide +kernel

theorem step122857 : Forces 14 118 13 [1,7,10,0,6,0,4,9,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75278 : Forces 14 118 12 [1,7,10,0,6,0,4,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step122853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122854⟩, True.intro⟩, step122855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122856⟩, step122857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122858 : Forces 14 118 13 [1,7,10,0,6,0,4,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122859 : Forces 14 118 13 [1,7,10,12,6,0,4,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step122860 : Forces 14 118 13 [1,7,10,0,6,12,4,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step171217 : Forces 14 118 15 [1,7,10,0,6,0,4,9,12,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171218 : Forces 14 118 15 [1,7,10,14,6,0,4,9,12,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step171219 : Forces 14 118 15 [1,7,10,0,6,14,4,9,12,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step171220 : Forces 14 118 15 [1,7,10,0,6,0,4,9,12,11,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155579 : Forces 14 118 14 [1,7,10,0,6,0,4,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step171217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171218⟩, True.intro⟩, step171219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122861 : Forces 14 118 13 [1,7,10,0,6,0,4,9,12,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155579
  decide +kernel

theorem step122862 : Forces 14 118 13 [1,7,10,0,6,0,4,9,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75279 : Forces 14 118 12 [1,7,10,0,6,0,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step122858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122859⟩, True.intro⟩, step122860⟩, True.intro⟩, True.intro⟩, step122861⟩, True.intro⟩, step122862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75280 : Forces 14 118 12 [1,7,10,0,6,0,4,9,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step39431 : Forces 14 118 11 [1,7,10,0,6,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75276⟩, True.intro⟩, step75277⟩, True.intro⟩, True.intro⟩, step75278⟩, step75279⟩, step75280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39432 : Forces 14 118 11 [1,7,0,10,6,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x6db64a4a0524e4c831439882c518828c2),(526,p 0x36a92948631818c6)] ?_
  decide +kernel

theorem step39433 : Forces 14 118 11 [1,7,0,0,6,10,4,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step75281 : Forces 14 118 12 [1,7,0,0,6,0,4,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step75282 : Forces 14 118 12 [1,7,11,0,6,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step122863 : Forces 14 118 13 [1,7,0,11,6,0,4,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step122864 : Forces 14 118 13 [1,7,12,11,6,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step122865 : Forces 14 118 13 [1,7,0,11,6,12,4,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step122866 : Forces 14 118 13 [1,7,0,11,6,0,4,9,10,12,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step122867 : Forces 14 118 13 [1,7,0,11,6,0,4,9,10,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75283 : Forces 14 118 12 [1,7,0,11,6,0,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step122863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122864⟩, True.intro⟩, True.intro⟩, step122865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122866⟩, step122867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75284 : Forces 14 118 12 [1,7,0,0,6,11,4,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step75285 : Forces 14 118 12 [1,7,0,0,6,0,4,9,10,11,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x366ad435691ab40b59ca92628f2c518828c2),(3,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(3,p 0xd9ab50d5a4990628f2c518828c2)] ?_
  decide +kernel

theorem step122868 : Forces 14 118 13 [1,7,0,0,6,0,4,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step122869 : Forces 14 118 13 [1,7,12,0,6,0,4,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step179586 : Forces 14 118 16 [1,7,0,12,6,0,4,9,10,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179587 : Forces 14 118 16 [1,7,15,12,6,0,4,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step179588 : Forces 14 118 16 [1,7,0,12,6,15,4,9,10,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179589 : Forces 14 118 16 [1,7,0,12,6,0,4,9,10,15,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step171221 : Forces 14 118 15 [1,7,0,12,6,0,4,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step179586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179587⟩, True.intro⟩, True.intro⟩, step179588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155580 : Forces 14 118 14 [1,7,0,12,6,0,4,9,10,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171221
  decide +kernel

theorem step122870 : Forces 14 118 13 [1,7,0,12,6,0,4,9,10,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step155580
  decide +kernel

theorem step122871 : Forces 14 118 13 [1,7,0,0,6,12,4,9,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step122872 : Forces 14 118 13 [1,7,0,0,6,0,4,9,10,12,11,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step75286 : Forces 14 118 12 [1,7,0,0,6,0,4,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step122868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122869⟩, step122870⟩, True.intro⟩, step122871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39434 : Forces 14 118 11 [1,7,0,0,6,0,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75282⟩, step75283⟩, True.intro⟩, step75284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75285⟩, step75286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75287 : Forces 14 118 12 [1,7,0,0,6,0,4,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122873 : Forces 14 118 13 [1,7,11,0,6,0,4,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122874 : Forces 14 118 13 [1,7,11,12,6,0,4,9,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122875 : Forces 14 118 13 [1,7,11,0,6,12,4,9,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step171222 : Forces 14 118 15 [1,7,11,0,6,0,4,9,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171223 : Forces 14 118 15 [1,7,11,14,6,0,4,9,12,10,0,3,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step171224 : Forces 14 118 15 [1,7,11,0,6,14,4,9,12,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step171225 : Forces 14 118 15 [1,7,11,0,6,0,4,9,12,10,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step155581 : Forces 14 118 14 [1,7,11,0,6,0,4,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step171222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171223⟩, True.intro⟩, step171224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122876 : Forces 14 118 13 [1,7,11,0,6,0,4,9,12,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155581
  decide +kernel

theorem step122877 : Forces 14 118 13 [1,7,11,0,6,0,4,9,0,10,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x54a4a04a4e44731458a41842082102),(1,p 0x15252812938f1cc5162106)] ?_
  decide +kernel

theorem step75288 : Forces 14 118 12 [1,7,11,0,6,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step122873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122874⟩, True.intro⟩, step122875⟩, True.intro⟩, True.intro⟩, step122876⟩, True.intro⟩, step122877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75289 : Forces 14 118 12 [1,7,0,11,6,0,4,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46ca4a0524e4c831441882c518828c2),(577,p 0x366ad46ca4a0524e44831439882c518828c2),(192,p 0x366ad454a4a04a4e44831439882c418820c2)] ?_
  decide +kernel

theorem step75290 : Forces 14 118 12 [1,7,0,0,6,11,4,9,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930f2c418820c2),(278,p 0x1b356a2a5250292712930d24418820c2),(556,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step75291 : Forces 14 118 12 [1,7,0,0,6,0,4,9,11,10,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x366ad435691ab40b59ca92628f2c518828c2),(3,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(3,p 0xd9ab50d5a4990628f2c518828c2)] ?_
  decide +kernel

theorem step75292 : Forces 14 118 12 [1,7,0,0,6,0,4,9,0,10,11,3,2] [] Required := by
  refine priced 13 [(1,p 0xd94940a49c890628f2c518828c2),(1,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step39435 : Forces 14 118 11 [1,7,0,0,6,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75288⟩, step75289⟩, True.intro⟩, step75290⟩, True.intro⟩, True.intro⟩, step75291⟩, True.intro⟩, step75292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39436 : Forces 14 118 11 [1,7,0,0,6,0,4,9,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21173 : Forces 14 118 10 [1,7,0,0,6,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39431⟩, step39432⟩, True.intro⟩, step39433⟩, True.intro⟩, True.intro⟩, step39434⟩, step39435⟩, step39436⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
