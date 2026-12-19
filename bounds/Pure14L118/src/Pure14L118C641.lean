import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9537 : Forces 14 118 9 [1,0,5,0,7,0,3,0,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35225 : Forces 14 118 11 [1,8,5,0,7,0,3,0,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step35226 : Forces 14 118 11 [1,8,5,10,7,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step35227 : Forces 14 118 11 [1,8,5,0,7,10,3,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step35228 : Forces 14 118 11 [1,8,5,0,7,0,3,10,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step67017 : Forces 14 118 12 [1,8,5,0,7,0,3,0,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step67018 : Forces 14 118 12 [1,8,5,11,7,0,3,0,10,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step67019 : Forces 14 118 12 [1,8,5,0,7,11,3,0,10,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step67020 : Forces 14 118 12 [1,8,5,0,7,0,3,11,10,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step113633 : Forces 14 118 13 [1,8,5,0,7,0,3,0,10,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113634 : Forces 14 118 13 [1,8,5,12,7,0,3,0,10,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step113635 : Forces 14 118 13 [1,8,5,0,7,12,3,0,10,11,0,4,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab495290712830841478e41852082902),(1111,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step113636 : Forces 14 118 13 [1,8,5,0,7,0,3,12,10,11,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step113637 : Forces 14 118 13 [1,8,5,0,7,0,3,0,10,11,12,4,2] [] Required := by
  refine priced 13 [(1,p 0x2a520e4c831478a41852082902),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step67021 : Forces 14 118 12 [1,8,5,0,7,0,3,0,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step113633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113634⟩, True.intro⟩, step113635⟩, True.intro⟩, step113636⟩, True.intro⟩, True.intro⟩, step113637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67022 : Forces 14 118 12 [1,8,5,0,7,0,3,0,10,0,11,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e44731458a41842082102),(1428,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step35229 : Forces 14 118 11 [1,8,5,0,7,0,3,0,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step67017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67018⟩, True.intro⟩, step67019⟩, True.intro⟩, step67020⟩, True.intro⟩, step67021⟩, step67022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67023 : Forces 14 118 12 [1,8,5,0,7,0,3,0,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step67024 : Forces 14 118 12 [1,8,5,11,7,0,3,0,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step67025 : Forces 14 118 12 [1,8,5,0,7,11,3,0,0,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step67026 : Forces 14 118 12 [1,8,5,0,7,0,3,11,0,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step113638 : Forces 14 118 13 [1,8,5,0,7,0,3,0,11,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113639 : Forces 14 118 13 [1,8,5,12,7,0,3,0,11,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step113640 : Forces 14 118 13 [1,8,5,0,7,12,3,0,11,10,0,4,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab495290712830841478e41852082902),(1111,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step113641 : Forces 14 118 13 [1,8,5,0,7,0,3,12,11,10,0,4,2] [] Required := by
  refine priced 9999 [(667,p 0x6cd5a862d24c831468a41852082902),(666,p 0x6cd5a85ad244831458a41842082102),(667,p 0x318c)] ?_
  decide +kernel

theorem step113642 : Forces 14 118 13 [1,8,5,0,7,0,3,0,11,10,12,4,2] [] Required := by
  refine priced 9 [(1,p 0x264a0e44731458a41842082102),(1,p 0x89083873182908),(1,p 0x89083873182108)] ?_
  decide +kernel

theorem step67027 : Forces 14 118 12 [1,8,5,0,7,0,3,0,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step113638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113639⟩, True.intro⟩, step113640⟩, True.intro⟩, step113641⟩, True.intro⟩, True.intro⟩, step113642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67028 : Forces 14 118 12 [1,8,5,0,7,0,3,0,0,10,11,4,2] [] Required := by
  refine priced 10000 [(385,p 0xdaa520e44831478a41852082902),(384,p 0xdaa520e44831458a41852082902),(769,p 0x2a990838f1cc5162106),(770,p 0x2689083873182108)] ?_
  decide +kernel

theorem step35230 : Forces 14 118 11 [1,8,5,0,7,0,3,0,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step67023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67024⟩, True.intro⟩, step67025⟩, True.intro⟩, step67026⟩, step67027⟩, True.intro⟩, step67028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35231 : Forces 14 118 11 [1,8,5,0,7,0,3,0,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18677 : Forces 14 118 10 [1,8,5,0,7,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35226⟩, True.intro⟩, step35227⟩, True.intro⟩, step35228⟩, step35229⟩, step35230⟩, step35231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9538 : Forces 14 118 9 [1,8,5,0,7,0,3,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18677
  decide +kernel

theorem step9539 : Forces 14 118 9 [1,0,5,8,7,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step9540 : Forces 14 118 9 [1,0,5,0,7,8,3,0,0,0,0,4,2] [] Required := by
  refine priced 10001 [(44,p 0xdb6daa520e290614829120831e3882),(71,p 0xdb6daa520e290612828f1c831e3882),(417,p 0xdb6daa520e290612828f1c83162882),(71,p 0xdb6daa520e250610828f1c83162882),(9,p 0x6db553210710830b14830e1882),(496,p 0x6d9553210710830b10830e1882),(9,p 0x6d9551210710830b10830e1882),(665,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step9541 : Forces 14 118 9 [1,0,5,0,7,0,3,8,0,0,0,4,2] [] Required := by
  refine priced 9999 [(309,p 0xdb6b94940a49c990628d1483162882),(567,p 0xdb6b94940a49c990628b1483122082),(516,p 0xdb6a92940949c88e628b1483122082),(154,p 0xdaaa92940949c88e628b14830e1882),(103,p 0xdaa992940949c398c10840e1882)] ?_
  decide +kernel

theorem step9542 : Forces 14 118 9 [1,0,5,0,7,0,3,0,8,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a9254a41c990628f1483162882),(1,p 0xdae52924c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step9543 : Forces 14 118 9 [1,0,5,0,7,0,3,0,0,8,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab51b54a41c990628f1883162882),(185,p 0xd9ab51b54a41c990628d1483162882),(185,p 0xd9ab51554a41c890628b1483122082),(370,p 0xd9ab5154c941c88e628b10830e1882)] ?_
  decide +kernel

theorem step9544 : Forces 14 118 9 [1,0,5,0,7,0,3,0,0,0,8,4,2] [] Required := by
  refine priced 10003 [(556,p 0x6db5ca41c990628f1883162882),(555,p 0x6d74c941c88e628b1483122082),(556,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step4013 : Forces 14 118 8 [1,0,5,0,7,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9538⟩, True.intro⟩, step9539⟩, True.intro⟩, step9540⟩, True.intro⟩, step9541⟩, step9542⟩, step9543⟩, step9544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4014 : Forces 14 118 8 [1,0,5,0,0,7,3,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(333,p 0x1b6db54a41c520c44f1c83162882),(167,p 0x1b6db54a41c520c44f1883162882),(167,p 0x1b6d754941c4a0c3cd1483122082),(166,p 0x1b6d554941c4a0c3cb1483122082),(334,p 0x1b5d54c841c420c3c910830e1882),(666,p 0xdaaaa2420e34910830e1882)] ?_
  decide +kernel

theorem step4015 : Forces 14 118 8 [1,0,5,0,0,0,3,7,0,0,0,4,2] [] Required := by
  refine priced 10000 [(52,p 0x1b6db2d281493934cf1883162882),(655,p 0x1b6d7292814939344b1483122082),(248,p 0x1b6d5292812939144b1483122082),(92,p 0x1b6d529281293913cb1483122082),(210,p 0x1b6d525281293913cb1483122082),(248,p 0x1b5d525281293913cb1483122082),(92,p 0x1b5d5252812939134b1483122082),(78,p 0x1b553252812938f34910830e1882)] ?_
  decide +kernel

theorem step9545 : Forces 14 118 9 [1,0,5,0,0,0,3,0,7,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f1883162882),(2,p 0x1b6ca524a9283913cd1083122082),(2,p 0x1b294a26420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35232 : Forces 14 118 11 [1,8,5,0,0,0,3,0,7,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step35233 : Forces 14 118 11 [1,8,5,10,0,0,3,0,7,0,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step67029 : Forces 14 118 12 [1,8,5,0,10,0,3,0,7,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step67030 : Forces 14 118 12 [1,8,5,11,10,0,3,0,7,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step67031 : Forces 14 118 12 [1,8,5,0,10,11,3,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step67032 : Forces 14 118 12 [1,8,5,0,10,0,3,11,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67033 : Forces 14 118 12 [1,8,5,0,10,0,3,0,7,11,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x366ad435692a520e4c831478a41852082902),(455,p 0x6cb5a8992838f1cc5122106)] ?_
  decide +kernel

theorem step67034 : Forces 14 118 12 [1,8,5,0,10,0,3,0,7,0,11,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e44731458a41842082102),(1428,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step35234 : Forces 14 118 11 [1,8,5,0,10,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step67029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67030⟩, True.intro⟩, step67031⟩, True.intro⟩, step67032⟩, True.intro⟩, step67033⟩, step67034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35235 : Forces 14 118 11 [1,8,5,0,0,10,3,0,7,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step35236 : Forces 14 118 11 [1,8,5,0,0,0,3,10,7,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step35237 : Forces 14 118 11 [1,8,5,0,0,0,3,0,7,10,0,4,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c9a278a41852082902),(370,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step35238 : Forces 14 118 11 [1,8,5,0,0,0,3,0,7,0,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18678 : Forces 14 118 10 [1,8,5,0,0,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step35232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35233⟩, step35234⟩, step35235⟩, True.intro⟩, step35236⟩, True.intro⟩, step35237⟩, step35238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9546 : Forces 14 118 9 [1,8,5,0,0,0,3,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18678
  decide +kernel

theorem step9547 : Forces 14 118 9 [1,0,5,8,0,0,3,0,7,0,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0xdb66a925ca41c9a2394818a3162882),(123,p 0xdb66a924c941c99e394818a3162882),(124,p 0x1b54a524992838f18a5122082),(247,p 0x1b54a524992838f14a5122082),(123,p 0x6ca528990838f14a50e1882)] ?_
  decide +kernel

theorem step9548 : Forces 14 118 9 [1,0,5,0,8,0,3,0,7,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a9254a41c990628f1483162882),(1,p 0xdae52924c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step9549 : Forces 14 118 9 [1,0,5,0,0,8,3,0,7,0,0,4,2] [] Required := by
  refine priced 10000 [(476,p 0xdb66a9254a41c520c44f1c83162882),(238,p 0xdb66a9254a41c4a0c3cf1483122082),(476,p 0x6d5294926420e3c910830e1882),(477,p 0x6d5294926420e34910830e1882),(238,p 0x6d5294922420e2c910830e1882)] ?_
  decide +kernel

theorem step9550 : Forces 14 118 9 [1,0,5,0,0,0,3,8,7,0,0,4,2] [] Required := by
  refine priced 10003 [(345,p 0xdb66a922d4814a3954cf1c83162882),(345,p 0xdb66a922d4814a39344f1883162882),(1034,p 0x36a94a48f2c910830e1882),(173,p 0x14a50a1082)] ?_
  decide +kernel

theorem step9551 : Forces 14 118 9 [1,0,5,0,0,0,3,0,7,8,0,4,2] [] Required := by
  refine priced 9997 [(204,p 0xd9ab50d5a4b94839544f1883162882),(544,p 0xd9ab50d5a4b94839344f1883162882),(204,p 0xd9ab50d5a4a94839344d1483122082),(68,p 0xd9ab50d5a4a9283913cb1083122082),(68,p 0x2d6b10840f14a50e1882),(205,p 0x18c60a1082)] ?_
  decide +kernel

theorem step9552 : Forces 14 118 9 [1,0,5,0,0,0,3,0,7,0,8,4,2] [] Required := by
  refine priced 10000 [(248,p 0x6cd524b9483934cf1c83162882),(32,p 0x6cd524a9283913cb1483122082),(745,p 0x6cb52499283913cb1483122082),(683,p 0x5ca524992838f3cb10830e1882),(155,p 0x5ca524992838f2c910830e1882)] ?_
  decide +kernel

theorem step4016 : Forces 14 118 8 [1,0,5,0,0,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step9545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9546⟩, True.intro⟩, step9547⟩, step9548⟩, step9549⟩, True.intro⟩, step9550⟩, True.intro⟩, step9551⟩, step9552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9553 : Forces 14 118 9 [1,0,5,0,0,0,3,0,0,7,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35239 : Forces 14 118 11 [1,8,5,0,0,0,3,0,0,7,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step35240 : Forces 14 118 11 [1,8,5,10,0,0,3,0,0,7,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4d11ca40a51852882942),(715,p 0xd98b5154c941c89e2948)] ?_
  decide +kernel

theorem step67035 : Forces 14 118 12 [1,8,5,0,10,0,3,0,0,7,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step67036 : Forces 14 118 12 [1,8,5,11,10,0,3,0,0,7,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step67037 : Forces 14 118 12 [1,8,5,0,10,11,3,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step67038 : Forces 14 118 12 [1,8,5,0,10,0,3,11,0,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67039 : Forces 14 118 12 [1,8,5,0,10,0,3,0,11,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e4c831478a41852082902),(1,p 0x366ad42d692a520e44731458a41842082102),(2,p 0x318c)] ?_
  decide +kernel

theorem step67040 : Forces 14 118 12 [1,8,5,0,10,0,3,0,0,7,11,4,2] [] Required := by
  refine priced 10000 [(385,p 0xdaa520e44831478a41852082902),(384,p 0xdaa520e44831458a41852082902),(769,p 0x2a990838f1cc5162106),(770,p 0x2689083873182108)] ?_
  decide +kernel

theorem step35241 : Forces 14 118 11 [1,8,5,0,10,0,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step67035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67036⟩, True.intro⟩, step67037⟩, True.intro⟩, step67038⟩, step67039⟩, True.intro⟩, step67040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35242 : Forces 14 118 11 [1,8,5,0,0,10,3,0,0,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step35243 : Forces 14 118 11 [1,8,5,0,0,0,3,10,0,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step35244 : Forces 14 118 11 [1,8,5,0,0,0,3,0,10,7,0,4,2] [] Required := by
  refine priced 10001 [(794,p 0x6cd5a86ad254a41c9a278a41852082902),(317,p 0x6cd5a85ad254941c89e58841842082102),(476,p 0x5ad644841c7962108),(159,p 0x2d6b1e294a)] ?_
  decide +kernel

theorem step35245 : Forces 14 118 11 [1,8,5,0,0,0,3,0,0,7,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18679 : Forces 14 118 10 [1,8,5,0,0,0,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step35239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35240⟩, step35241⟩, step35242⟩, True.intro⟩, step35243⟩, step35244⟩, True.intro⟩, step35245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9554 : Forces 14 118 9 [1,8,5,0,0,0,3,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18679
  decide +kernel

theorem step9555 : Forces 14 118 9 [1,0,5,8,0,0,3,0,0,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394818a3162882),(1,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step9556 : Forces 14 118 9 [1,0,5,0,8,0,3,0,0,7,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab51b54a41c990628f1883162882),(185,p 0xd9ab51b54a41c990628d1483162882),(185,p 0xd9ab51554a41c890628b1483122082),(370,p 0xd9ab5154c941c88e628b10830e1882)] ?_
  decide +kernel

theorem step9557 : Forces 14 118 9 [1,0,5,0,0,8,3,0,0,7,0,4,2] [] Required := by
  refine priced 10002 [(588,p 0xd9ab51b54a41c520c44f1c83162882),(84,p 0xd9ab51b54a41c4a0c44d1483122082),(336,p 0xd9ab51554941c420c3cb1083122082),(295,p 0xd9ab5154c841c420c3c910830e1882),(42,p 0xd96b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step9558 : Forces 14 118 9 [1,0,5,0,0,0,3,8,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ab515292814939344b1483122082),(834,p 0xd9ab51529281293913cb1483122082)] ?_
  decide +kernel

theorem step9559 : Forces 14 118 9 [1,0,5,0,0,0,3,0,8,7,0,4,2] [] Required := by
  refine priced 9997 [(204,p 0xd9ab50d5a4b94839544f1883162882),(544,p 0xd9ab50d5a4b94839344f1883162882),(204,p 0xd9ab50d5a4a94839344d1483122082),(68,p 0xd9ab50d5a4a9283913cb1083122082),(68,p 0x2d6b10840f14a50e1882),(205,p 0x18c60a1082)] ?_
  decide +kernel

theorem step9560 : Forces 14 118 9 [1,0,5,0,0,0,3,0,0,7,8,4,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f1483162882),(357,p 0x2a99283913cb1083122082),(358,p 0x2a99283913cb10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4017 : Forces 14 118 8 [1,0,5,0,0,0,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step9553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9554⟩, True.intro⟩, step9555⟩, step9556⟩, step9557⟩, True.intro⟩, step9558⟩, step9559⟩, True.intro⟩, step9560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4018 : Forces 14 118 8 [1,0,5,0,0,0,3,0,0,0,7,4,2] [] Required := by
  refine priced 10003 [(556,p 0xdb6b94839344f1883162882),(555,p 0xdae99283913cb1483122082),(556,p 0x2a9a6420e3cd10840e1882)] ?_
  decide +kernel

end Pure14L118
