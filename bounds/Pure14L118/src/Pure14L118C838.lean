import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11096 : Forces 14 118 9 [1,0,7,0,0,4,6,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f1883162882),(2,p 0x1b6d554941c420c3cd1083122082),(2,p 0x36aa6990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73827 : Forces 14 118 12 [1,8,7,0,0,4,6,0,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step73828 : Forces 14 118 12 [1,8,7,11,0,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6aa64a0e21061e3148),(1,p 0xdaeaa64a0e21061e3148),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step73829 : Forces 14 118 12 [1,8,7,0,11,4,6,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73830 : Forces 14 118 12 [1,8,7,0,0,4,6,11,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5d52529162108)] ?_
  decide +kernel

theorem step121255 : Forces 14 118 13 [1,8,7,0,0,4,6,0,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step121256 : Forces 14 118 13 [1,8,7,12,0,4,6,0,11,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb652924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step121257 : Forces 14 118 13 [1,8,7,0,12,4,6,0,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step121258 : Forces 14 118 13 [1,8,7,0,0,4,6,12,11,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5247922106)] ?_
  decide +kernel

theorem step154763 : Forces 14 118 14 [1,8,7,0,0,4,6,0,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step154764 : Forces 14 118 14 [1,8,7,13,0,4,6,0,11,12,0,3,2] [] Required := by
  refine priced 4998 [(128,p 0x1b356a1ab49529071483111ca40e51862883142),(513,p 0x1b356a264a0e25061e3148),(128,p 0x1b356a264a0e21061e3148)] ?_
  decide +kernel

theorem step154765 : Forces 14 118 14 [1,8,7,0,13,4,6,0,11,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step154766 : Forces 14 118 14 [1,8,7,0,0,4,6,13,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step154767 : Forces 14 118 14 [1,8,7,0,0,4,6,0,11,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121259 : Forces 14 118 13 [1,8,7,0,0,4,6,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step154763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154764⟩, step154765⟩, True.intro⟩, True.intro⟩, step154766⟩, True.intro⟩, True.intro⟩, step154767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121260 : Forces 14 118 13 [1,8,7,0,0,4,6,0,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73831 : Forces 14 118 12 [1,8,7,0,0,4,6,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121256⟩, step121257⟩, True.intro⟩, True.intro⟩, step121258⟩, True.intro⟩, step121259⟩, step121260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121261 : Forces 14 118 13 [1,8,7,0,0,4,6,0,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step121262 : Forces 14 118 13 [1,8,7,12,0,4,6,0,0,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ab51554941c4a0c3c72902946),(834,p 0x6cd5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step121263 : Forces 14 118 13 [1,8,7,0,12,4,6,0,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step121264 : Forces 14 118 13 [1,8,7,0,0,4,6,12,0,11,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad454a4a04a4e25262268a41842082102),(666,p 0x1b356a2a525025271e68841842082102),(667,p 0x6ad65494a07922106)] ?_
  decide +kernel

theorem step154768 : Forces 14 118 14 [1,8,7,0,0,4,6,0,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step154769 : Forces 14 118 14 [1,8,7,13,0,4,6,0,12,11,0,3,2] [] Required := by
  refine priced 4998 [(128,p 0x1b356a1ab49529071483111ca40e51862883142),(513,p 0x1b356a264a0e25061e3148),(128,p 0x1b356a264a0e21061e3148)] ?_
  decide +kernel

theorem step154770 : Forces 14 118 14 [1,8,7,0,13,4,6,0,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step154771 : Forces 14 118 14 [1,8,7,0,0,4,6,13,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step154772 : Forces 14 118 14 [1,8,7,0,0,4,6,0,12,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121265 : Forces 14 118 13 [1,8,7,0,0,4,6,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step154768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154769⟩, step154770⟩, True.intro⟩, True.intro⟩, step154771⟩, True.intro⟩, True.intro⟩, step154772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121266 : Forces 14 118 13 [1,8,7,0,0,4,6,0,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73832 : Forces 14 118 12 [1,8,7,0,0,4,6,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121262⟩, step121263⟩, True.intro⟩, True.intro⟩, step121264⟩, step121265⟩, True.intro⟩, step121266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73833 : Forces 14 118 12 [1,8,7,0,0,4,6,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38790 : Forces 14 118 11 [1,8,7,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73828⟩, step73829⟩, True.intro⟩, True.intro⟩, step73830⟩, step73831⟩, step73832⟩, step73833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20883 : Forces 14 118 10 [1,8,7,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step38790
  decide +kernel

theorem step11097 : Forces 14 118 9 [1,8,7,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20883
  decide +kernel

theorem step11098 : Forces 14 118 9 [1,0,7,8,0,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0xdb6daa520e25062239481ca3162882),(357,p 0xdb6baa4a0e25061e394818a3122082),(893,p 0x6db555250710830f18a4122082),(89,p 0x6d5553250710830d14a4122082),(89,p 0xdaaa90840d14a4122082)] ?_
  decide +kernel

theorem step11099 : Forces 14 118 9 [1,0,7,0,8,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step11100 : Forces 14 118 9 [1,0,7,0,0,4,6,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step11101 : Forces 14 118 9 [1,0,7,0,0,4,6,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(49,p 0xdb66a9254a41c520c4cf1c831a3082),(441,p 0xdb66a9254a41c4a0c44f1883122082),(343,p 0xdb66a9254941c4a0c44f1883122082),(294,p 0xdb652924c941c4a0c3cd1083122082),(246,p 0xdaa52924c841c420c3c910830e1882),(1029,p 0xa1082)] ?_
  decide +kernel

theorem step11102 : Forces 14 118 9 [1,0,7,0,0,4,6,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(238,p 0xd9ab51b54a41c520c44f1c83162882),(119,p 0xd9ab51b54a41c520c44f1883122082),(357,p 0xd9ab51b54a41c4a0c44f1883122082),(357,p 0xd9ab51554941c420c3cd1083122082),(358,p 0xd96b51544841c420c3c910830e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11103 : Forces 14 118 9 [1,0,7,0,0,4,6,0,0,0,8,3,2] [] Required := by
  refine priced 10000 [(755,p 0x6db54941c4a0c44f1883122082),(377,p 0x6d554941c420c3cd1083122082),(283,p 0x2a9a6420e34910830e1882),(94,p 0xaa6990838d10840e1882),(283,p 0x2a990840d10840e1882),(283,p 0x55321080a1082)] ?_
  decide +kernel

theorem step4730 : Forces 14 118 8 [1,0,7,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11097⟩, True.intro⟩, step11098⟩, step11099⟩, True.intro⟩, True.intro⟩, step11100⟩, step11101⟩, step11102⟩, step11103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4731 : Forces 14 118 8 [1,0,0,7,0,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(51,p 0x1b6db54a41c520c4c829079a3082),(102,p 0x1b6d954941c4a0c4472906922082),(26,p 0x1b6d954941c4a0c4472905922082),(510,p 0x1b6d954941c4a0c3c72905922082),(229,p 0x1b6d754941c4a0c3c72905922082),(102,p 0x1b6d554941c4a0c3c72905922082),(128,p 0x1b6d554941c4a0c3c72904922082),(51,p 0x1b6d554941c420c3c62904922082),(128,p 0x1b65554941c420c3c62904922082),(102,p 0x1b6554c941c420c3c62904922082)] ?_
  decide +kernel

theorem step4732 : Forces 14 118 8 [1,0,0,0,7,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(288,p 0x1b6db54a41c520c25052279a3082),(168,p 0x1b6db54a41c520c25051e6962882),(288,p 0x1b6db54941c4a0c25051e6962882),(7,p 0x1b6d54c841c420c21051a48e1882),(204,p 0x1b6d54c841c420c21051a38e1882),(7,p 0x6db55121071a38e1882),(997,p 0x6554c842038a1082),(35,p 0x14a50842038a1082),(267,p 0x294a0a1082)] ?_
  decide +kernel

theorem step4733 : Forces 14 118 8 [1,0,0,0,0,4,6,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(230,p 0x1b6db35281a938d498aa68a24082),(804,p 0xdb6a94940949c79a4922082),(345,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step11104 : Forces 14 118 9 [1,0,0,0,0,4,6,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94838941889e6962882),(2,p 0x1b6ca524a92838841879a4922082),(2,p 0x3652944c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73834 : Forces 14 118 12 [1,8,0,0,0,4,6,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step121267 : Forces 14 118 13 [1,8,11,0,0,4,6,0,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step154773 : Forces 14 118 14 [1,8,11,12,0,4,6,0,7,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154774 : Forces 14 118 14 [1,8,11,12,13,4,6,0,7,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step154775 : Forces 14 118 14 [1,8,11,12,0,4,6,13,7,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step154776 : Forces 14 118 14 [1,8,11,12,0,4,6,0,7,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154777 : Forces 14 118 14 [1,8,11,12,0,4,6,0,7,0,13,3,2] [] Required := by
  refine priced 10002 [(714,p 0x366a9254941c4a0c4472903146),(715,p 0x1b2949264a0e25061e3148)] ?_
  decide +kernel

theorem step121268 : Forces 14 118 13 [1,8,11,12,0,4,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step154773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154774⟩, True.intro⟩, True.intro⟩, step154775⟩, True.intro⟩, step154776⟩, step154777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121269 : Forces 14 118 13 [1,8,11,0,12,4,6,0,7,0,0,3,2] [] Required := by
  refine priced 10002 [(270,p 0x36d9aa495290714830941478e41862083102),(90,p 0x36d9aa495290712830841478c41842082102),(451,p 0x36d9aa495250712830841478c41842082102),(90,p 0x36d9aa495250712830841478a41842082102),(631,p 0xdaa52924c841c2108)] ?_
  decide +kernel

theorem step121270 : Forces 14 118 13 [1,8,11,0,0,4,6,12,7,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step121271 : Forces 14 118 13 [1,8,11,0,0,4,6,0,7,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step121272 : Forces 14 118 13 [1,8,11,0,0,4,6,0,7,0,12,3,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e25062278c41842082102),(385,p 0x1b2d49264a0e25061e68841842082102),(384,p 0x54a52499083884187922106)] ?_
  decide +kernel

theorem step73835 : Forces 14 118 12 [1,8,11,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step121267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121268⟩, step121269⟩, True.intro⟩, True.intro⟩, step121270⟩, True.intro⟩, step121271⟩, step121272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73836 : Forces 14 118 12 [1,8,0,11,0,4,6,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0x6db35492a520e250622394834418820c2),(435,p 0x6db35492a4a0e250622394834418820c2),(434,p 0x6d92949264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step73837 : Forces 14 118 12 [1,8,0,0,11,4,6,0,7,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6db35492a4a0e250612828f34418820c2)] ?_
  decide +kernel

theorem step73838 : Forces 14 118 12 [1,8,0,0,0,4,6,11,7,0,0,3,2] [] Required := by
  refine priced 10004 [(152,p 0x6db354916a40a51c528c4d13c618828c2),(303,p 0x36d96a48a520528e44f24418820c2),(757,p 0x1b6ca52452903cd24418820c2),(606,p 0xdaa52923c91c318818c2)] ?_
  decide +kernel

theorem step73839 : Forces 14 118 12 [1,8,0,0,0,4,6,0,7,11,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad254a41c520c4cf34418820c2),(555,p 0x6cd5a86ad254941c4a0c3cf2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step73840 : Forces 14 118 12 [1,8,0,0,0,4,6,0,7,0,11,3,2] [] Required := by
  refine priced 25 [(2,p 0x366a9254941c4a0c44f34418820c2),(1,p 0x365a924c941c4a0c3cd24418820c2),(1,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step38791 : Forces 14 118 11 [1,8,0,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step73834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73835⟩, step73836⟩, step73837⟩, True.intro⟩, True.intro⟩, step73838⟩, True.intro⟩, step73839⟩, step73840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20884 : Forces 14 118 10 [1,8,0,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step38791
  decide +kernel

theorem step11105 : Forces 14 118 9 [1,8,0,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20884
  decide +kernel

theorem step11106 : Forces 14 118 9 [1,0,8,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(49,p 0xdb66a9254a41c520c4cf1c831a3082),(441,p 0xdb66a9254a41c4a0c44f1883122082),(343,p 0xdb66a9254941c4a0c44f1883122082),(294,p 0xdb652924c941c4a0c3cd1083122082),(246,p 0xdaa52924c841c420c3c910830e1882),(1029,p 0xa1082)] ?_
  decide +kernel

theorem step11107 : Forces 14 118 9 [1,0,0,8,0,4,6,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11108 : Forces 14 118 9 [1,0,0,0,8,4,6,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(388,p 0xdb66a9254a41c520c25051e7962882),(116,p 0xdb66a9254941c4a0c25051e7962882),(387,p 0xdb66a9254941c4a0c25051e6922082),(156,p 0x6d5294926420e21061238e1882),(310,p 0x36529421081238a1082),(271,p 0xb94a50842038a1082),(310,p 0x5ca52838a1082),(620,p 0xa1082)] ?_
  decide +kernel

theorem step11109 : Forces 14 118 9 [1,0,0,0,0,4,6,8,7,0,0,3,2] [] Required := by
  refine priced 10000 [(189,p 0x6db354914a40a51c89e5962882),(377,p 0x6db314914a40a51c89e5962882),(189,p 0x6db314914a40a51c79e5922082),(94,p 0x1b6ca5247964922082),(189,p 0x1b64a5247964922082),(377,p 0x1b64a52479648e1882),(94,p 0x1b5ca52479648e1882),(378,p 0xa1082)] ?_
  decide +kernel

theorem step11110 : Forces 14 118 9 [1,0,0,0,0,4,6,0,7,8,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11111 : Forces 14 118 9 [1,0,0,0,0,4,6,0,7,0,8,3,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd524992838941879e6922082),(1111,p 0x6ca524992838941879a48e1882),(555,p 0x1238a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step4734 : Forces 14 118 8 [1,0,0,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11105⟩, step11106⟩, step11107⟩, step11108⟩, True.intro⟩, True.intro⟩, step11109⟩, True.intro⟩, step11110⟩, step11111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4735 : Forces 14 118 8 [1,0,0,0,0,4,6,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x1b356a36a94838941889e6922082),(556,p 0x1b356a32a94838941889e6922082),(93,p 0x1b356a2aa92838841879a4922082),(92,p 0x1b356a2a990838841879a4922082),(185,p 0x1b356a2a990838841879648e1882),(741,p 0x38a1082)] ?_
  decide +kernel

theorem step4736 : Forces 14 118 8 [1,0,0,0,0,4,6,0,0,0,7,3,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step4737 : Forces 14 118 8 [1,0,0,0,0,4,0,6,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5054939889e6962882),(2,p 0x36daa52504c839879a4922082),(2,p 0x36aa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20885 : Forces 14 118 10 [1,7,0,0,0,4,0,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step38792 : Forces 14 118 11 [1,7,9,0,0,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step73841 : Forces 14 118 12 [1,7,9,10,0,4,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a9273111ca40c51852882942),(2,p 0xdb6a94941320e61e3148),(2,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step73842 : Forces 14 118 12 [1,7,9,10,11,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73843 : Forces 14 118 12 [1,7,9,10,0,4,11,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step73844 : Forces 14 118 12 [1,7,9,10,0,4,0,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step121273 : Forces 14 118 13 [1,7,9,10,0,4,0,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step121274 : Forces 14 118 13 [1,7,9,10,12,4,0,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121275 : Forces 14 118 13 [1,7,9,10,0,4,12,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step154778 : Forces 14 118 14 [1,7,9,10,0,4,0,6,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step154779 : Forces 14 118 14 [1,7,9,10,13,4,0,6,12,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step154780 : Forces 14 118 14 [1,7,9,10,0,4,13,6,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step154781 : Forces 14 118 14 [1,7,9,10,0,4,0,6,12,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step121276 : Forces 14 118 13 [1,7,9,10,0,4,0,6,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step154778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154779⟩, True.intro⟩, step154780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121277 : Forces 14 118 13 [1,7,9,10,0,4,0,6,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73845 : Forces 14 118 12 [1,7,9,10,0,4,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121274⟩, True.intro⟩, step121275⟩, True.intro⟩, step121276⟩, True.intro⟩, step121277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73846 : Forces 14 118 12 [1,7,9,10,0,4,0,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38793 : Forces 14 118 11 [1,7,9,10,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73842⟩, True.intro⟩, step73843⟩, True.intro⟩, step73844⟩, step73845⟩, step73846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73847 : Forces 14 118 12 [1,7,9,0,10,4,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step73848 : Forces 14 118 12 [1,7,9,11,10,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73849 : Forces 14 118 12 [1,7,9,0,10,4,11,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step73850 : Forces 14 118 12 [1,7,9,0,10,4,0,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step121278 : Forces 14 118 13 [1,7,9,0,10,4,0,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121279 : Forces 14 118 13 [1,7,9,12,10,4,0,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121280 : Forces 14 118 13 [1,7,9,0,10,4,12,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step121281 : Forces 14 118 13 [1,7,9,0,10,4,0,6,12,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step121282 : Forces 14 118 13 [1,7,9,0,10,4,0,6,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73851 : Forces 14 118 12 [1,7,9,0,10,4,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121279⟩, True.intro⟩, True.intro⟩, step121280⟩, True.intro⟩, step121281⟩, True.intro⟩, step121282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73852 : Forces 14 118 12 [1,7,9,0,10,4,0,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38794 : Forces 14 118 11 [1,7,9,0,10,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73848⟩, True.intro⟩, True.intro⟩, step73849⟩, True.intro⟩, step73850⟩, step73851⟩, step73852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38795 : Forces 14 118 11 [1,7,9,0,0,4,10,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step38796 : Forces 14 118 11 [1,7,9,0,0,4,0,6,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step73853 : Forces 14 118 12 [1,7,9,0,0,4,0,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step121283 : Forces 14 118 13 [1,7,9,11,0,4,0,6,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step121284 : Forces 14 118 13 [1,7,9,11,12,4,0,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121285 : Forces 14 118 13 [1,7,9,11,0,4,12,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step121286 : Forces 14 118 13 [1,7,9,11,0,4,0,6,12,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step121287 : Forces 14 118 13 [1,7,9,11,0,4,0,6,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73854 : Forces 14 118 12 [1,7,9,11,0,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step121283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121284⟩, True.intro⟩, step121285⟩, True.intro⟩, step121286⟩, True.intro⟩, step121287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121288 : Forces 14 118 13 [1,7,9,0,11,4,0,6,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121289 : Forces 14 118 13 [1,7,9,12,11,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121290 : Forces 14 118 13 [1,7,9,0,11,4,12,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step121291 : Forces 14 118 13 [1,7,9,0,11,4,0,6,12,10,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step121292 : Forces 14 118 13 [1,7,9,0,11,4,0,6,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73855 : Forces 14 118 12 [1,7,9,0,11,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step121288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121289⟩, True.intro⟩, True.intro⟩, step121290⟩, True.intro⟩, step121291⟩, True.intro⟩, step121292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73856 : Forces 14 118 12 [1,7,9,0,0,4,11,6,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step73857 : Forces 14 118 12 [1,7,9,0,0,4,0,6,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step73858 : Forces 14 118 12 [1,7,9,0,0,4,0,6,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38797 : Forces 14 118 11 [1,7,9,0,0,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73854⟩, step73855⟩, True.intro⟩, step73856⟩, True.intro⟩, step73857⟩, True.intro⟩, step73858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38798 : Forces 14 118 11 [1,7,9,0,0,4,0,6,0,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x36a94941120e61a68841842082102),(1,p 0xba64a504473986922106),(1,p 0x2a992940f1ce61a2108),(1,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step20886 : Forces 14 118 10 [1,7,9,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38793⟩, step38794⟩, True.intro⟩, step38795⟩, True.intro⟩, step38796⟩, step38797⟩, step38798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38799 : Forces 14 118 11 [1,7,0,9,0,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73859 : Forces 14 118 12 [1,7,10,9,0,4,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a9273111ca40c51852882942),(2,p 0xdb6a94941320e61e3148),(2,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step73860 : Forces 14 118 12 [1,7,10,9,11,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73861 : Forces 14 118 12 [1,7,10,9,0,4,11,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step73862 : Forces 14 118 12 [1,7,10,9,0,4,0,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step73863 : Forces 14 118 12 [1,7,10,9,0,4,0,6,0,11,0,3,2] [] Required := by
  refine priced 10001 [(294,p 0x366ad46cd4a0a94731320a40e51862883142),(294,p 0xd9ab51529282649cc3c62902946),(294,p 0x6cd5a8a94941320e61a3148),(589,p 0x6cc5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step73864 : Forces 14 118 12 [1,7,10,9,0,4,0,6,0,0,11,3,2] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step38800 : Forces 14 118 11 [1,7,10,9,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73860⟩, True.intro⟩, step73861⟩, True.intro⟩, step73862⟩, step73863⟩, step73864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38801 : Forces 14 118 11 [1,7,0,9,10,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 68 [(4,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730839441c834618830c2),(2,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step38802 : Forces 14 118 11 [1,7,0,9,0,4,10,6,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step73865 : Forces 14 118 12 [1,7,0,9,0,4,0,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121293 : Forces 14 118 13 [1,7,11,9,0,4,0,6,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121294 : Forces 14 118 13 [1,7,11,9,12,4,0,6,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step121295 : Forces 14 118 13 [1,7,11,9,0,4,12,6,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step121296 : Forces 14 118 13 [1,7,11,9,0,4,0,6,10,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step154782 : Forces 14 118 14 [1,7,11,9,0,4,0,6,10,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154783 : Forces 14 118 14 [1,7,11,9,13,4,0,6,10,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step154784 : Forces 14 118 14 [1,7,11,9,0,4,13,6,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step154785 : Forces 14 118 14 [1,7,11,9,0,4,0,6,10,13,12,3,2] [] Required := by
  refine collision 0 4 9 12 28 ?_
  decide +kernel

theorem step121297 : Forces 14 118 13 [1,7,11,9,0,4,0,6,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step154782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154783⟩, True.intro⟩, step154784⟩, True.intro⟩, True.intro⟩, step154785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73866 : Forces 14 118 12 [1,7,11,9,0,4,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step121293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121294⟩, True.intro⟩, step121295⟩, True.intro⟩, True.intro⟩, step121296⟩, step121297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73867 : Forces 14 118 12 [1,7,0,9,11,4,0,6,10,0,0,3,2] [] Required := by
  refine priced 10004 [(444,p 0x36d9aa48d520a94730939441c83c618830c2),(223,p 0x36d9aa48d520a94730939439c834618830c2),(444,p 0x1b294a1e39cc1c318818c2),(222,p 0xd94a50739c18c6)] ?_
  decide +kernel

theorem step73868 : Forces 14 118 12 [1,7,0,9,0,4,11,6,10,0,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xdb65292294822394824418820c2),(834,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step73869 : Forces 14 118 12 [1,7,0,9,0,4,0,6,10,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step73870 : Forces 14 118 12 [1,7,0,9,0,4,0,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step38803 : Forces 14 118 11 [1,7,0,9,0,4,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73866⟩, True.intro⟩, step73867⟩, True.intro⟩, step73868⟩, True.intro⟩, True.intro⟩, step73869⟩, step73870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38804 : Forces 14 118 11 [1,7,0,9,0,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step73871 : Forces 14 118 12 [1,7,0,9,0,4,0,6,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73872 : Forces 14 118 12 [1,7,11,9,0,4,0,6,0,0,10,3,2] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step73873 : Forces 14 118 12 [1,7,0,9,11,4,0,6,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73874 : Forces 14 118 12 [1,7,0,9,0,4,11,6,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step121298 : Forces 14 118 13 [1,7,0,9,0,4,0,6,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170718 : Forces 14 118 15 [1,7,12,9,0,4,0,6,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step170719 : Forces 14 118 15 [1,7,12,9,14,4,0,6,11,0,10,3,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step170720 : Forces 14 118 15 [1,7,12,9,0,4,14,6,11,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step170721 : Forces 14 118 15 [1,7,12,9,0,4,0,6,11,14,10,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step154786 : Forces 14 118 14 [1,7,12,9,0,4,0,6,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step170718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170719⟩, True.intro⟩, step170720⟩, True.intro⟩, True.intro⟩, step170721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121299 : Forces 14 118 13 [1,7,12,9,0,4,0,6,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154786
  decide +kernel

theorem step121300 : Forces 14 118 13 [1,7,0,9,12,4,0,6,11,0,10,3,2] [] Required := by
  refine priced 10002 [(370,p 0xd9aa48d520a94730939441c834618830c2),(371,p 0xd9aa48d520992730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step121301 : Forces 14 118 13 [1,7,0,9,0,4,12,6,11,0,10,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x365a9229481e314824418820c2),(556,p 0xa528314a1c318818c2),(1666,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step121302 : Forces 14 118 13 [1,7,0,9,0,4,0,6,11,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73875 : Forces 14 118 12 [1,7,0,9,0,4,0,6,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step121298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121299⟩, True.intro⟩, step121300⟩, True.intro⟩, step121301⟩, True.intro⟩, True.intro⟩, step121302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73876 : Forces 14 118 12 [1,7,0,9,0,4,0,6,0,11,10,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38805 : Forces 14 118 11 [1,7,0,9,0,4,0,6,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step73871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73872⟩, True.intro⟩, step73873⟩, True.intro⟩, step73874⟩, True.intro⟩, step73875⟩, step73876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20887 : Forces 14 118 10 [1,7,0,9,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38800⟩, True.intro⟩, step38801⟩, True.intro⟩, step38802⟩, True.intro⟩, step38803⟩, step38804⟩, step38805⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
