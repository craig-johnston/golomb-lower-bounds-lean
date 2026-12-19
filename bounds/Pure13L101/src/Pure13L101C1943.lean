import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46591 : Forces 13 101 9 [3,1,0,0,7,0,5,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step160048 : Forces 13 101 11 [3,1,8,0,7,0,5,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step160049 : Forces 13 101 11 [3,1,8,10,7,0,5,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step160050 : Forces 13 101 11 [3,1,8,0,7,10,5,0,6,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a495290712830941478c41862082902),(1429,p 0x32a94a4884202108),(1428,p 0x64a5284210)] ?_
  decide +kernel

theorem step160051 : Forces 13 101 11 [3,1,8,0,7,0,5,10,6,0,0,2] [] Required := by
  refine priced 10000 [(227,p 0x32c98a48c520528e4c931468a41852082902),(682,p 0x32c98a48a520528e4c831468a41852082902),(227,p 0xcaa52923c63142108),(1591,p 0xc94a5063182108),(228,p 0x64a528318c)] ?_
  decide +kernel

theorem step160052 : Forces 13 101 11 [3,1,8,0,7,0,5,0,6,10,0,2] [] Required := by
  refine priced 9998 [(882,p 0x3262d431692a520e4c831468a41852082902),(294,p 0x3262d431692a4a0e44731458a41852082102),(295,p 0x18b588420318c),(1176,p 0xc5ac318c)] ?_
  decide +kernel

theorem step160053 : Forces 13 101 11 [3,1,8,0,7,0,5,0,6,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step95564 : Forces 13 101 10 [3,1,8,0,7,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step160048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160049⟩, True.intro⟩, step160050⟩, True.intro⟩, step160051⟩, True.intro⟩, step160052⟩, step160053⟩, True.intro⟩
  decide +kernel

theorem step46592 : Forces 13 101 9 [3,1,8,0,7,0,5,0,6,0,0,2] [] Required := by
  refine advance 1 3 ?_ step95564
  decide +kernel

theorem step46593 : Forces 13 101 9 [3,1,0,8,7,0,5,0,6,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step95565 : Forces 13 101 10 [3,1,0,0,7,8,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step95566 : Forces 13 101 10 [3,1,9,0,7,8,5,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step95567 : Forces 13 101 10 [3,1,0,9,7,8,5,0,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step95568 : Forces 13 101 10 [3,1,0,0,7,8,5,9,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step95569 : Forces 13 101 10 [3,1,0,0,7,8,5,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step160054 : Forces 13 101 11 [3,1,0,0,7,8,5,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step160055 : Forces 13 101 11 [3,1,10,0,7,8,5,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160056 : Forces 13 101 11 [3,1,0,10,7,8,5,0,6,0,9,2] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step160057 : Forces 13 101 11 [3,1,0,0,7,8,5,10,6,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step340416 : Forces 13 101 13 [3,1,0,0,7,8,5,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step340417 : Forces 13 101 13 [3,1,12,0,7,8,5,0,6,10,9,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step340418 : Forces 13 101 13 [3,1,0,12,7,8,5,0,6,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340419 : Forces 13 101 13 [3,1,0,0,7,8,5,12,6,10,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step244370 : Forces 13 101 12 [3,1,0,0,7,8,5,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step340416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340417⟩, step340418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160058 : Forces 13 101 11 [3,1,0,0,7,8,5,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step244370
  decide +kernel

theorem step95570 : Forces 13 101 10 [3,1,0,0,7,8,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step160054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160055⟩, step160056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160057⟩, True.intro⟩, step160058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46594 : Forces 13 101 9 [3,1,0,0,7,8,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step95565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95566⟩, step95567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95568⟩, True.intro⟩, step95569⟩, step95570⟩, True.intro⟩
  decide +kernel

theorem step46595 : Forces 13 101 9 [3,1,0,0,7,0,5,8,6,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step95571 : Forces 13 101 10 [3,1,0,0,7,0,5,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95572 : Forces 13 101 10 [3,1,9,0,7,0,5,0,6,8,0,2] [] Required := by
  refine priced 10003 [(536,p 0x3262d431692a520e4c831468a41852082902),(893,p 0x3262d431692a4a0e3c731458841842082102),(714,p 0xc5ac42103c63142108)] ?_
  decide +kernel

theorem step95573 : Forces 13 101 10 [3,1,0,9,7,0,5,0,6,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d431692e520e4c831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step95574 : Forces 13 101 10 [3,1,0,0,7,9,5,0,6,8,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step95575 : Forces 13 101 10 [3,1,0,0,7,0,5,9,6,8,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step160059 : Forces 13 101 11 [3,1,0,0,7,0,5,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step160060 : Forces 13 101 11 [3,1,10,0,7,0,5,0,6,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160061 : Forces 13 101 11 [3,1,0,10,7,0,5,0,6,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160062 : Forces 13 101 11 [3,1,0,0,7,10,5,0,6,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160063 : Forces 13 101 11 [3,1,0,0,7,0,5,10,6,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step95576 : Forces 13 101 10 [3,1,0,0,7,0,5,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step160059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160060⟩, step160061⟩, True.intro⟩, step160062⟩, True.intro⟩, step160063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46596 : Forces 13 101 9 [3,1,0,0,7,0,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step95571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95572⟩, step95573⟩, True.intro⟩, step95574⟩, True.intro⟩, step95575⟩, True.intro⟩, True.intro⟩, step95576⟩, True.intro⟩
  decide +kernel

theorem step95577 : Forces 13 101 10 [3,1,0,0,7,0,5,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95578 : Forces 13 101 10 [3,1,9,0,7,0,5,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step244371 : Forces 13 101 12 [3,1,0,9,7,0,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244372 : Forces 13 101 12 [3,1,11,9,7,0,5,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step244373 : Forces 13 101 12 [3,1,0,9,7,11,5,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step244374 : Forces 13 101 12 [3,1,0,9,7,0,5,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340420 : Forces 13 101 13 [3,1,0,9,7,0,5,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340421 : Forces 13 101 13 [3,1,12,9,7,0,5,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step340422 : Forces 13 101 13 [3,1,0,9,7,12,5,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step340423 : Forces 13 101 13 [3,1,0,9,7,0,5,12,6,11,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244375 : Forces 13 101 12 [3,1,0,9,7,0,5,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step340420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340421⟩, True.intro⟩, True.intro⟩, step340422⟩, True.intro⟩, step340423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160064 : Forces 13 101 11 [3,1,0,9,7,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step244371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244372⟩, True.intro⟩, True.intro⟩, step244373⟩, True.intro⟩, step244374⟩, True.intro⟩, step244375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95579 : Forces 13 101 10 [3,1,0,9,7,0,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160064
  decide +kernel

theorem step244376 : Forces 13 101 12 [3,1,0,0,7,9,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step399329 : Forces 13 101 14 [3,1,11,0,7,9,5,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step399330 : Forces 13 101 14 [3,1,11,13,7,9,5,0,6,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step399331 : Forces 13 101 14 [3,1,11,0,7,9,5,13,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step399332 : Forces 13 101 14 [3,1,11,0,7,9,5,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step340424 : Forces 13 101 13 [3,1,11,0,7,9,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step399329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399331⟩, True.intro⟩, step399332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244377 : Forces 13 101 12 [3,1,11,0,7,9,5,0,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step340424
  decide +kernel

theorem step340425 : Forces 13 101 13 [3,1,0,11,7,9,5,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340426 : Forces 13 101 13 [3,1,12,11,7,9,5,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step340427 : Forces 13 101 13 [3,1,0,11,7,9,5,12,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step340428 : Forces 13 101 13 [3,1,0,11,7,9,5,0,6,12,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step244378 : Forces 13 101 12 [3,1,0,11,7,9,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step340425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340427⟩, True.intro⟩, step340428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244379 : Forces 13 101 12 [3,1,0,0,7,9,5,11,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step244380 : Forces 13 101 12 [3,1,0,0,7,9,5,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step160065 : Forces 13 101 11 [3,1,0,0,7,9,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step244376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244377⟩, step244378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244379⟩, True.intro⟩, step244380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95580 : Forces 13 101 10 [3,1,0,0,7,9,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160065
  decide +kernel

theorem step95581 : Forces 13 101 10 [3,1,0,0,7,0,5,9,6,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step244381 : Forces 13 101 12 [3,1,0,0,7,0,5,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244382 : Forces 13 101 12 [3,1,11,0,7,0,5,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step340429 : Forces 13 101 13 [3,1,0,11,7,0,5,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340430 : Forces 13 101 13 [3,1,12,11,7,0,5,0,6,9,8,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step340431 : Forces 13 101 13 [3,1,0,11,7,12,5,0,6,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step340432 : Forces 13 101 13 [3,1,0,11,7,0,5,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244383 : Forces 13 101 12 [3,1,0,11,7,0,5,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step340429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340430⟩, True.intro⟩, True.intro⟩, step340431⟩, True.intro⟩, step340432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244384 : Forces 13 101 12 [3,1,0,0,7,11,5,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step244385 : Forces 13 101 12 [3,1,0,0,7,0,5,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160066 : Forces 13 101 11 [3,1,0,0,7,0,5,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step244381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244382⟩, step244383⟩, True.intro⟩, step244384⟩, True.intro⟩, step244385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95582 : Forces 13 101 10 [3,1,0,0,7,0,5,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160066
  decide +kernel

theorem step46597 : Forces 13 101 9 [3,1,0,0,7,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step95577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95578⟩, step95579⟩, True.intro⟩, step95580⟩, True.intro⟩, step95581⟩, True.intro⟩, step95582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20382 : Forces 13 101 8 [3,1,0,0,7,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step46591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46592⟩, step46593⟩, True.intro⟩, step46594⟩, True.intro⟩, step46595⟩, True.intro⟩, step46596⟩, step46597⟩, True.intro⟩
  decide +kernel

theorem step46598 : Forces 13 101 9 [3,1,0,0,0,7,5,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step46599 : Forces 13 101 9 [3,1,8,0,0,7,5,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step46600 : Forces 13 101 9 [3,1,0,8,0,7,5,0,6,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step95583 : Forces 13 101 10 [3,1,0,0,8,7,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step95584 : Forces 13 101 10 [3,1,9,0,8,7,5,0,6,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290714830941478c41862083102),(715,p 0x32a94a4884202108),(714,p 0x325294)] ?_
  decide +kernel

theorem step95585 : Forces 13 101 10 [3,1,0,9,8,7,5,0,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step95586 : Forces 13 101 10 [3,1,0,0,8,7,5,9,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step95587 : Forces 13 101 10 [3,1,0,0,8,7,5,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step160067 : Forces 13 101 11 [3,1,0,0,8,7,5,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step160068 : Forces 13 101 11 [3,1,10,0,8,7,5,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160069 : Forces 13 101 11 [3,1,0,10,8,7,5,0,6,0,9,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x32629254941c4a0c24418820c2),(1,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step160070 : Forces 13 101 11 [3,1,0,0,8,7,5,10,6,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step399333 : Forces 13 101 14 [3,1,0,0,8,7,5,0,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step399334 : Forces 13 101 14 [3,1,13,0,8,7,5,0,6,10,9,2] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step399335 : Forces 13 101 14 [3,1,0,13,8,7,5,0,6,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step399336 : Forces 13 101 14 [3,1,0,0,8,7,5,13,6,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step340433 : Forces 13 101 13 [3,1,0,0,8,7,5,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step399333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399334⟩, step399335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244386 : Forces 13 101 12 [3,1,0,0,8,7,5,0,6,10,9,2] [] Required := by
  refine advance 5 7 ?_ step340433
  decide +kernel

theorem step160071 : Forces 13 101 11 [3,1,0,0,8,7,5,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step244386
  decide +kernel

theorem step95588 : Forces 13 101 10 [3,1,0,0,8,7,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step160067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160068⟩, step160069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160070⟩, True.intro⟩, step160071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46601 : Forces 13 101 9 [3,1,0,0,8,7,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step95583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95584⟩, step95585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95586⟩, True.intro⟩, step95587⟩, step95588⟩, True.intro⟩
  decide +kernel

theorem step46602 : Forces 13 101 9 [3,1,0,0,0,7,5,8,6,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step95589 : Forces 13 101 10 [3,1,0,0,0,7,5,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step95590 : Forces 13 101 10 [3,1,9,0,0,7,5,0,6,8,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d431692a520e29062278c41862082902),(115,p 0x3262d431692a520e25062268841842082102),(1035,p 0x3262d431692a4a0e21061e68841842082102),(1034,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step95591 : Forces 13 101 10 [3,1,0,9,0,7,5,0,6,8,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step160072 : Forces 13 101 11 [3,1,0,0,9,7,5,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step160073 : Forces 13 101 11 [3,1,10,0,9,7,5,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step160074 : Forces 13 101 11 [3,1,0,10,9,7,5,0,6,8,0,2] [] Required := by
  refine priced 50 [(1,p 0x19316a18b499310718830a4144a083c718830c2),(6,p 0x64c5a862d24c941c420c24418820c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step160075 : Forces 13 101 11 [3,1,0,0,9,7,5,10,6,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step160076 : Forces 13 101 11 [3,1,0,0,9,7,5,0,6,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95592 : Forces 13 101 10 [3,1,0,0,9,7,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step160072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160073⟩, step160074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160075⟩, True.intro⟩, True.intro⟩, step160076⟩, True.intro⟩
  decide +kernel

theorem step95593 : Forces 13 101 10 [3,1,0,0,0,7,5,9,6,8,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step95594 : Forces 13 101 10 [3,1,0,0,0,7,5,0,6,8,9,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46603 : Forces 13 101 9 [3,1,0,0,0,7,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step95589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95590⟩, step95591⟩, step95592⟩, True.intro⟩, True.intro⟩, step95593⟩, True.intro⟩, True.intro⟩, step95594⟩, True.intro⟩
  decide +kernel

theorem step95595 : Forces 13 101 10 [3,1,0,0,0,7,5,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step95596 : Forces 13 101 10 [3,1,9,0,0,7,5,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95597 : Forces 13 101 10 [3,1,0,9,0,7,5,0,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step244387 : Forces 13 101 12 [3,1,0,0,9,7,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244388 : Forces 13 101 12 [3,1,11,0,9,7,5,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399337 : Forces 13 101 14 [3,1,0,11,9,7,5,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399338 : Forces 13 101 14 [3,1,13,11,9,7,5,0,6,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step399339 : Forces 13 101 14 [3,1,0,11,9,7,5,13,6,0,8,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step399340 : Forces 13 101 14 [3,1,0,11,9,7,5,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step340434 : Forces 13 101 13 [3,1,0,11,9,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step399337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399339⟩, True.intro⟩, step399340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244389 : Forces 13 101 12 [3,1,0,11,9,7,5,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step340434
  decide +kernel

theorem step244390 : Forces 13 101 12 [3,1,0,0,9,7,5,11,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step244391 : Forces 13 101 12 [3,1,0,0,9,7,5,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step160077 : Forces 13 101 11 [3,1,0,0,9,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step244387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244388⟩, step244389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244390⟩, True.intro⟩, step244391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95598 : Forces 13 101 10 [3,1,0,0,9,7,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160077
  decide +kernel

theorem step95599 : Forces 13 101 10 [3,1,0,0,0,7,5,9,6,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95600 : Forces 13 101 10 [3,1,0,0,0,7,5,0,6,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46604 : Forces 13 101 9 [3,1,0,0,0,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step95595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95596⟩, step95597⟩, step95598⟩, True.intro⟩, True.intro⟩, step95599⟩, True.intro⟩, step95600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20383 : Forces 13 101 8 [3,1,0,0,0,7,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step46598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46599⟩, step46600⟩, step46601⟩, True.intro⟩, True.intro⟩, step46602⟩, True.intro⟩, step46603⟩, step46604⟩, True.intro⟩
  decide +kernel

theorem step20384 : Forces 13 101 8 [3,1,0,0,0,0,5,7,6,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

theorem step46605 : Forces 13 101 9 [3,1,0,0,0,0,5,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step46606 : Forces 13 101 9 [3,1,8,0,0,0,5,0,6,7,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c89e58a41852082102),(834,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step46607 : Forces 13 101 9 [3,1,0,8,0,0,5,0,6,7,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step95601 : Forces 13 101 10 [3,1,0,0,8,0,5,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95602 : Forces 13 101 10 [3,1,9,0,8,0,5,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step95603 : Forces 13 101 10 [3,1,0,9,8,0,5,0,6,7,0,2] [] Required := by
  refine priced 10003 [(476,p 0x3262d431692a520e44731439882c518828c2),(953,p 0x3262d431692a520e447314398824418820c2)] ?_
  decide +kernel

theorem step160078 : Forces 13 101 11 [3,1,0,0,8,9,5,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step160079 : Forces 13 101 11 [3,1,10,0,8,9,5,0,6,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step160080 : Forces 13 101 11 [3,1,0,10,8,9,5,0,6,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step160081 : Forces 13 101 11 [3,1,0,0,8,9,5,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step160082 : Forces 13 101 11 [3,1,0,0,8,9,5,0,6,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step95604 : Forces 13 101 10 [3,1,0,0,8,9,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step160078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160079⟩, step160080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160081⟩, True.intro⟩, True.intro⟩, step160082⟩, True.intro⟩
  decide +kernel

theorem step95605 : Forces 13 101 10 [3,1,0,0,8,0,5,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step95606 : Forces 13 101 10 [3,1,0,0,8,0,5,0,6,7,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step46608 : Forces 13 101 9 [3,1,0,0,8,0,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step95601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95602⟩, step95603⟩, True.intro⟩, step95604⟩, True.intro⟩, step95605⟩, True.intro⟩, True.intro⟩, step95606⟩, True.intro⟩
  decide +kernel

theorem step46609 : Forces 13 101 9 [3,1,0,0,0,8,5,0,6,7,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step46610 : Forces 13 101 9 [3,1,0,0,0,0,5,8,6,7,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step46611 : Forces 13 101 9 [3,1,0,0,0,0,5,0,6,7,8,2] [] Required := by
  refine priced 10000 [(556,p 0xa9483913cd24418820c2),(555,p 0x99283913cd24418820c2),(1111,p 0x990838f34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step20385 : Forces 13 101 8 [3,1,0,0,0,0,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step46605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46606⟩, step46607⟩, step46608⟩, step46609⟩, True.intro⟩, step46610⟩, True.intro⟩, True.intro⟩, step46611⟩, True.intro⟩
  decide +kernel

end Pure13L101
