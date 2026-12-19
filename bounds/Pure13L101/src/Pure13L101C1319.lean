import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8007 : Forces 13 101 7 [1,0,0,0,5,0,3,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step38371 : Forces 13 101 9 [1,6,0,0,5,0,3,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80446 : Forces 13 101 10 [1,6,8,0,5,0,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80447 : Forces 13 101 10 [1,6,8,9,5,0,3,0,4,0,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step80448 : Forces 13 101 10 [1,6,8,0,5,9,3,0,4,0,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step80449 : Forces 13 101 10 [1,6,8,0,5,0,3,9,4,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x32c98a48c520628e4c931488c41852082902),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step80450 : Forces 13 101 10 [1,6,8,0,5,0,3,0,4,9,0,2] [] Required := by
  refine priced 10002 [(595,p 0x3262d431692a520e4c831478a41852082902),(119,p 0x3262d431692a520e44731478a41852082902),(953,p 0xc98b50c5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step141120 : Forces 13 101 11 [1,6,8,0,5,0,3,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step141121 : Forces 13 101 11 [1,6,8,10,5,0,3,0,4,0,9,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step141122 : Forces 13 101 11 [1,6,8,0,5,10,3,0,4,0,9,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step141123 : Forces 13 101 11 [1,6,8,0,5,0,3,10,4,0,9,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step141124 : Forces 13 101 11 [1,6,8,0,5,0,3,0,4,10,9,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step80451 : Forces 13 101 10 [1,6,8,0,5,0,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step141120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141121⟩, True.intro⟩, step141122⟩, True.intro⟩, step141123⟩, True.intro⟩, step141124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38372 : Forces 13 101 9 [1,6,8,0,5,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80447⟩, True.intro⟩, step80448⟩, True.intro⟩, step80449⟩, True.intro⟩, step80450⟩, step80451⟩, True.intro⟩
  decide +kernel

theorem step38373 : Forces 13 101 9 [1,6,0,8,5,0,3,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492a520e4c731439882c518828c2),(1,p 0x65931492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step80452 : Forces 13 101 10 [1,6,0,0,5,8,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step80453 : Forces 13 101 10 [1,6,9,0,5,8,3,0,4,0,0,2] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step80454 : Forces 13 101 10 [1,6,0,9,5,8,3,0,4,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step80455 : Forces 13 101 10 [1,6,0,0,5,8,3,9,4,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step80456 : Forces 13 101 10 [1,6,0,0,5,8,3,0,4,9,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step80457 : Forces 13 101 10 [1,6,0,0,5,8,3,0,4,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step38374 : Forces 13 101 9 [1,6,0,0,5,8,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80453⟩, step80454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80455⟩, True.intro⟩, step80456⟩, step80457⟩, True.intro⟩
  decide +kernel

theorem step38375 : Forces 13 101 9 [1,6,0,0,5,0,3,8,4,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x659314918a40c51ca92629134518828c2)] ?_
  decide +kernel

theorem step38376 : Forces 13 101 9 [1,6,0,0,5,0,3,0,4,8,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d254a41c990628f2c518828c2),(416,p 0x64c5a862d254a41c88e628f2c418820c2),(834,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step80458 : Forces 13 101 10 [1,6,0,0,5,0,3,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218793 : Forces 13 101 12 [1,6,9,0,5,0,3,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218794 : Forces 13 101 12 [1,6,9,11,5,0,3,0,4,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step218795 : Forces 13 101 12 [1,6,9,0,5,11,3,0,4,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step218796 : Forces 13 101 12 [1,6,9,0,5,0,3,11,4,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step218797 : Forces 13 101 12 [1,6,9,0,5,0,3,0,4,11,8,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step141125 : Forces 13 101 11 [1,6,9,0,5,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step218793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218794⟩, True.intro⟩, step218795⟩, True.intro⟩, step218796⟩, True.intro⟩, step218797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80459 : Forces 13 101 10 [1,6,9,0,5,0,3,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141125
  decide +kernel

theorem step218798 : Forces 13 101 12 [1,6,0,9,5,0,3,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218799 : Forces 13 101 12 [1,6,11,9,5,0,3,0,4,0,8,2] [] Required := by
  refine priced 10002 [(682,p 0x1931492a520e4c83143988),(227,p 0x1931492a520e4473143188),(227,p 0x193149264a0e4473143188),(228,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step218800 : Forces 13 101 12 [1,6,0,9,5,11,3,0,4,0,8,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step218801 : Forces 13 101 12 [1,6,0,9,5,0,3,11,4,0,8,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step311940 : Forces 13 101 13 [1,6,0,9,5,0,3,0,4,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311941 : Forces 13 101 13 [1,6,12,9,5,0,3,0,4,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311942 : Forces 13 101 13 [1,6,0,9,5,12,3,0,4,11,8,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step311943 : Forces 13 101 13 [1,6,0,9,5,0,3,12,4,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step218802 : Forces 13 101 12 [1,6,0,9,5,0,3,0,4,11,8,2] [] Required := by
  refine splitGap ?_ step311940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311941⟩, True.intro⟩, True.intro⟩, step311942⟩, True.intro⟩, step311943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141126 : Forces 13 101 11 [1,6,0,9,5,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step218798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218799⟩, True.intro⟩, True.intro⟩, step218800⟩, True.intro⟩, step218801⟩, True.intro⟩, step218802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80460 : Forces 13 101 10 [1,6,0,9,5,0,3,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141126
  decide +kernel

theorem step218803 : Forces 13 101 12 [1,6,0,0,5,9,3,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step218804 : Forces 13 101 12 [1,6,11,0,5,9,3,0,4,0,8,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step218805 : Forces 13 101 12 [1,6,0,11,5,9,3,0,4,0,8,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a49931071483094144a083c718838c2),(454,p 0x3262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step218806 : Forces 13 101 12 [1,6,0,0,5,9,3,11,4,0,8,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step218807 : Forces 13 101 12 [1,6,0,0,5,9,3,0,4,11,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step141127 : Forces 13 101 11 [1,6,0,0,5,9,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step218803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218804⟩, step218805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218806⟩, True.intro⟩, step218807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80461 : Forces 13 101 10 [1,6,0,0,5,9,3,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141127
  decide +kernel

theorem step80462 : Forces 13 101 10 [1,6,0,0,5,0,3,9,4,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step80463 : Forces 13 101 10 [1,6,0,0,5,0,3,0,4,9,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step38377 : Forces 13 101 9 [1,6,0,0,5,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step80458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80459⟩, step80460⟩, True.intro⟩, step80461⟩, True.intro⟩, step80462⟩, True.intro⟩, step80463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17234 : Forces 13 101 8 [1,6,0,0,5,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step38371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38372⟩, step38373⟩, True.intro⟩, step38374⟩, True.intro⟩, step38375⟩, True.intro⟩, step38376⟩, step38377⟩, True.intro⟩
  decide +kernel

theorem step8008 : Forces 13 101 7 [1,6,0,0,5,0,3,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17234
  decide +kernel

theorem step17235 : Forces 13 101 8 [1,0,6,0,5,0,3,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step80464 : Forces 13 101 10 [1,7,6,0,5,0,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80465 : Forces 13 101 10 [1,7,6,9,5,0,3,0,4,0,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step80466 : Forces 13 101 10 [1,7,6,0,5,9,3,0,4,0,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step80467 : Forces 13 101 10 [1,7,6,0,5,0,3,9,4,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step80468 : Forces 13 101 10 [1,7,6,0,5,0,3,0,4,9,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step141128 : Forces 13 101 11 [1,7,6,0,5,0,3,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step141129 : Forces 13 101 11 [1,7,6,10,5,0,3,0,4,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step141130 : Forces 13 101 11 [1,7,6,0,5,10,3,0,4,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step141131 : Forces 13 101 11 [1,7,6,0,5,0,3,10,4,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step141132 : Forces 13 101 11 [1,7,6,0,5,0,3,0,4,10,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step80469 : Forces 13 101 10 [1,7,6,0,5,0,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step141128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141129⟩, True.intro⟩, step141130⟩, True.intro⟩, step141131⟩, True.intro⟩, step141132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38378 : Forces 13 101 9 [1,7,6,0,5,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80465⟩, True.intro⟩, step80466⟩, True.intro⟩, step80467⟩, True.intro⟩, step80468⟩, step80469⟩, True.intro⟩
  decide +kernel

theorem step17236 : Forces 13 101 8 [1,7,6,0,5,0,3,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step38378
  decide +kernel

theorem step17237 : Forces 13 101 8 [1,0,6,7,5,0,3,0,4,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step17238 : Forces 13 101 8 [1,0,6,0,5,7,3,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step17239 : Forces 13 101 8 [1,0,6,0,5,0,3,7,4,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step17240 : Forces 13 101 8 [1,0,6,0,5,0,3,0,4,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step38379 : Forces 13 101 9 [1,0,6,0,5,0,3,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step38380 : Forces 13 101 9 [1,8,6,0,5,0,3,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38381 : Forces 13 101 9 [1,0,6,8,5,0,3,0,4,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x19314932620e44831441881cc3162882),(2,p 0xc98a493250722398a1cc4162882),(1,p 0x64a524992838f1cc5162882)] ?_
  decide +kernel

theorem step38382 : Forces 13 101 9 [1,0,6,0,5,8,3,0,4,0,7,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492a520e250612828f1c83162882),(666,p 0xc98a493250710830b10830e1882),(667,p 0x294a0a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step38383 : Forces 13 101 9 [1,0,6,0,5,0,3,8,4,0,7,2] [] Required := by
  refine priced 9996 [(98,p 0x19314918a40c51cc98629320831e3882),(686,p 0x19314918a40c51c992628f1883162882),(1569,p 0xa1082)] ?_
  decide +kernel

theorem step38384 : Forces 13 101 9 [1,0,6,0,5,0,3,0,4,8,7,2] [] Required := by
  refine priced 10004 [(313,p 0x64c41c890628f1483162882),(625,p 0x4c941c78e628f14830e1882),(312,p 0x4c941c78e628b14830e1882),(625,p 0x4c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step17241 : Forces 13 101 8 [1,0,6,0,5,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step38379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38380⟩, True.intro⟩, step38381⟩, True.intro⟩, step38382⟩, True.intro⟩, step38383⟩, True.intro⟩, step38384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8009 : Forces 13 101 7 [1,0,6,0,5,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step17235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17236⟩, True.intro⟩, step17237⟩, True.intro⟩, step17238⟩, True.intro⟩, step17239⟩, True.intro⟩, step17240⟩, step17241⟩, True.intro⟩
  decide +kernel

theorem step8010 : Forces 13 101 7 [1,0,0,6,5,0,3,0,4,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step8011 : Forces 13 101 7 [1,0,0,0,5,6,3,0,4,0,0,2] [] Required := by
  refine priced 9998 [(588,p 0xcb2629264c41c520c29052279e3882),(98,p 0x1954a52438e1882),(785,p 0x1954a52438a1082),(98,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8012 : Forces 13 101 7 [1,0,0,0,5,0,3,6,4,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8013 : Forces 13 101 7 [1,0,0,0,5,0,3,0,4,6,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step17242 : Forces 13 101 8 [1,0,0,0,5,0,3,0,4,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step17243 : Forces 13 101 8 [1,7,0,0,5,0,3,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step80470 : Forces 13 101 10 [1,0,7,0,5,0,3,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218808 : Forces 13 101 12 [1,9,7,0,5,0,3,0,4,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218809 : Forces 13 101 12 [1,9,7,11,5,0,3,0,4,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step218810 : Forces 13 101 12 [1,9,7,0,5,11,3,0,4,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step218811 : Forces 13 101 12 [1,9,7,0,5,0,3,11,4,0,6,2] [] Required := by
  refine priced 5003 [(59,p 0xc98a48c520628e54931488e41852082902),(235,p 0xc98a48c520628e4c931488e41852082902),(59,p 0xc98a48c520628e4c931478a41852082902),(59,p 0xc98a48c520628e4c831478a41852082902)] ?_
  decide +kernel

theorem step218812 : Forces 13 101 12 [1,9,7,0,5,0,3,0,4,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step141133 : Forces 13 101 11 [1,9,7,0,5,0,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step218808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218809⟩, True.intro⟩, step218810⟩, True.intro⟩, step218811⟩, True.intro⟩, step218812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80471 : Forces 13 101 10 [1,9,7,0,5,0,3,0,4,0,6,2] [] Required := by
  refine advance 0 2 ?_ step141133
  decide +kernel

theorem step80472 : Forces 13 101 10 [1,0,7,9,5,0,3,0,4,0,6,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step141134 : Forces 13 101 11 [1,0,7,0,5,9,3,0,4,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141135 : Forces 13 101 11 [1,10,7,0,5,9,3,0,4,0,6,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step141136 : Forces 13 101 11 [1,0,7,10,5,9,3,0,4,0,6,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step141137 : Forces 13 101 11 [1,0,7,0,5,9,3,10,4,0,6,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step141138 : Forces 13 101 11 [1,0,7,0,5,9,3,0,4,10,6,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step80473 : Forces 13 101 10 [1,0,7,0,5,9,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step141134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141135⟩, True.intro⟩, step141136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141137⟩, True.intro⟩, step141138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80474 : Forces 13 101 10 [1,0,7,0,5,0,3,9,4,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c992628f1883162882),(513,p 0x294a10630910830e1882),(256,p 0x14a50910830e1882)] ?_
  decide +kernel

theorem step80475 : Forces 13 101 10 [1,0,7,0,5,0,3,0,4,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38385 : Forces 13 101 9 [1,0,7,0,5,0,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step80470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80471⟩, True.intro⟩, step80472⟩, True.intro⟩, step80473⟩, True.intro⟩, step80474⟩, True.intro⟩, step80475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17244 : Forces 13 101 8 [1,0,7,0,5,0,3,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38385
  decide +kernel

theorem step17245 : Forces 13 101 8 [1,0,0,7,5,0,3,0,4,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x32629264c41c99262873107962882),(555,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step17246 : Forces 13 101 8 [1,0,0,0,5,7,3,0,4,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x32629264c41c620c31052679e3882),(667,p 0xc98a49325071e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step17247 : Forces 13 101 8 [1,0,0,0,5,0,3,7,4,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0x326292314818a39324c5227962882),(166,p 0x326292314818a39324c5165962882),(1167,p 0x38a1082)] ?_
  decide +kernel

theorem step17248 : Forces 13 101 8 [1,0,0,0,5,0,3,0,4,7,6,2] [] Required := by
  refine priced 10003 [(380,p 0xc98839324c51e7962882),(126,p 0xa92838f1cc51e5962882),(633,p 0x992838f1cc51a58e1882),(507,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step8014 : Forces 13 101 7 [1,0,0,0,5,0,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step17242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17243⟩, step17244⟩, step17245⟩, True.intro⟩, step17246⟩, True.intro⟩, step17247⟩, True.intro⟩, step17248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3102 : Forces 13 101 6 [1,0,0,0,5,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step8007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8008⟩, step8009⟩, step8010⟩, True.intro⟩, step8011⟩, True.intro⟩, step8012⟩, True.intro⟩, step8013⟩, step8014⟩, True.intro⟩
  decide +kernel

theorem step8015 : Forces 13 101 7 [1,0,0,0,0,5,3,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92838941889e5962882),(1,p 0x1964c524992838841879a4922082),(1,p 0x3262944c841c69638e1882)] ?_
  decide +kernel

theorem step80476 : Forces 13 101 10 [1,6,0,0,0,5,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step141139 : Forces 13 101 11 [1,6,9,0,0,5,3,0,4,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step141140 : Forces 13 101 11 [1,6,9,10,0,5,3,0,4,0,0,2] [] Required := by
  refine priced 10003 [(323,p 0x32c98a49529071483111ca40e51852882942),(322,p 0x6593149264a0e25061e3148),(645,p 0x6593149264a0e21061e3148),(323,p 0x6592949264a0e21061e2948)] ?_
  decide +kernel

theorem step141141 : Forces 13 101 11 [1,6,9,0,10,5,3,0,4,0,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141142 : Forces 13 101 11 [1,6,9,0,0,5,3,10,4,0,0,2] [] Required := by
  refine priced 101 [(2,p 0x32c98a48c520628e31462a99041872083902),(10,p 0x65931491e68841842082102),(3,p 0x65729491e2108)] ?_
  decide +kernel

theorem step141143 : Forces 13 101 11 [1,6,9,0,0,5,3,0,4,10,0,2] [] Required := by
  refine priced 10001 [(263,p 0x3262d431692a520e25062278a41842082102),(263,p 0x3262d431692a520e25061e78a41842082102),(790,p 0x3262d431692a4a0e25061e68841842082102),(1052,p 0x316b1a2108)] ?_
  decide +kernel

theorem step218813 : Forces 13 101 12 [1,6,9,0,0,5,3,0,4,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step218814 : Forces 13 101 12 [1,6,9,11,0,5,3,0,4,0,10,2] [] Required := by
  refine priced 16 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e2948)] ?_
  decide +kernel

theorem step218815 : Forces 13 101 12 [1,6,9,0,11,5,3,0,4,0,10,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step218816 : Forces 13 101 12 [1,6,9,0,0,5,3,11,4,0,10,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step218817 : Forces 13 101 12 [1,6,9,0,0,5,3,0,4,11,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step141144 : Forces 13 101 11 [1,6,9,0,0,5,3,0,4,0,10,2] [] Required := by
  refine splitGap ?_ step218813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218814⟩, step218815⟩, True.intro⟩, True.intro⟩, step218816⟩, True.intro⟩, step218817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80477 : Forces 13 101 10 [1,6,9,0,0,5,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step141139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141140⟩, step141141⟩, True.intro⟩, True.intro⟩, step141142⟩, True.intro⟩, step141143⟩, step141144⟩, True.intro⟩
  decide +kernel

theorem step80478 : Forces 13 101 10 [1,6,0,9,0,5,3,0,4,0,0,2] [] Required := by
  refine priced 9994 [(217,p 0x659314932620e31062a494844718838c2),(1087,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80479 : Forces 13 101 10 [1,6,0,0,9,5,3,0,4,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x659314932620e31061482913c718838c2),(1,p 0x32c98a493250712830f2c418820c2),(3,p 0x64a52818c6)] ?_
  decide +kernel

theorem step80480 : Forces 13 101 10 [1,6,0,0,0,5,3,9,4,0,0,2] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step80481 : Forces 13 101 10 [1,6,0,0,0,5,3,0,4,9,0,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254941c4a0c3cf24418820c2),(714,p 0x18b58629418c6)] ?_
  decide +kernel

theorem step141145 : Forces 13 101 11 [1,6,0,0,0,5,3,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step141146 : Forces 13 101 11 [1,6,10,0,0,5,3,0,4,0,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step141147 : Forces 13 101 11 [1,6,0,10,0,5,3,0,4,0,9,2] [] Required := by
  refine priced 9999 [(313,p 0x1931492a4a0e250622394834418820c2),(312,p 0x1931492a4a0e250622394824418820c2),(313,p 0x193149264a0e25061e394824418820c2),(624,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step141148 : Forces 13 101 11 [1,6,0,0,10,5,3,0,4,0,9,2] [] Required := by
  refine priced 10010 [(313,p 0x19314932620e31061482933c718838c2),(625,p 0xc98a493250712830f24418820c2),(1249,p 0xa52818c6)] ?_
  decide +kernel

theorem step141149 : Forces 13 101 11 [1,6,0,0,0,5,3,10,4,0,9,2] [] Required := by
  refine priced 10 [(1,p 0x3262923cd24418820c2),(1,p 0x3252923cb24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step141150 : Forces 13 101 11 [1,6,0,0,0,5,3,0,4,10,9,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cf24418820c2),(1,p 0x26420e3cb24318818c2)] ?_
  decide +kernel

theorem step80482 : Forces 13 101 10 [1,6,0,0,0,5,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step141145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141146⟩, step141147⟩, step141148⟩, True.intro⟩, True.intro⟩, step141149⟩, True.intro⟩, step141150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38386 : Forces 13 101 9 [1,6,0,0,0,5,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80477⟩, step80478⟩, step80479⟩, True.intro⟩, True.intro⟩, step80480⟩, True.intro⟩, step80481⟩, step80482⟩, True.intro⟩
  decide +kernel

theorem step17249 : Forces 13 101 8 [1,6,0,0,0,5,3,0,4,0,0,2] [] Required := by
  refine advance 5 7 ?_ step38386
  decide +kernel

theorem step8016 : Forces 13 101 7 [1,6,0,0,0,5,3,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17249
  decide +kernel

theorem step17250 : Forces 13 101 8 [1,0,6,0,0,5,3,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step17251 : Forces 13 101 8 [1,7,6,0,0,5,3,0,4,0,0,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step17252 : Forces 13 101 8 [1,0,6,7,0,5,3,0,4,0,0,2] [] Required := by
  refine priced 10002 [(566,p 0x65931492a4a0e25061e39481ca3122082),(94,p 0x32c98a493250712830f18a4122082),(868,p 0x32c98a493250710830f18a4122082),(95,p 0xcaa52924c941c420c14a5122082),(37,p 0x6552949264a0e21060a1082),(95,p 0x316b264a0e21060a1082)] ?_
  decide +kernel

theorem step17253 : Forces 13 101 8 [1,0,6,0,7,5,3,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step17254 : Forces 13 101 8 [1,0,6,0,0,5,3,7,4,0,0,2] [] Required := by
  refine priced 10005 [(323,p 0x3262d4314918a40c51c628c55120831e3882),(161,p 0x3262d4314918a40a51c528c44f1883162882),(564,p 0xc98b50a524529034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step17255 : Forces 13 101 8 [1,0,6,0,0,5,3,0,4,7,0,2] [] Required := by
  refine priced 10003 [(278,p 0x64c5a862d264c41c620c54f1c831e3882),(833,p 0x64c5a862d24c941c420c3cd1083122082),(278,p 0x3262d4316926420e3c910830e1882)] ?_
  decide +kernel

theorem step17256 : Forces 13 101 8 [1,0,6,0,0,5,3,0,4,0,7,2] [] Required := by
  refine priced 10000 [(119,p 0x32629264c41c620c4d11c831e3882),(615,p 0x3262924c941c4a0c3cf1483122082),(397,p 0x3262924c941c4a0c3cb1083122082),(357,p 0x3262924c941c420c3cb10830e1882),(536,p 0x14a50a1082)] ?_
  decide +kernel

theorem step8017 : Forces 13 101 7 [1,0,6,0,0,5,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step17250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17251⟩, True.intro⟩, step17252⟩, step17253⟩, True.intro⟩, True.intro⟩, step17254⟩, True.intro⟩, step17255⟩, step17256⟩, True.intro⟩
  decide +kernel

theorem step8018 : Forces 13 101 7 [1,0,0,6,0,5,3,0,4,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step8019 : Forces 13 101 7 [1,0,0,0,6,5,3,0,4,0,0,2] [] Required := by
  refine priced 9998 [(588,p 0xcb2629264c41c520c29052279e3882),(98,p 0x1954a52438e1882),(785,p 0x1954a52438a1082),(98,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8020 : Forces 13 101 7 [1,0,0,0,0,5,3,6,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a48c52089e5962882),(1,p 0x1964c52479a4922082),(1,p 0x64c52869638e1882)] ?_
  decide +kernel

theorem step8021 : Forces 13 101 7 [1,0,0,0,0,5,3,0,4,6,0,2] [] Required := by
  refine priced 10001 [(191,p 0xc98b50c5a4c98838c418aa279e3882),(319,p 0xc98b50c5a4a94838941879e4922082),(700,p 0xc98b50c5a4992838841879a4922082),(319,p 0x19316a16b48842079238e1882),(159,p 0xa1082)] ?_
  decide +kernel

theorem step8022 : Forces 13 101 7 [1,0,0,0,0,5,3,0,4,0,6,2] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step3103 : Forces 13 101 6 [1,0,0,0,0,5,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step8015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8016⟩, step8017⟩, step8018⟩, step8019⟩, True.intro⟩, True.intro⟩, step8020⟩, True.intro⟩, step8021⟩, step8022⟩, True.intro⟩
  decide +kernel

theorem step3104 : Forces 13 101 6 [1,0,0,0,0,0,3,5,4,0,0,2] [] Required := by
  refine priced 10002 [(364,p 0x1964c52462903147329a27962882),(181,p 0x1964c524629031472a99e5962882),(61,p 0xcb2629231482689e5962882),(182,p 0xcb2629231482689e5922082),(848,p 0xc5ac59238e1882)] ?_
  decide +kernel

theorem step3105 : Forces 13 101 6 [1,0,0,0,0,0,3,0,4,5,0,2] [] Required := by
  refine priced 10002 [(254,p 0x19316a18b49931072a99e7962882),(355,p 0x19316a18b49529072279e5922082),(76,p 0x19316a18b49529071e79e5922082),(356,p 0x19316a18b49325071e79a4922082),(456,p 0x19316a18b49325071e79648e1882),(77,p 0x3c529438e1882)] ?_
  decide +kernel

theorem step8023 : Forces 13 101 7 [1,0,0,0,0,0,3,0,4,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step8024 : Forces 13 101 7 [1,6,0,0,0,0,3,0,4,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

end Pure13L101
