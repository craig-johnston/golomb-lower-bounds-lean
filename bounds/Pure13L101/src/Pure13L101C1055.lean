import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34508 : Forces 13 101 9 [1,0,3,0,5,0,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step133105 : Forces 13 101 11 [1,8,3,0,5,0,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step133106 : Forces 13 101 11 [1,8,3,10,5,0,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step133107 : Forces 13 101 11 [1,8,3,0,5,10,0,0,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1931492a990730739468c41852082902),(3,p 0x294a2239ce),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step376262 : Forces 13 101 14 [1,8,3,0,5,0,10,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step376263 : Forces 13 101 14 [1,8,3,13,5,0,10,0,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step417641 : Forces 13 101 15 [1,8,3,0,5,13,10,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417642 : Forces 13 101 15 [1,8,3,14,5,13,10,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438287 : Forces 13 101 16 [1,8,3,0,5,13,10,14,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438288 : Forces 13 101 16 [1,8,3,15,5,13,10,14,7,0,4,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step438289 : Forces 13 101 16 [1,8,3,0,5,13,10,14,7,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step417643 : Forces 13 101 15 [1,8,3,0,5,13,10,14,7,0,4,2] [] Required := by
  refine splitGap ?_ step438287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417644 : Forces 13 101 15 [1,8,3,0,5,13,10,0,7,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step376264 : Forces 13 101 14 [1,8,3,0,5,13,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step417641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417643⟩, True.intro⟩, step417644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417645 : Forces 13 101 15 [1,8,3,0,5,0,10,13,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417646 : Forces 13 101 15 [1,8,3,14,5,0,10,13,7,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step438290 : Forces 13 101 16 [1,8,3,0,5,14,10,13,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438291 : Forces 13 101 16 [1,8,3,15,5,14,10,13,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step438292 : Forces 13 101 16 [1,8,3,0,5,14,10,13,7,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step417647 : Forces 13 101 15 [1,8,3,0,5,14,10,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step438290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417648 : Forces 13 101 15 [1,8,3,0,5,0,10,13,7,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step376265 : Forces 13 101 14 [1,8,3,0,5,0,10,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step417645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417646⟩, True.intro⟩, step417647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376266 : Forces 13 101 14 [1,8,3,0,5,0,10,0,7,13,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step301593 : Forces 13 101 13 [1,8,3,0,5,0,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step376262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376263⟩, True.intro⟩, step376264⟩, True.intro⟩, step376265⟩, True.intro⟩, step376266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209358 : Forces 13 101 12 [1,8,3,0,5,0,10,0,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301593
  decide +kernel

theorem step133108 : Forces 13 101 11 [1,8,3,0,5,0,10,0,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209358
  decide +kernel

theorem step376267 : Forces 13 101 14 [1,8,3,0,5,0,0,10,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step376268 : Forces 13 101 14 [1,8,3,13,5,0,0,10,7,0,4,2] [] Required := by
  refine priced 10003 [(556,p 0x32629231482699062863103186),(555,p 0x64c5249a2398a),(556,p 0xc52889e398a)] ?_
  decide +kernel

theorem step376269 : Forces 13 101 14 [1,8,3,0,5,13,0,10,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520990730739468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step417649 : Forces 13 101 15 [1,8,3,0,5,0,13,10,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417650 : Forces 13 101 15 [1,8,3,14,5,0,13,10,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438293 : Forces 13 101 16 [1,8,3,0,5,14,13,10,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438294 : Forces 13 101 16 [1,8,3,15,5,14,13,10,7,0,4,2] [] Required := by
  refine collision 2 5 6 8 23 ?_
  decide +kernel

theorem step438295 : Forces 13 101 16 [1,8,3,0,5,14,13,10,7,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step417651 : Forces 13 101 15 [1,8,3,0,5,14,13,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step438293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417652 : Forces 13 101 15 [1,8,3,0,5,0,13,10,7,14,4,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902)] ?_
  decide +kernel

theorem step376270 : Forces 13 101 14 [1,8,3,0,5,0,13,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step417649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417650⟩, True.intro⟩, step417651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376271 : Forces 13 101 14 [1,8,3,0,5,0,0,10,7,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step301594 : Forces 13 101 13 [1,8,3,0,5,0,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step376267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376268⟩, True.intro⟩, step376269⟩, step376270⟩, True.intro⟩, True.intro⟩, step376271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209359 : Forces 13 101 12 [1,8,3,0,5,0,0,10,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301594
  decide +kernel

theorem step133109 : Forces 13 101 11 [1,8,3,0,5,0,0,10,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209359
  decide +kernel

theorem step133110 : Forces 13 101 11 [1,8,3,0,5,0,0,0,7,10,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step73642 : Forces 13 101 10 [1,8,3,0,5,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step133105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133106⟩, True.intro⟩, step133107⟩, step133108⟩, step133109⟩, True.intro⟩, step133110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34509 : Forces 13 101 9 [1,8,3,0,5,0,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73642
  decide +kernel

theorem step34510 : Forces 13 101 9 [1,0,3,8,5,0,0,0,7,0,4,2] [] Required := by
  refine priced 10002 [(179,p 0x3262926534c8314398818c3162882),(516,p 0x193149329a6418a1cc4162882),(22,p 0x193149329a2398a18c4162882),(180,p 0x193149269a2398a18c4162882),(269,p 0x193149269a2398a18c4122082),(22,p 0x1931492699e318a18c4122082),(157,p 0x1929492689e318a18c4122082),(23,p 0x3252924d118c6122082)] ?_
  decide +kernel

theorem step73643 : Forces 13 101 10 [1,0,3,0,5,8,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step73644 : Forces 13 101 10 [1,9,3,0,5,8,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step73645 : Forces 13 101 10 [1,0,3,9,5,8,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step133111 : Forces 13 101 11 [1,0,3,0,5,8,9,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133112 : Forces 13 101 11 [1,10,3,0,5,8,9,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step133113 : Forces 13 101 11 [1,0,3,10,5,8,9,0,7,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step133114 : Forces 13 101 11 [1,0,3,0,5,8,9,10,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step133115 : Forces 13 101 11 [1,0,3,0,5,8,9,0,7,10,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step73646 : Forces 13 101 10 [1,0,3,0,5,8,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step133111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133112⟩, True.intro⟩, step133113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133114⟩, True.intro⟩, step133115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133116 : Forces 13 101 11 [1,0,3,0,5,8,0,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133117 : Forces 13 101 11 [1,10,3,0,5,8,0,9,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step133118 : Forces 13 101 11 [1,0,3,10,5,8,0,9,7,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step209360 : Forces 13 101 12 [1,0,3,0,5,8,10,9,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step449843 : Forces 13 101 18 [1,11,3,0,5,8,10,9,7,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449844 : Forces 13 101 18 [1,11,3,17,5,8,10,9,7,0,4,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step449845 : Forces 13 101 18 [1,11,3,0,5,8,10,9,7,17,4,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step446513 : Forces 13 101 17 [1,11,3,0,5,8,10,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step449843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438296 : Forces 13 101 16 [1,11,3,0,5,8,10,9,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446513
  decide +kernel

theorem step417653 : Forces 13 101 15 [1,11,3,0,5,8,10,9,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step438296
  decide +kernel

theorem step376272 : Forces 13 101 14 [1,11,3,0,5,8,10,9,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step417653
  decide +kernel

theorem step301595 : Forces 13 101 13 [1,11,3,0,5,8,10,9,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step376272
  decide +kernel

theorem step209361 : Forces 13 101 12 [1,11,3,0,5,8,10,9,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step301595
  decide +kernel

theorem step209362 : Forces 13 101 12 [1,0,3,11,5,8,10,9,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step209363 : Forces 13 101 12 [1,0,3,0,5,8,10,9,7,11,4,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step133119 : Forces 13 101 11 [1,0,3,0,5,8,10,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step209360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209361⟩, True.intro⟩, step209362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133120 : Forces 13 101 11 [1,0,3,0,5,8,0,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73647 : Forces 13 101 10 [1,0,3,0,5,8,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step133116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133117⟩, True.intro⟩, step133118⟩, True.intro⟩, True.intro⟩, step133119⟩, True.intro⟩, True.intro⟩, step133120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73648 : Forces 13 101 10 [1,0,3,0,5,8,0,0,7,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step34511 : Forces 13 101 9 [1,0,3,0,5,8,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step73643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73644⟩, True.intro⟩, step73645⟩, True.intro⟩, True.intro⟩, step73646⟩, step73647⟩, True.intro⟩, step73648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73649 : Forces 13 101 10 [1,0,3,0,5,0,8,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209364 : Forces 13 101 12 [1,9,3,0,5,0,8,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209365 : Forces 13 101 12 [1,9,3,11,5,0,8,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417654 : Forces 13 101 15 [1,9,3,0,5,11,8,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417655 : Forces 13 101 15 [1,9,3,14,5,11,8,0,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step438297 : Forces 13 101 16 [1,9,3,0,5,11,8,14,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438298 : Forces 13 101 16 [1,9,3,15,5,11,8,14,7,0,4,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step438299 : Forces 13 101 16 [1,9,3,0,5,11,8,14,7,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step417656 : Forces 13 101 15 [1,9,3,0,5,11,8,14,7,0,4,2] [] Required := by
  refine splitGap ?_ step438297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438300 : Forces 13 101 16 [1,9,3,0,5,11,8,0,7,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step438301 : Forces 13 101 16 [1,9,3,15,5,11,8,0,7,14,4,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step449846 : Forces 13 101 18 [1,9,3,0,5,11,8,15,7,14,4,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449847 : Forces 13 101 18 [1,9,3,17,5,11,8,15,7,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step446514 : Forces 13 101 17 [1,9,3,0,5,11,8,15,7,14,4,2] [] Required := by
  refine splitGap ?_ step449846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438302 : Forces 13 101 16 [1,9,3,0,5,11,8,15,7,14,4,2] [] Required := by
  refine advance 4 6 ?_ step446514
  decide +kernel

theorem step417657 : Forces 13 101 15 [1,9,3,0,5,11,8,0,7,14,4,2] [] Required := by
  refine splitGap ?_ step438300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376273 : Forces 13 101 14 [1,9,3,0,5,11,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step417654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417656⟩, True.intro⟩, step417657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301596 : Forces 13 101 13 [1,9,3,0,5,11,8,0,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376273
  decide +kernel

theorem step209366 : Forces 13 101 12 [1,9,3,0,5,11,8,0,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301596
  decide +kernel

theorem step417658 : Forces 13 101 15 [1,9,3,0,5,0,8,11,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417659 : Forces 13 101 15 [1,9,3,14,5,0,8,11,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step417660 : Forces 13 101 15 [1,9,3,0,5,14,8,11,7,0,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step417661 : Forces 13 101 15 [1,9,3,0,5,0,8,11,7,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step376274 : Forces 13 101 14 [1,9,3,0,5,0,8,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step417658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417659⟩, True.intro⟩, step417660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301597 : Forces 13 101 13 [1,9,3,0,5,0,8,11,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376274
  decide +kernel

theorem step209367 : Forces 13 101 12 [1,9,3,0,5,0,8,11,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301597
  decide +kernel

theorem step209368 : Forces 13 101 12 [1,9,3,0,5,0,8,0,7,11,4,2] [] Required := by
  refine priced 10002 [(312,p 0x2a4a0e3c731458a41842082102),(313,p 0x26420e3c731458a41842082102),(313,p 0x26420e3c631458a41842082102),(2187,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step133121 : Forces 13 101 11 [1,9,3,0,5,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step209364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209365⟩, True.intro⟩, step209366⟩, True.intro⟩, step209367⟩, True.intro⟩, step209368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73650 : Forces 13 101 10 [1,9,3,0,5,0,8,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133121
  decide +kernel

theorem step73651 : Forces 13 101 10 [1,0,3,9,5,0,8,0,7,0,4,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step133122 : Forces 13 101 11 [1,0,3,0,5,9,8,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133123 : Forces 13 101 11 [1,10,3,0,5,9,8,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step133124 : Forces 13 101 11 [1,0,3,10,5,9,8,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step133125 : Forces 13 101 11 [1,0,3,0,5,9,8,10,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step133126 : Forces 13 101 11 [1,0,3,0,5,9,8,0,7,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step73652 : Forces 13 101 10 [1,0,3,0,5,9,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step133122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133123⟩, True.intro⟩, step133124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133125⟩, True.intro⟩, step133126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133127 : Forces 13 101 11 [1,0,3,0,5,0,8,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step301598 : Forces 13 101 13 [1,10,3,0,5,0,8,9,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step301599 : Forces 13 101 13 [1,10,3,12,5,0,8,9,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step301600 : Forces 13 101 13 [1,10,3,0,5,12,8,9,7,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step301601 : Forces 13 101 13 [1,10,3,0,5,0,8,9,7,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step209369 : Forces 13 101 12 [1,10,3,0,5,0,8,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step301598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301599⟩, True.intro⟩, step301600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133128 : Forces 13 101 11 [1,10,3,0,5,0,8,9,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209369
  decide +kernel

theorem step133129 : Forces 13 101 11 [1,0,3,10,5,0,8,9,7,0,4,2] [] Required := by
  refine priced 10001 [(268,p 0x64c52462904c831439881cc3162882),(357,p 0x326292314826418a1cc4162882),(268,p 0x326292294826418a1cc4162882),(357,p 0x19314914a40f1cc5162882)] ?_
  decide +kernel

theorem step209370 : Forces 13 101 12 [1,0,3,0,5,10,8,9,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209371 : Forces 13 101 12 [1,11,3,0,5,10,8,9,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step209372 : Forces 13 101 12 [1,0,3,11,5,10,8,9,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step209373 : Forces 13 101 12 [1,0,3,0,5,10,8,9,7,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step133130 : Forces 13 101 11 [1,0,3,0,5,10,8,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step209370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209371⟩, True.intro⟩, step209372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133131 : Forces 13 101 11 [1,0,3,0,5,0,8,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73653 : Forces 13 101 10 [1,0,3,0,5,0,8,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step133127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133128⟩, True.intro⟩, step133129⟩, True.intro⟩, step133130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73654 : Forces 13 101 10 [1,0,3,0,5,0,8,0,7,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34512 : Forces 13 101 9 [1,0,3,0,5,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step73649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73650⟩, True.intro⟩, step73651⟩, True.intro⟩, step73652⟩, True.intro⟩, step73653⟩, True.intro⟩, step73654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73655 : Forces 13 101 10 [1,0,3,0,5,0,0,8,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step209374 : Forces 13 101 12 [1,9,3,0,5,0,0,8,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step209375 : Forces 13 101 12 [1,9,3,11,5,0,0,8,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step417662 : Forces 13 101 15 [1,9,3,0,5,11,0,8,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417663 : Forces 13 101 15 [1,9,3,14,5,11,0,8,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449848 : Forces 13 101 18 [1,9,3,0,5,11,14,8,7,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449849 : Forces 13 101 18 [1,9,3,17,5,11,14,8,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step449850 : Forces 13 101 18 [1,9,3,0,5,11,14,8,7,17,4,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step446515 : Forces 13 101 17 [1,9,3,0,5,11,14,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step449848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438303 : Forces 13 101 16 [1,9,3,0,5,11,14,8,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step446515
  decide +kernel

theorem step417664 : Forces 13 101 15 [1,9,3,0,5,11,14,8,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438303
  decide +kernel

theorem step417665 : Forces 13 101 15 [1,9,3,0,5,11,0,8,7,14,4,2] [] Required := by
  refine priced 10 [(1,p 0x992730839468c41852082902),(2,p 0x39ce)] ?_
  decide +kernel

theorem step376275 : Forces 13 101 14 [1,9,3,0,5,11,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step417662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417663⟩, True.intro⟩, True.intro⟩, step417664⟩, True.intro⟩, True.intro⟩, step417665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301602 : Forces 13 101 13 [1,9,3,0,5,11,0,8,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376275
  decide +kernel

theorem step209376 : Forces 13 101 12 [1,9,3,0,5,11,0,8,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301602
  decide +kernel

theorem step417666 : Forces 13 101 15 [1,9,3,0,5,0,11,8,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417667 : Forces 13 101 15 [1,9,3,14,5,0,11,8,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step417668 : Forces 13 101 15 [1,9,3,0,5,14,11,8,7,0,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step417669 : Forces 13 101 15 [1,9,3,0,5,0,11,8,7,14,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x44731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step376276 : Forces 13 101 14 [1,9,3,0,5,0,11,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step417666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417667⟩, True.intro⟩, step417668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301603 : Forces 13 101 13 [1,9,3,0,5,0,11,8,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376276
  decide +kernel

theorem step209377 : Forces 13 101 12 [1,9,3,0,5,0,11,8,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301603
  decide +kernel

theorem step209378 : Forces 13 101 12 [1,9,3,0,5,0,0,8,7,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step133132 : Forces 13 101 11 [1,9,3,0,5,0,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step209374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209375⟩, True.intro⟩, step209376⟩, step209377⟩, True.intro⟩, True.intro⟩, step209378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73656 : Forces 13 101 10 [1,9,3,0,5,0,0,8,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133132
  decide +kernel

theorem step73657 : Forces 13 101 10 [1,0,3,9,5,0,0,8,7,0,4,2] [] Required := by
  refine priced 10001 [(164,p 0x19314918a4134c8314398818c31a3082),(869,p 0xc98a48c5209a6418a1cc4162882),(70,p 0x64c52452904cf18c5162882),(212,p 0x529420e70e1882)] ?_
  decide +kernel

theorem step133133 : Forces 13 101 11 [1,0,3,0,5,9,0,8,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133134 : Forces 13 101 11 [1,10,3,0,5,9,0,8,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step133135 : Forces 13 101 11 [1,0,3,10,5,9,0,8,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step209379 : Forces 13 101 12 [1,0,3,0,5,9,10,8,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209380 : Forces 13 101 12 [1,11,3,0,5,9,10,8,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step209381 : Forces 13 101 12 [1,0,3,11,5,9,10,8,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step209382 : Forces 13 101 12 [1,0,3,0,5,9,10,8,7,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step133136 : Forces 13 101 11 [1,0,3,0,5,9,10,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step209379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209380⟩, True.intro⟩, step209381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133137 : Forces 13 101 11 [1,0,3,0,5,9,0,8,7,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step73658 : Forces 13 101 10 [1,0,3,0,5,9,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step133133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133134⟩, True.intro⟩, step133135⟩, True.intro⟩, True.intro⟩, step133136⟩, True.intro⟩, True.intro⟩, step133137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133138 : Forces 13 101 11 [1,0,3,0,5,0,9,8,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step301604 : Forces 13 101 13 [1,10,3,0,5,0,9,8,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step301605 : Forces 13 101 13 [1,10,3,12,5,0,9,8,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step301606 : Forces 13 101 13 [1,10,3,0,5,12,9,8,7,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step301607 : Forces 13 101 13 [1,10,3,0,5,0,9,8,7,12,4,2] [] Required := by
  refine priced 2 [(1,p 0xd18c5122106)] ?_
  decide +kernel

theorem step209383 : Forces 13 101 12 [1,10,3,0,5,0,9,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step301604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301605⟩, True.intro⟩, step301606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133139 : Forces 13 101 11 [1,10,3,0,5,0,9,8,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209383
  decide +kernel

theorem step133140 : Forces 13 101 11 [1,0,3,10,5,0,9,8,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step133141 : Forces 13 101 11 [1,0,3,0,5,10,9,8,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step133142 : Forces 13 101 11 [1,0,3,0,5,0,9,8,7,10,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step73659 : Forces 13 101 10 [1,0,3,0,5,0,9,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step133138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133139⟩, True.intro⟩, step133140⟩, True.intro⟩, step133141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73660 : Forces 13 101 10 [1,0,3,0,5,0,0,8,7,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step34513 : Forces 13 101 9 [1,0,3,0,5,0,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step73655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73656⟩, True.intro⟩, step73657⟩, True.intro⟩, step73658⟩, step73659⟩, True.intro⟩, True.intro⟩, step73660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34514 : Forces 13 101 9 [1,0,3,0,5,0,0,0,7,8,4,2] [] Required := by
  refine priced 10000 [(208,p 0xcaa78e628d1883162882),(417,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(417,p 0x9a278e628b14830e1882),(417,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step15426 : Forces 13 101 8 [1,0,3,0,5,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step34508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34509⟩, True.intro⟩, step34510⟩, True.intro⟩, step34511⟩, step34512⟩, step34513⟩, True.intro⟩, step34514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34515 : Forces 13 101 9 [1,0,3,0,5,0,0,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step34516 : Forces 13 101 9 [1,8,3,0,5,0,0,0,0,7,4,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step34517 : Forces 13 101 9 [1,0,3,8,5,0,0,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step34518 : Forces 13 101 9 [1,0,3,0,5,8,0,0,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step73661 : Forces 13 101 10 [1,0,3,0,5,0,8,0,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73662 : Forces 13 101 10 [1,9,3,0,5,0,8,0,0,7,4,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73663 : Forces 13 101 10 [1,0,3,9,5,0,8,0,0,7,4,2] [] Required := by
  refine priced 10000 [(48,p 0xcb25a0e549314418820c31a3082),(104,p 0xcb25a0e54931439881cc31a3082),(48,p 0xcb25a0e54831439881cc31a3082),(19,p 0xcb25a0e44831439881cc3162882),(200,p 0xcb25a0e448314318818c3162882),(200,p 0xcb2520e448314318818c3162882),(19,p 0xcae520e448314318818c3162882),(19,p 0x657210722398a18c4162882),(57,p 0x32b9083911cc5122082),(38,p 0x32a9083911cc5122082),(19,p 0x2aa90839118c5122082),(915,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step73664 : Forces 13 101 10 [1,0,3,0,5,9,8,0,0,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x5d3210710830b14830e1882)] ?_
  decide +kernel

theorem step133143 : Forces 13 101 11 [1,0,3,0,5,0,8,9,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step133144 : Forces 13 101 11 [1,10,3,0,5,0,8,9,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133145 : Forces 13 101 11 [1,0,3,10,5,0,8,9,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step133146 : Forces 13 101 11 [1,0,3,0,5,10,8,9,0,7,4,2] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step133147 : Forces 13 101 11 [1,0,3,0,5,0,8,9,10,7,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step73665 : Forces 13 101 10 [1,0,3,0,5,0,8,9,0,7,4,2] [] Required := by
  refine splitGap ?_ step133143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133144⟩, True.intro⟩, step133145⟩, True.intro⟩, step133146⟩, True.intro⟩, True.intro⟩, step133147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73666 : Forces 13 101 10 [1,0,3,0,5,0,8,0,9,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34519 : Forces 13 101 9 [1,0,3,0,5,0,8,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step73661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73662⟩, True.intro⟩, step73663⟩, True.intro⟩, step73664⟩, True.intro⟩, step73665⟩, step73666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73667 : Forces 13 101 10 [1,0,3,0,5,0,0,8,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73668 : Forces 13 101 10 [1,9,3,0,5,0,0,8,0,7,4,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73669 : Forces 13 101 10 [1,0,3,9,5,0,0,8,0,7,4,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step133148 : Forces 13 101 11 [1,0,3,0,5,9,0,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step133149 : Forces 13 101 11 [1,10,3,0,5,9,0,8,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133150 : Forces 13 101 11 [1,0,3,10,5,9,0,8,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step301608 : Forces 13 101 13 [1,0,3,0,5,9,10,8,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step301609 : Forces 13 101 13 [1,12,3,0,5,9,10,8,0,7,4,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step301610 : Forces 13 101 13 [1,0,3,12,5,9,10,8,0,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step301611 : Forces 13 101 13 [1,0,3,0,5,9,10,8,12,7,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step209384 : Forces 13 101 12 [1,0,3,0,5,9,10,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step301608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301609⟩, True.intro⟩, step301610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133151 : Forces 13 101 11 [1,0,3,0,5,9,10,8,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step209384
  decide +kernel

theorem step133152 : Forces 13 101 11 [1,0,3,0,5,9,0,8,10,7,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73670 : Forces 13 101 10 [1,0,3,0,5,9,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step133148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133149⟩, True.intro⟩, step133150⟩, True.intro⟩, True.intro⟩, step133151⟩, True.intro⟩, step133152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133153 : Forces 13 101 11 [1,0,3,0,5,0,9,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step133154 : Forces 13 101 11 [1,10,3,0,5,0,9,8,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133155 : Forces 13 101 11 [1,0,3,10,5,0,9,8,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step301612 : Forces 13 101 13 [1,0,3,0,5,10,9,8,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step301613 : Forces 13 101 13 [1,12,3,0,5,10,9,8,0,7,4,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step301614 : Forces 13 101 13 [1,0,3,12,5,10,9,8,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step301615 : Forces 13 101 13 [1,0,3,0,5,10,9,8,12,7,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step209385 : Forces 13 101 12 [1,0,3,0,5,10,9,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step301612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301613⟩, True.intro⟩, step301614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133156 : Forces 13 101 11 [1,0,3,0,5,10,9,8,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step209385
  decide +kernel

theorem step133157 : Forces 13 101 11 [1,0,3,0,5,0,9,8,10,7,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step73671 : Forces 13 101 10 [1,0,3,0,5,0,9,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step133153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133154⟩, True.intro⟩, step133155⟩, True.intro⟩, step133156⟩, True.intro⟩, True.intro⟩, step133157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73672 : Forces 13 101 10 [1,0,3,0,5,0,0,8,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step34520 : Forces 13 101 9 [1,0,3,0,5,0,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step73667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73668⟩, True.intro⟩, step73669⟩, True.intro⟩, step73670⟩, step73671⟩, True.intro⟩, step73672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34521 : Forces 13 101 9 [1,0,3,0,5,0,0,0,8,7,4,2] [] Required := by
  refine priced 10000 [(208,p 0xcaa78e628d1883162882),(417,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(417,p 0x9a278e628b14830e1882),(417,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step15427 : Forces 13 101 8 [1,0,3,0,5,0,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step34515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34516⟩, True.intro⟩, step34517⟩, True.intro⟩, step34518⟩, step34519⟩, step34520⟩, step34521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15428 : Forces 13 101 8 [1,0,3,0,0,5,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step15429 : Forces 13 101 8 [1,7,3,0,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x154d11ce7162108)] ?_
  decide +kernel

theorem step15430 : Forces 13 101 8 [1,0,3,7,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(417,p 0x65955324e61e314818a3122082),(833,p 0x65955320e61e314818a3122082),(417,p 0x329a6890730d14a4122082),(416,p 0x2239ce)] ?_
  decide +kernel

end Pure13L101
