import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33849 : Forces 13 101 9 [1,0,3,0,4,0,0,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step132461 : Forces 13 101 11 [1,8,3,0,4,0,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step132462 : Forces 13 101 11 [1,8,3,10,4,0,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step132463 : Forces 13 101 11 [1,8,3,0,4,10,0,0,6,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1931492a88e730739468a41852082902),(2500,p 0x529444739c2108),(1667,p 0x294a2239ce),(2500,p 0x2239ce)] ?_
  decide +kernel

theorem step376001 : Forces 13 101 14 [1,8,3,0,4,0,10,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step376002 : Forces 13 101 14 [1,8,3,13,4,0,10,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417363 : Forces 13 101 15 [1,8,3,0,4,13,10,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417364 : Forces 13 101 15 [1,8,3,14,4,13,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438015 : Forces 13 101 16 [1,8,3,0,4,13,10,14,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438016 : Forces 13 101 16 [1,8,3,15,4,13,10,14,6,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step438017 : Forces 13 101 16 [1,8,3,0,4,13,10,14,6,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step417365 : Forces 13 101 15 [1,8,3,0,4,13,10,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step438015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417366 : Forces 13 101 15 [1,8,3,0,4,13,10,0,6,14,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step376003 : Forces 13 101 14 [1,8,3,0,4,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417365⟩, True.intro⟩, step417366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417367 : Forces 13 101 15 [1,8,3,0,4,0,10,13,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417368 : Forces 13 101 15 [1,8,3,14,4,0,10,13,6,0,5,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step438018 : Forces 13 101 16 [1,8,3,0,4,14,10,13,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438019 : Forces 13 101 16 [1,8,3,15,4,14,10,13,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step438020 : Forces 13 101 16 [1,8,3,0,4,14,10,13,6,15,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step417369 : Forces 13 101 15 [1,8,3,0,4,14,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step438018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417370 : Forces 13 101 15 [1,8,3,0,4,0,10,13,6,14,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step376004 : Forces 13 101 14 [1,8,3,0,4,0,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step417367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417368⟩, True.intro⟩, step417369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376005 : Forces 13 101 14 [1,8,3,0,4,0,10,0,6,13,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step301371 : Forces 13 101 13 [1,8,3,0,4,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step376001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376002⟩, True.intro⟩, step376003⟩, True.intro⟩, step376004⟩, True.intro⟩, step376005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208927 : Forces 13 101 12 [1,8,3,0,4,0,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301371
  decide +kernel

theorem step132464 : Forces 13 101 11 [1,8,3,0,4,0,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step208927
  decide +kernel

theorem step376006 : Forces 13 101 14 [1,8,3,0,4,0,0,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step376007 : Forces 13 101 14 [1,8,3,13,4,0,0,10,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step376008 : Forces 13 101 14 [1,8,3,0,4,13,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520990730839468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step417371 : Forces 13 101 15 [1,8,3,0,4,0,13,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417372 : Forces 13 101 15 [1,8,3,14,4,0,13,10,6,0,5,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step438021 : Forces 13 101 16 [1,8,3,0,4,14,13,10,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438022 : Forces 13 101 16 [1,8,3,15,4,14,13,10,6,0,5,2] [] Required := by
  refine collision 0 4 5 7 27 ?_
  decide +kernel

theorem step438023 : Forces 13 101 16 [1,8,3,0,4,14,13,10,6,15,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step417373 : Forces 13 101 15 [1,8,3,0,4,14,13,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step438021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417374 : Forces 13 101 15 [1,8,3,0,4,0,13,10,6,14,5,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902)] ?_
  decide +kernel

theorem step376009 : Forces 13 101 14 [1,8,3,0,4,0,13,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step417371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417372⟩, True.intro⟩, step417373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376010 : Forces 13 101 14 [1,8,3,0,4,0,0,10,6,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x1344831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step301372 : Forces 13 101 13 [1,8,3,0,4,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step376006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376007⟩, True.intro⟩, step376008⟩, step376009⟩, True.intro⟩, True.intro⟩, step376010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208928 : Forces 13 101 12 [1,8,3,0,4,0,0,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301372
  decide +kernel

theorem step132465 : Forces 13 101 11 [1,8,3,0,4,0,0,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step208928
  decide +kernel

theorem step132466 : Forces 13 101 11 [1,8,3,0,4,0,0,0,6,10,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step72896 : Forces 13 101 10 [1,8,3,0,4,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132462⟩, True.intro⟩, step132463⟩, step132464⟩, step132465⟩, True.intro⟩, step132466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33850 : Forces 13 101 9 [1,8,3,0,4,0,0,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step72896
  decide +kernel

theorem step33851 : Forces 13 101 9 [1,0,3,8,4,0,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x193149329a6418a1cc4162882),(666,p 0x193149269a2398a18c4122082)] ?_
  decide +kernel

theorem step72897 : Forces 13 101 10 [1,0,3,0,4,8,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step72898 : Forces 13 101 10 [1,9,3,0,4,8,0,0,6,0,5,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step72899 : Forces 13 101 10 [1,0,3,9,4,8,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step132467 : Forces 13 101 11 [1,0,3,0,4,8,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step438024 : Forces 13 101 16 [1,10,3,0,4,8,9,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438025 : Forces 13 101 16 [1,10,3,15,4,8,9,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438026 : Forces 13 101 16 [1,10,3,0,4,8,9,15,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step438027 : Forces 13 101 16 [1,10,3,0,4,8,9,0,6,15,5,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step417375 : Forces 13 101 15 [1,10,3,0,4,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step438024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438026⟩, True.intro⟩, step438027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376011 : Forces 13 101 14 [1,10,3,0,4,8,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417375
  decide +kernel

theorem step301373 : Forces 13 101 13 [1,10,3,0,4,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step376011
  decide +kernel

theorem step208929 : Forces 13 101 12 [1,10,3,0,4,8,9,0,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step301373
  decide +kernel

theorem step132468 : Forces 13 101 11 [1,10,3,0,4,8,9,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step208929
  decide +kernel

theorem step132469 : Forces 13 101 11 [1,0,3,10,4,8,9,0,6,0,5,2] [] Required := by
  refine collision 2 5 5 7 17 ?_
  decide +kernel

theorem step132470 : Forces 13 101 11 [1,0,3,0,4,8,9,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38d1883162882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step132471 : Forces 13 101 11 [1,0,3,0,4,8,9,0,6,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72900 : Forces 13 101 10 [1,0,3,0,4,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132468⟩, True.intro⟩, step132469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132470⟩, True.intro⟩, step132471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72901 : Forces 13 101 10 [1,0,3,0,4,8,0,9,6,0,5,2] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41524e612728d1883162882),(526,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(263,p 0x52941ce70e1882),(263,p 0xe1882)] ?_
  decide +kernel

theorem step72902 : Forces 13 101 10 [1,0,3,0,4,8,0,0,6,9,5,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33852 : Forces 13 101 9 [1,0,3,0,4,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step72897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72898⟩, True.intro⟩, step72899⟩, True.intro⟩, True.intro⟩, step72900⟩, step72901⟩, True.intro⟩, step72902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72903 : Forces 13 101 10 [1,0,3,0,4,0,8,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step208930 : Forces 13 101 12 [1,9,3,0,4,0,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step208931 : Forces 13 101 12 [1,9,3,11,4,0,8,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417376 : Forces 13 101 15 [1,9,3,0,4,11,8,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417377 : Forces 13 101 15 [1,9,3,14,4,11,8,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step446356 : Forces 13 101 17 [1,9,3,0,4,11,8,14,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446357 : Forces 13 101 17 [1,9,3,16,4,11,8,14,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step446358 : Forces 13 101 17 [1,9,3,0,4,11,8,14,6,16,5,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step438028 : Forces 13 101 16 [1,9,3,0,4,11,8,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step446356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417378 : Forces 13 101 15 [1,9,3,0,4,11,8,14,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step438028
  decide +kernel

theorem step417379 : Forces 13 101 15 [1,9,3,0,4,11,8,0,6,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step376012 : Forces 13 101 14 [1,9,3,0,4,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417378⟩, True.intro⟩, step417379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301374 : Forces 13 101 13 [1,9,3,0,4,11,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376012
  decide +kernel

theorem step208932 : Forces 13 101 12 [1,9,3,0,4,11,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301374
  decide +kernel

theorem step417380 : Forces 13 101 15 [1,9,3,0,4,0,8,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417381 : Forces 13 101 15 [1,9,3,14,4,0,8,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438029 : Forces 13 101 16 [1,9,3,0,4,14,8,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438030 : Forces 13 101 16 [1,9,3,15,4,14,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step438031 : Forces 13 101 16 [1,9,3,0,4,14,8,11,6,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step417382 : Forces 13 101 15 [1,9,3,0,4,14,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step438029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417383 : Forces 13 101 15 [1,9,3,0,4,0,8,11,6,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step376013 : Forces 13 101 14 [1,9,3,0,4,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step417380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417381⟩, True.intro⟩, step417382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301375 : Forces 13 101 13 [1,9,3,0,4,0,8,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376013
  decide +kernel

theorem step208933 : Forces 13 101 12 [1,9,3,0,4,0,8,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301375
  decide +kernel

theorem step208934 : Forces 13 101 12 [1,9,3,0,4,0,8,0,6,11,5,2] [] Required := by
  refine priced 10002 [(312,p 0x2a4a0e3c731458a41842082102),(313,p 0x26420e3c731458a41842082102),(313,p 0x26420e3c631458a41842082102),(2187,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step132472 : Forces 13 101 11 [1,9,3,0,4,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208931⟩, True.intro⟩, step208932⟩, True.intro⟩, step208933⟩, True.intro⟩, step208934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72904 : Forces 13 101 10 [1,9,3,0,4,0,8,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132472
  decide +kernel

theorem step72905 : Forces 13 101 10 [1,0,3,9,4,0,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(682,p 0xc98a499250726418a1cc4162882),(227,p 0xc98a493250722398a18c4162882),(227,p 0xc98a493250722398a18c4122082),(228,p 0x64b524992838f1cc5122082)] ?_
  decide +kernel

theorem step132473 : Forces 13 101 11 [1,0,3,0,4,9,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132474 : Forces 13 101 11 [1,10,3,0,4,9,8,0,6,0,5,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step132475 : Forces 13 101 11 [1,0,3,10,4,9,8,0,6,0,5,2] [] Required := by
  refine collision 2 5 5 7 17 ?_
  decide +kernel

theorem step132476 : Forces 13 101 11 [1,0,3,0,4,9,8,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38d1883162882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step132477 : Forces 13 101 11 [1,0,3,0,4,9,8,0,6,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72906 : Forces 13 101 10 [1,0,3,0,4,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132474⟩, True.intro⟩, step132475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132476⟩, True.intro⟩, step132477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72907 : Forces 13 101 10 [1,0,3,0,4,0,8,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step72908 : Forces 13 101 10 [1,0,3,0,4,0,8,0,6,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step33853 : Forces 13 101 9 [1,0,3,0,4,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step72903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72904⟩, True.intro⟩, step72905⟩, True.intro⟩, step72906⟩, True.intro⟩, step72907⟩, True.intro⟩, step72908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33854 : Forces 13 101 9 [1,0,3,0,4,0,0,8,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629231482a992628d1883162882),(1,p 0x32629231482a990628d1883162882),(1,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step33855 : Forces 13 101 9 [1,0,3,0,4,0,0,0,6,8,5,2] [] Required := by
  refine priced 10000 [(208,p 0xcaa78e628d1883162882),(417,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(417,p 0x9a278e628b14830e1882),(417,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step14905 : Forces 13 101 8 [1,0,3,0,4,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33850⟩, True.intro⟩, step33851⟩, True.intro⟩, step33852⟩, step33853⟩, step33854⟩, True.intro⟩, step33855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6895 : Forces 13 101 7 [1,0,3,0,4,0,0,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step14905
  decide +kernel

theorem step33856 : Forces 13 101 9 [1,0,3,0,4,0,0,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step33857 : Forces 13 101 9 [1,8,3,0,4,0,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step33858 : Forces 13 101 9 [1,0,3,8,4,0,0,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step72909 : Forces 13 101 10 [1,0,3,0,4,8,0,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step72910 : Forces 13 101 10 [1,9,3,0,4,8,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step72911 : Forces 13 101 10 [1,0,3,9,4,8,0,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step72912 : Forces 13 101 10 [1,0,3,0,4,8,9,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x5d3210710830b14830e1882)] ?_
  decide +kernel

theorem step132478 : Forces 13 101 11 [1,0,3,0,4,8,0,9,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132479 : Forces 13 101 11 [1,10,3,0,4,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132480 : Forces 13 101 11 [1,0,3,10,4,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132481 : Forces 13 101 11 [1,0,3,0,4,8,10,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0xc94940b14830e1882),(1,p 0x14948b14830e1882)] ?_
  decide +kernel

theorem step132482 : Forces 13 101 11 [1,0,3,0,4,8,0,9,10,6,5,2] [] Required := by
  refine priced 10000 [(48,p 0x1728e612729120831a3082),(104,p 0x1728e612728f1c831a3082),(48,p 0x1728e610728f1c831a3082),(19,p 0x1720e610728f1c83162882),(200,p 0x1720e610728d1883162882),(219,p 0x1520e610728d1883162882),(19,p 0x1120e60e728d1483162882),(95,p 0x1120e60e728b1483122082),(19,p 0x890730b1483122082),(915,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step72913 : Forces 13 101 10 [1,0,3,0,4,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step132478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132479⟩, True.intro⟩, step132480⟩, True.intro⟩, True.intro⟩, step132481⟩, True.intro⟩, step132482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72914 : Forces 13 101 10 [1,0,3,0,4,8,0,0,9,6,5,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33859 : Forces 13 101 9 [1,0,3,0,4,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step72909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72910⟩, True.intro⟩, step72911⟩, True.intro⟩, True.intro⟩, step72912⟩, step72913⟩, step72914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72915 : Forces 13 101 10 [1,0,3,0,4,0,8,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step72916 : Forces 13 101 10 [1,9,3,0,4,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step72917 : Forces 13 101 10 [1,0,3,9,4,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step72918 : Forces 13 101 10 [1,0,3,0,4,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step132483 : Forces 13 101 11 [1,0,3,0,4,0,8,9,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132484 : Forces 13 101 11 [1,10,3,0,4,0,8,9,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132485 : Forces 13 101 11 [1,0,3,10,4,0,8,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132486 : Forces 13 101 11 [1,0,3,0,4,10,8,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0xc94940b14830e1882),(1,p 0x14948b14830e1882)] ?_
  decide +kernel

theorem step132487 : Forces 13 101 11 [1,0,3,0,4,0,8,9,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step72919 : Forces 13 101 10 [1,0,3,0,4,0,8,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step132483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132484⟩, True.intro⟩, step132485⟩, True.intro⟩, step132486⟩, True.intro⟩, True.intro⟩, step132487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72920 : Forces 13 101 10 [1,0,3,0,4,0,8,0,9,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step33860 : Forces 13 101 9 [1,0,3,0,4,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step72915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72916⟩, True.intro⟩, step72917⟩, True.intro⟩, step72918⟩, True.intro⟩, step72919⟩, step72920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72921 : Forces 13 101 10 [1,0,3,0,4,0,0,8,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step72922 : Forces 13 101 10 [1,9,3,0,4,0,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step72923 : Forces 13 101 10 [1,0,3,9,4,0,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step72924 : Forces 13 101 10 [1,0,3,0,4,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step132488 : Forces 13 101 11 [1,0,3,0,4,0,9,8,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132489 : Forces 13 101 11 [1,10,3,0,4,0,9,8,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132490 : Forces 13 101 11 [1,0,3,10,4,0,9,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132491 : Forces 13 101 11 [1,0,3,0,4,10,9,8,0,6,5,2] [] Required := by
  refine priced 10000 [(833,p 0xc94940b14830e1882),(1667,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step132492 : Forces 13 101 11 [1,0,3,0,4,0,9,8,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step72925 : Forces 13 101 10 [1,0,3,0,4,0,9,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step132488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132489⟩, True.intro⟩, step132490⟩, True.intro⟩, step132491⟩, True.intro⟩, True.intro⟩, step132492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72926 : Forces 13 101 10 [1,0,3,0,4,0,0,8,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step33861 : Forces 13 101 9 [1,0,3,0,4,0,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step72921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72922⟩, True.intro⟩, step72923⟩, True.intro⟩, step72924⟩, step72925⟩, True.intro⟩, step72926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33862 : Forces 13 101 9 [1,0,3,0,4,0,0,0,8,6,5,2] [] Required := by
  refine priced 10000 [(208,p 0xcaa78e628d1883162882),(417,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(417,p 0x9a278e628b14830e1882),(417,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step14906 : Forces 13 101 8 [1,0,3,0,4,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step33856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33857⟩, True.intro⟩, step33858⟩, True.intro⟩, step33859⟩, step33860⟩, step33861⟩, step33862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6896 : Forces 13 101 7 [1,0,3,0,4,0,0,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step14906
  decide +kernel

theorem step2806 : Forces 13 101 6 [1,0,3,0,0,4,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f1483162882),(1,p 0x32cb29a641cc3cd1083122082),(1,p 0xcb29a688e730d14840e1882)] ?_
  decide +kernel

theorem step14907 : Forces 13 101 8 [1,5,3,0,0,4,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62278a41852082902),(1,p 0x196594d320e61e68841842082102),(1,p 0x196534d11ce61a2908)] ?_
  decide +kernel

theorem step14908 : Forces 13 101 8 [1,5,3,7,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 5001 [(278,p 0xcb2caaa94730f18a40c51852882942),(833,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step14909 : Forces 13 101 8 [1,5,3,0,7,4,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2caa992730839468c41862083102),(454,p 0xcb2ba6890730739468c41852082902),(455,p 0xcaa9a239ce),(3636,p 0xbaa9a239ce),(455,p 0x2eaa64210)] ?_
  decide +kernel

theorem step14910 : Forces 13 101 8 [1,5,3,0,0,4,7,0,0,0,0,2] [] Required := by
  refine priced 50 [(1,p 0xcb2caa520e25062278c41862083102),(4,p 0xcb2aa64a0e21061e58841842082102),(1,p 0xcb2aa6420e21061e58841842082102),(12,p 0x195532108162108),(5,p 0x154c8420294a),(5,p 0x2a4a52)] ?_
  decide +kernel

theorem step132493 : Forces 13 101 11 [1,5,3,0,0,4,0,7,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step132494 : Forces 13 101 11 [1,5,3,10,0,4,0,7,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x65964c4a0a92731118a40c51862882942),(171,p 0x65964c4a0992731118a40c51862882942),(251,p 0x65964a4a0990730f14a40a51852882942),(164,p 0x32cb24a504c839878a520528c2944),(178,p 0xcb2a92941320e61e2948),(105,p 0xcb2a92941120e61a2948),(171,p 0x32caa4a50448398314a),(181,p 0x32caa4a50447398314a),(101,p 0x32ca64a50447398314a),(4,p 0xcb24a52447398314a),(177,p 0xcae4a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step132495 : Forces 13 101 11 [1,5,3,0,10,4,0,7,0,0,0,2] [] Required := by
  refine priced 10003 [(488,p 0x65964c4a0a94730939478c41862083102),(122,p 0x65964a4a0992730839468c41862083102),(488,p 0xcaa4a523c73982108),(1707,p 0x32a92948739c2108),(488,p 0x195494a439ce)] ?_
  decide +kernel

theorem step132496 : Forces 13 101 11 [1,5,3,0,0,4,10,7,0,0,0,2] [] Required := by
  refine priced 10000 [(312,p 0x65954a4a04a4e25262268c41852082902),(626,p 0x32caa525025271e48841842082102),(624,p 0x1965325281a48841842082102),(1875,p 0x1955325281a2108)] ?_
  decide +kernel

theorem step132497 : Forces 13 101 11 [1,5,3,0,0,4,0,7,10,0,0,2] [] Required := by
  refine priced 10002 [(488,p 0x659314918a41524e62268c41862083102),(488,p 0x32c94a49120e61a48841842082102),(731,p 0xcae52924473986922106),(732,p 0xc94a50f1ce61a2108),(244,p 0x64a528294a)] ?_
  decide +kernel

theorem step208935 : Forces 13 101 12 [1,5,3,0,0,4,0,7,0,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step208936 : Forces 13 101 12 [1,5,3,11,0,4,0,7,0,10,0,2] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step208937 : Forces 13 101 12 [1,5,3,0,11,4,0,7,0,10,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0992730839468c41852082902),(2,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step208938 : Forces 13 101 12 [1,5,3,0,0,4,11,7,0,10,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d45494a06922106),(833,p 0x94a4294a)] ?_
  decide +kernel

theorem step208939 : Forces 13 101 12 [1,5,3,0,0,4,0,7,11,10,0,2] [] Required := by
  refine priced 10004 [(556,p 0x3262d4316918b41524e62268c41862083102),(277,p 0xc98b51120e61a48841842082102),(1111,p 0x325ad44473986922106),(556,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step208940 : Forces 13 101 12 [1,5,3,0,0,4,0,7,0,10,11,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a48841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step132498 : Forces 13 101 11 [1,5,3,0,0,4,0,7,0,10,0,2] [] Required := by
  refine splitGap ?_ step208935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208936⟩, step208937⟩, True.intro⟩, step208938⟩, True.intro⟩, step208939⟩, True.intro⟩, step208940⟩, True.intro⟩
  decide +kernel

theorem step132499 : Forces 13 101 11 [1,5,3,0,0,4,0,7,0,0,10,2] [] Required := by
  refine priced 10001 [(1176,p 0x32a92941120e61a58841842082102),(589,p 0x32a92941120e61a48841842082102),(588,p 0x2a992940f1ce61a2108),(1176,p 0xaa64a501ce71a2108),(589,p 0xa92948739c314a),(588,p 0x5494a4294a)] ?_
  decide +kernel

theorem step72927 : Forces 13 101 10 [1,5,3,0,0,4,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step132493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132494⟩, step132495⟩, True.intro⟩, step132496⟩, True.intro⟩, step132497⟩, step132498⟩, step132499⟩, True.intro⟩
  decide +kernel

theorem step33863 : Forces 13 101 9 [1,5,3,0,0,4,0,7,0,0,0,2] [] Required := by
  refine advance 0 3 ?_ step72927
  decide +kernel

theorem step14911 : Forces 13 101 8 [1,5,3,0,0,4,0,7,0,0,0,2] [] Required := by
  refine advance 1 3 ?_ step33863
  decide +kernel

theorem step14912 : Forces 13 101 8 [1,5,3,0,0,4,0,0,7,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step132500 : Forces 13 101 11 [1,5,3,0,0,4,0,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step132501 : Forces 13 101 11 [1,5,3,10,0,4,0,0,0,7,0,2] [] Required := by
  refine priced 9999 [(251,p 0x64c5a8cb2a92731118a40c51862882942),(171,p 0x64c5a8cb2992731118a40c51862882942),(251,p 0x64c5a8caa990730f14a40a51852882942),(164,p 0x3262d46534c839878a520528c2944),(178,p 0xc98b5154d320e61e2948),(105,p 0xc98b5154d120e61a2948),(171,p 0x3262d4553448398314a),(181,p 0x3262d4553447398314a),(101,p 0x3262d44d3447398314a),(4,p 0x3262d44d1447398314a),(177,p 0x325ad44d1447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step132502 : Forces 13 101 11 [1,5,3,0,10,4,0,0,0,7,0,2] [] Required := by
  refine priced 9998 [(263,p 0x64c5a8cb2a92730839478c41862083102),(263,p 0x64c5a8caaa92730839478c41862083102),(263,p 0x64c5a8caaa92730839468c41862083102),(2369,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step132503 : Forces 13 101 11 [1,5,3,0,0,4,10,0,0,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a8cb2520e29062278e41862083102),(6,p 0x64c5a8aa6420e21061e48841842082102),(1,p 0x62d65484206922106),(3,p 0x62d64c8420314a)] ?_
  decide +kernel

theorem step208941 : Forces 13 101 12 [1,5,3,0,0,4,0,10,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step208942 : Forces 13 101 12 [1,5,3,11,0,4,0,10,0,7,0,2] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step301376 : Forces 13 101 13 [1,5,3,0,11,4,0,10,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step301377 : Forces 13 101 13 [1,5,3,12,11,4,0,10,0,7,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step301378 : Forces 13 101 13 [1,5,3,0,11,4,12,10,0,7,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a326250292714930949478c41862083102),(2777,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step301379 : Forces 13 101 13 [1,5,3,0,11,4,0,10,12,7,0,2] [] Required := by
  refine priced 9998 [(526,p 0x19316a18b48c5a0a94730839478c41862083102),(263,p 0x19316a18b48c5a0a92730839468c41862083102),(1843,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step301380 : Forces 13 101 13 [1,5,3,0,11,4,0,10,0,7,12,2] [] Required := by
  refine priced 2 [(1,p 0x14948f1ce6122106)] ?_
  decide +kernel

theorem step208943 : Forces 13 101 12 [1,5,3,0,11,4,0,10,0,7,0,2] [] Required := by
  refine splitGap ?_ step301376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301377⟩, True.intro⟩, True.intro⟩, step301378⟩, True.intro⟩, step301379⟩, True.intro⟩, step301380⟩, True.intro⟩
  decide +kernel

theorem step208944 : Forces 13 101 12 [1,5,3,0,0,4,11,10,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d45494a06922106),(833,p 0x94a4294a)] ?_
  decide +kernel

theorem step208945 : Forces 13 101 12 [1,5,3,0,0,4,0,10,11,7,0,2] [] Required := by
  refine priced 10001 [(455,p 0x3262d4316918b41528e62278c41862083102),(113,p 0x3262d4316918b41324e62268c41862083102),(1364,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step208946 : Forces 13 101 12 [1,5,3,0,0,4,0,10,0,7,11,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a48841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step132504 : Forces 13 101 11 [1,5,3,0,0,4,0,10,0,7,0,2] [] Required := by
  refine splitGap ?_ step208941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208942⟩, step208943⟩, True.intro⟩, step208944⟩, True.intro⟩, step208945⟩, True.intro⟩, step208946⟩, True.intro⟩
  decide +kernel

theorem step132505 : Forces 13 101 11 [1,5,3,0,0,4,0,0,10,7,0,2] [] Required := by
  refine priced 10000 [(533,p 0x64c5a862d265528e62278c41862083102),(200,p 0x3262d44d11ce61a48841842082102),(734,p 0xc98b5134473986922106),(200,p 0xc98b5133c73986922106),(400,p 0x325ad444f1ce61a2108)] ?_
  decide +kernel

theorem step132506 : Forces 13 101 11 [1,5,3,0,0,4,0,0,0,7,10,2] [] Required := by
  refine priced 10002 [(1429,p 0x154cf1ce61a58841842082102),(2857,p 0x1544f1ce61a2108)] ?_
  decide +kernel

theorem step72928 : Forces 13 101 10 [1,5,3,0,0,4,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step132500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132501⟩, step132502⟩, True.intro⟩, step132503⟩, step132504⟩, step132505⟩, True.intro⟩, step132506⟩, True.intro⟩
  decide +kernel

theorem step33864 : Forces 13 101 9 [1,5,3,0,0,4,0,0,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step72928
  decide +kernel

theorem step14913 : Forces 13 101 8 [1,5,3,0,0,4,0,0,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step33864
  decide +kernel

theorem step14914 : Forces 13 101 8 [1,5,3,0,0,4,0,0,0,0,7,2] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step6897 : Forces 13 101 7 [1,5,3,0,0,4,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step14907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14908⟩, step14909⟩, True.intro⟩, step14910⟩, step14911⟩, step14912⟩, step14913⟩, step14914⟩, True.intro⟩
  decide +kernel

theorem step2807 : Forces 13 101 6 [1,5,3,0,0,4,0,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step6897
  decide +kernel

theorem step2808 : Forces 13 101 6 [1,0,3,5,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x196595d324e61e314818a3122082),(417,p 0x196554d120e61e314818a3122082),(417,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

end Pure13L101
