import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17703 : Forces 13 101 8 [1,0,0,0,4,0,0,3,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step17704 : Forces 13 101 8 [1,7,0,0,4,0,0,3,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step82092 : Forces 13 101 10 [1,0,7,0,4,0,0,3,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82093 : Forces 13 101 10 [1,9,7,0,4,0,0,3,0,5,6,2] [] Required := by
  refine priced 10005 [(938,p 0xc98941544831468c41852082902),(625,p 0x1294913463142108),(625,p 0x89a318a)] ?_
  decide +kernel

theorem step82094 : Forces 13 101 10 [1,0,7,9,4,0,0,3,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step82095 : Forces 13 101 10 [1,0,7,0,4,9,0,3,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step142903 : Forces 13 101 11 [1,0,7,0,4,0,9,3,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142904 : Forces 13 101 11 [1,10,7,0,4,0,9,3,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step142905 : Forces 13 101 11 [1,0,7,10,4,0,9,3,0,5,6,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60a1082),(1428,p 0xa1082)] ?_
  decide +kernel

theorem step142906 : Forces 13 101 11 [1,0,7,0,4,10,9,3,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0xa94940b14830e1882)] ?_
  decide +kernel

theorem step142907 : Forces 13 101 11 [1,0,7,0,4,0,9,3,10,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82096 : Forces 13 101 10 [1,0,7,0,4,0,9,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step142903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142904⟩, True.intro⟩, step142905⟩, True.intro⟩, step142906⟩, True.intro⟩, True.intro⟩, step142907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82097 : Forces 13 101 10 [1,0,7,0,4,0,0,3,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39349 : Forces 13 101 9 [1,0,7,0,4,0,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step82092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82093⟩, True.intro⟩, step82094⟩, True.intro⟩, step82095⟩, step82096⟩, True.intro⟩, step82097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17705 : Forces 13 101 8 [1,0,7,0,4,0,0,3,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step39349
  decide +kernel

theorem step17706 : Forces 13 101 8 [1,0,0,7,4,0,0,3,0,5,6,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step17707 : Forces 13 101 8 [1,0,0,0,4,7,0,3,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step17708 : Forces 13 101 8 [1,0,0,0,4,0,7,3,0,5,6,2] [] Required := by
  refine priced 10003 [(702,p 0x19312818939324c5227962882),(87,p 0x12948f1cc51638e1882),(88,p 0x12948f18c51638a1082),(263,p 0x18c61638a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step17709 : Forces 13 101 8 [1,0,0,0,4,0,0,3,7,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step8202 : Forces 13 101 7 [1,0,0,0,4,0,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step17703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17704⟩, step17705⟩, step17706⟩, True.intro⟩, step17707⟩, step17708⟩, True.intro⟩, step17709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8203 : Forces 13 101 7 [1,0,0,0,4,0,0,3,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step8204 : Forces 13 101 7 [1,6,0,0,4,0,0,3,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step39350 : Forces 13 101 9 [1,0,6,0,4,0,0,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step142908 : Forces 13 101 11 [1,8,6,0,4,0,0,3,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step142909 : Forces 13 101 11 [1,8,6,10,4,0,0,3,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step142910 : Forces 13 101 11 [1,8,6,0,4,10,0,3,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step220916 : Forces 13 101 12 [1,8,6,0,4,0,10,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step220917 : Forces 13 101 12 [1,8,6,11,4,0,10,3,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step220918 : Forces 13 101 12 [1,8,6,0,4,11,10,3,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step220919 : Forces 13 101 12 [1,8,6,0,4,0,10,3,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step314197 : Forces 13 101 13 [1,8,6,0,4,0,10,3,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step314198 : Forces 13 101 13 [1,8,6,12,4,0,10,3,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step314199 : Forces 13 101 13 [1,8,6,0,4,12,10,3,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step314200 : Forces 13 101 13 [1,8,6,0,4,0,10,3,12,11,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step220920 : Forces 13 101 12 [1,8,6,0,4,0,10,3,0,11,5,2] [] Required := by
  refine splitGap ?_ step314197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314198⟩, True.intro⟩, step314199⟩, True.intro⟩, True.intro⟩, step314200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142911 : Forces 13 101 11 [1,8,6,0,4,0,10,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step220916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220917⟩, True.intro⟩, step220918⟩, True.intro⟩, True.intro⟩, step220919⟩, step220920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142912 : Forces 13 101 11 [1,8,6,0,4,0,0,3,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step142913 : Forces 13 101 11 [1,8,6,0,4,0,0,3,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step82098 : Forces 13 101 10 [1,8,6,0,4,0,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step142908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142909⟩, True.intro⟩, step142910⟩, step142911⟩, True.intro⟩, step142912⟩, step142913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39351 : Forces 13 101 9 [1,8,6,0,4,0,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step82098
  decide +kernel

theorem step39352 : Forces 13 101 9 [1,0,6,8,4,0,0,3,0,0,5,2] [] Required := by
  refine priced 10000 [(411,p 0x32c9894154c8314318818c3162882),(222,p 0x32c9894134c8314318818c3162882),(126,p 0x1964b4a09a2418a18c4162882),(159,p 0xcae52504d120c5162882),(601,p 0xca64a5045118c50e1882),(32,p 0x32992941118c60e1882),(31,p 0xa92949118c60e1882)] ?_
  decide +kernel

theorem step82099 : Forces 13 101 10 [1,0,6,0,4,8,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step220921 : Forces 13 101 12 [1,9,6,0,4,8,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step220922 : Forces 13 101 12 [1,9,6,11,4,8,0,3,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step220923 : Forces 13 101 12 [1,9,6,0,4,8,11,3,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step220924 : Forces 13 101 12 [1,9,6,0,4,8,0,3,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730939468c41852082902)] ?_
  decide +kernel

theorem step220925 : Forces 13 101 12 [1,9,6,0,4,8,0,3,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step142914 : Forces 13 101 11 [1,9,6,0,4,8,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step220921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220922⟩, True.intro⟩, True.intro⟩, step220923⟩, True.intro⟩, step220924⟩, step220925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82100 : Forces 13 101 10 [1,9,6,0,4,8,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step142914
  decide +kernel

theorem step82101 : Forces 13 101 10 [1,0,6,9,4,8,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82102 : Forces 13 101 10 [1,0,6,0,4,8,9,3,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step82103 : Forces 13 101 10 [1,0,6,0,4,8,0,3,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step142915 : Forces 13 101 11 [1,0,6,0,4,8,0,3,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142916 : Forces 13 101 11 [1,10,6,0,4,8,0,3,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step142917 : Forces 13 101 11 [1,0,6,10,4,8,0,3,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step142918 : Forces 13 101 11 [1,0,6,0,4,8,10,3,0,9,5,2] [] Required := by
  refine priced 10000 [(294,p 0x64c4a0624e2d2612929120831a3082),(1765,p 0x13252812938b10830e1882)] ?_
  decide +kernel

theorem step142919 : Forces 13 101 11 [1,0,6,0,4,8,0,3,10,9,5,2] [] Required := by
  refine priced 50 [(1,p 0x1524e612729118831a3082),(2,p 0x1320e610728d1883122082),(4,p 0x1120e610728d14830e1882)] ?_
  decide +kernel

theorem step82104 : Forces 13 101 10 [1,0,6,0,4,8,0,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step142915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142916⟩, True.intro⟩, step142917⟩, True.intro⟩, True.intro⟩, step142918⟩, True.intro⟩, step142919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39353 : Forces 13 101 9 [1,0,6,0,4,8,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step82099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82100⟩, True.intro⟩, step82101⟩, True.intro⟩, True.intro⟩, step82102⟩, True.intro⟩, step82103⟩, step82104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82105 : Forces 13 101 10 [1,0,6,0,4,0,8,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step314201 : Forces 13 101 13 [1,9,6,0,4,0,8,3,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step314202 : Forces 13 101 13 [1,9,6,12,4,0,8,3,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step314203 : Forces 13 101 13 [1,9,6,0,4,12,8,3,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step314204 : Forces 13 101 13 [1,9,6,0,4,0,8,3,12,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step384701 : Forces 13 101 14 [1,9,6,0,4,0,8,3,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384702 : Forces 13 101 14 [1,9,6,13,4,0,8,3,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step384703 : Forces 13 101 14 [1,9,6,0,4,13,8,3,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step384704 : Forces 13 101 14 [1,9,6,0,4,0,8,3,13,12,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step314205 : Forces 13 101 13 [1,9,6,0,4,0,8,3,0,12,5,2] [] Required := by
  refine splitGap ?_ step384701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384702⟩, True.intro⟩, step384703⟩, True.intro⟩, True.intro⟩, step384704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220926 : Forces 13 101 12 [1,9,6,0,4,0,8,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step314201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314202⟩, True.intro⟩, step314203⟩, True.intro⟩, True.intro⟩, step314204⟩, step314205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142920 : Forces 13 101 11 [1,9,6,0,4,0,8,3,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step220926
  decide +kernel

theorem step82106 : Forces 13 101 10 [1,9,6,0,4,0,8,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step142920
  decide +kernel

theorem step82107 : Forces 13 101 10 [1,0,6,9,4,0,8,3,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(625,p 0xcb25250252722418a1cc4162882),(208,p 0x1925290e1882),(417,p 0xa1082)] ?_
  decide +kernel

theorem step82108 : Forces 13 101 10 [1,0,6,0,4,9,8,3,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(185,p 0x1964c4a0524e252612928f1883162882),(1667,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step82109 : Forces 13 101 10 [1,0,6,0,4,0,8,3,9,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c99262911483162882),(417,p 0x398c10840a1082),(417,p 0x10840a1082),(416,p 0xa1082)] ?_
  decide +kernel

theorem step142921 : Forces 13 101 11 [1,0,6,0,4,0,8,3,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142922 : Forces 13 101 11 [1,10,6,0,4,0,8,3,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step142923 : Forces 13 101 11 [1,0,6,10,4,0,8,3,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step142924 : Forces 13 101 11 [1,0,6,0,4,10,8,3,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step142925 : Forces 13 101 11 [1,0,6,0,4,0,8,3,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step82110 : Forces 13 101 10 [1,0,6,0,4,0,8,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step142921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142922⟩, True.intro⟩, step142923⟩, True.intro⟩, step142924⟩, True.intro⟩, True.intro⟩, step142925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39354 : Forces 13 101 9 [1,0,6,0,4,0,8,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step82105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82106⟩, True.intro⟩, step82107⟩, True.intro⟩, step82108⟩, True.intro⟩, True.intro⟩, step82109⟩, step82110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39355 : Forces 13 101 9 [1,0,6,0,4,0,0,3,8,0,5,2] [] Required := by
  refine priced 40 [(2,p 0x32629231482e992628d1883162882),(2,p 0x326292314826990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step82111 : Forces 13 101 10 [1,0,6,0,4,0,0,3,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82112 : Forces 13 101 10 [1,9,6,0,4,0,0,3,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step82113 : Forces 13 101 10 [1,0,6,9,4,0,0,3,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step82114 : Forces 13 101 10 [1,0,6,0,4,9,0,3,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step142926 : Forces 13 101 11 [1,0,6,0,4,0,9,3,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step422404 : Forces 13 101 15 [1,10,6,0,4,0,9,3,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422405 : Forces 13 101 15 [1,10,6,14,4,0,9,3,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c89062873103186),(2000,p 0x25291a318a)] ?_
  decide +kernel

theorem step422406 : Forces 13 101 15 [1,10,6,0,4,14,9,3,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step422407 : Forces 13 101 15 [1,10,6,0,4,0,9,3,14,8,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step384705 : Forces 13 101 14 [1,10,6,0,4,0,9,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step422404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422405⟩, True.intro⟩, step422406⟩, True.intro⟩, True.intro⟩, step422407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314206 : Forces 13 101 13 [1,10,6,0,4,0,9,3,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step384705
  decide +kernel

theorem step220927 : Forces 13 101 12 [1,10,6,0,4,0,9,3,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step314206
  decide +kernel

theorem step142927 : Forces 13 101 11 [1,10,6,0,4,0,9,3,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step220927
  decide +kernel

theorem step142928 : Forces 13 101 11 [1,0,6,10,4,0,9,3,0,8,5,2] [] Required := by
  refine priced 9998 [(392,p 0x64c4a0624e44831441881cc3162882),(196,p 0x64b4a0524e44831441881cc3162882),(392,p 0x64b4a0524e448314398818c3162882),(1079,p 0xa1082)] ?_
  decide +kernel

theorem step142929 : Forces 13 101 11 [1,0,6,0,4,10,9,3,0,8,5,2] [] Required := by
  refine priced 4 [(1,p 0xa94940b14830e1882)] ?_
  decide +kernel

theorem step142930 : Forces 13 101 11 [1,0,6,0,4,0,9,3,10,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82115 : Forces 13 101 10 [1,0,6,0,4,0,9,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step142926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142927⟩, True.intro⟩, step142928⟩, True.intro⟩, step142929⟩, True.intro⟩, True.intro⟩, step142930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82116 : Forces 13 101 10 [1,0,6,0,4,0,0,3,9,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39356 : Forces 13 101 9 [1,0,6,0,4,0,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step82111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82112⟩, True.intro⟩, step82113⟩, True.intro⟩, step82114⟩, step82115⟩, True.intro⟩, step82116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17710 : Forces 13 101 8 [1,0,6,0,4,0,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39351⟩, True.intro⟩, step39352⟩, True.intro⟩, step39353⟩, step39354⟩, True.intro⟩, step39355⟩, step39356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8205 : Forces 13 101 7 [1,0,6,0,4,0,0,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17710
  decide +kernel

theorem step8206 : Forces 13 101 7 [1,0,0,6,4,0,0,3,0,0,5,2] [] Required := by
  refine priced 9998 [(136,p 0x65931282a99262883106962882),(54,p 0x65931282a89062883106962882),(761,p 0x65931282a89062873106962882),(54,p 0x65525282689062873105962882),(272,p 0x529444d18c50a1082),(707,p 0xa1082)] ?_
  decide +kernel

theorem step39357 : Forces 13 101 9 [1,0,0,0,4,6,0,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step220928 : Forces 13 101 12 [1,8,0,0,4,6,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314207 : Forces 13 101 13 [1,8,11,0,4,6,0,3,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314208 : Forces 13 101 13 [1,8,11,12,4,6,0,3,0,0,5,2] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step314209 : Forces 13 101 13 [1,8,11,0,4,6,12,3,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908)] ?_
  decide +kernel

theorem step384706 : Forces 13 101 14 [1,8,11,0,4,6,0,3,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step384707 : Forces 13 101 14 [1,8,11,13,4,6,0,3,12,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step384708 : Forces 13 101 14 [1,8,11,0,4,6,13,3,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step384709 : Forces 13 101 14 [1,8,11,0,4,6,0,3,12,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step314210 : Forces 13 101 13 [1,8,11,0,4,6,0,3,12,0,5,2] [] Required := by
  refine splitGap ?_ step384706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384707⟩, True.intro⟩, True.intro⟩, step384708⟩, True.intro⟩, True.intro⟩, step384709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314211 : Forces 13 101 13 [1,8,11,0,4,6,0,3,0,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step220929 : Forces 13 101 12 [1,8,11,0,4,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step314207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314208⟩, True.intro⟩, True.intro⟩, step314209⟩, True.intro⟩, step314210⟩, step314211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220930 : Forces 13 101 12 [1,8,0,11,4,6,0,3,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730939441c834618830c2),(454,p 0x1964c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step220931 : Forces 13 101 12 [1,8,0,0,4,6,11,3,0,0,5,2] [] Required := by
  refine priced 10000 [(238,p 0x1964c4a0624e31261892933c618830c2),(1191,p 0x653252812938d24318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step314212 : Forces 13 101 13 [1,8,0,0,4,6,0,3,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step384710 : Forces 13 101 14 [1,8,12,0,4,6,0,3,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step384711 : Forces 13 101 14 [1,8,12,13,4,6,0,3,11,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step384712 : Forces 13 101 14 [1,8,12,0,4,6,13,3,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step384713 : Forces 13 101 14 [1,8,12,0,4,6,0,3,11,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step314213 : Forces 13 101 13 [1,8,12,0,4,6,0,3,11,0,5,2] [] Required := by
  refine splitGap ?_ step384710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384711⟩, True.intro⟩, True.intro⟩, step384712⟩, True.intro⟩, True.intro⟩, step384713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314214 : Forces 13 101 13 [1,8,0,12,4,6,0,3,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step314215 : Forces 13 101 13 [1,8,0,0,4,6,12,3,11,0,5,2] [] Required := by
  refine priced 50 [(4,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d24418820c2)] ?_
  decide +kernel

theorem step384714 : Forces 13 101 14 [1,8,0,0,4,6,0,3,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step440317 : Forces 13 101 16 [1,8,13,0,4,6,0,3,11,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step440318 : Forces 13 101 16 [1,8,13,15,4,6,0,3,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step440319 : Forces 13 101 16 [1,8,13,0,4,6,15,3,11,12,5,2] [] Required := by
  refine collision 4 8 8 11 28 ?_
  decide +kernel

theorem step422408 : Forces 13 101 15 [1,8,13,0,4,6,0,3,11,12,5,2] [] Required := by
  refine splitGap ?_ step440317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440318⟩, True.intro⟩, True.intro⟩, step440319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384715 : Forces 13 101 14 [1,8,13,0,4,6,0,3,11,12,5,2] [] Required := by
  refine advance 7 9 ?_ step422408
  decide +kernel

theorem step384716 : Forces 13 101 14 [1,8,0,13,4,6,0,3,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step384717 : Forces 13 101 14 [1,8,0,0,4,6,13,3,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step314216 : Forces 13 101 13 [1,8,0,0,4,6,0,3,11,12,5,2] [] Required := by
  refine splitGap ?_ step384714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384715⟩, step384716⟩, True.intro⟩, True.intro⟩, step384717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220932 : Forces 13 101 12 [1,8,0,0,4,6,0,3,11,0,5,2] [] Required := by
  refine splitGap ?_ step314212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314213⟩, step314214⟩, True.intro⟩, True.intro⟩, step314215⟩, True.intro⟩, True.intro⟩, step314216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314217 : Forces 13 101 13 [1,8,0,0,4,6,0,3,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step384718 : Forces 13 101 14 [1,8,12,0,4,6,0,3,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384719 : Forces 13 101 14 [1,8,12,13,4,6,0,3,0,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c8)] ?_
  decide +kernel

theorem step384720 : Forces 13 101 14 [1,8,12,0,4,6,13,3,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step384721 : Forces 13 101 14 [1,8,12,0,4,6,0,3,13,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step314218 : Forces 13 101 13 [1,8,12,0,4,6,0,3,0,11,5,2] [] Required := by
  refine splitGap ?_ step384718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384719⟩, True.intro⟩, True.intro⟩, step384720⟩, True.intro⟩, step384721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314219 : Forces 13 101 13 [1,8,0,12,4,6,0,3,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step314220 : Forces 13 101 13 [1,8,0,0,4,6,12,3,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step384722 : Forces 13 101 14 [1,8,0,0,4,6,0,3,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step422409 : Forces 13 101 15 [1,8,13,0,4,6,0,3,12,11,5,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step422410 : Forces 13 101 15 [1,8,13,14,4,6,0,3,12,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step422411 : Forces 13 101 15 [1,8,13,0,4,6,14,3,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step384723 : Forces 13 101 14 [1,8,13,0,4,6,0,3,12,11,5,2] [] Required := by
  refine splitGap ?_ step422409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422410⟩, True.intro⟩, True.intro⟩, step422411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384724 : Forces 13 101 14 [1,8,0,13,4,6,0,3,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step384725 : Forces 13 101 14 [1,8,0,0,4,6,13,3,12,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step314221 : Forces 13 101 13 [1,8,0,0,4,6,0,3,12,11,5,2] [] Required := by
  refine splitGap ?_ step384722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384723⟩, step384724⟩, True.intro⟩, True.intro⟩, step384725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220933 : Forces 13 101 12 [1,8,0,0,4,6,0,3,0,11,5,2] [] Required := by
  refine splitGap ?_ step314217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314218⟩, step314219⟩, True.intro⟩, True.intro⟩, step314220⟩, True.intro⟩, step314221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142931 : Forces 13 101 11 [1,8,0,0,4,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step220928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220929⟩, step220930⟩, True.intro⟩, True.intro⟩, step220931⟩, True.intro⟩, step220932⟩, step220933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82117 : Forces 13 101 10 [1,8,0,0,4,6,0,3,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step142931
  decide +kernel

theorem step39358 : Forces 13 101 9 [1,8,0,0,4,6,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step82117
  decide +kernel

theorem step82118 : Forces 13 101 10 [1,0,8,0,4,6,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step82119 : Forces 13 101 10 [1,9,8,0,4,6,0,3,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step82120 : Forces 13 101 10 [1,0,8,9,4,6,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82121 : Forces 13 101 10 [1,0,8,0,4,6,9,3,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(185,p 0x1964c4a0524e252612928f1883162882),(1667,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step82122 : Forces 13 101 10 [1,0,8,0,4,6,0,3,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step220934 : Forces 13 101 12 [1,0,8,0,4,6,0,3,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step384726 : Forces 13 101 14 [1,11,8,0,4,6,0,3,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384727 : Forces 13 101 14 [1,11,8,13,4,6,0,3,0,9,5,2] [] Required := by
  refine priced 10001 [(335,p 0x64c4a0992730839441c8),(439,p 0x3262504c939841ca),(105,p 0x32625044839841ca),(167,p 0x1525282241cc),(460,p 0x1325282241cc)] ?_
  decide +kernel

theorem step384728 : Forces 13 101 14 [1,11,8,0,4,6,13,3,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step384729 : Forces 13 101 14 [1,11,8,0,4,6,0,3,13,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314222 : Forces 13 101 13 [1,11,8,0,4,6,0,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step384726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384727⟩, True.intro⟩, True.intro⟩, step384728⟩, True.intro⟩, step384729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220935 : Forces 13 101 12 [1,11,8,0,4,6,0,3,0,9,5,2] [] Required := by
  refine advance 0 2 ?_ step314222
  decide +kernel

theorem step220936 : Forces 13 101 12 [1,0,8,11,4,6,0,3,0,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step220937 : Forces 13 101 12 [1,0,8,0,4,6,11,3,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step220938 : Forces 13 101 12 [1,0,8,0,4,6,0,3,11,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step142932 : Forces 13 101 11 [1,0,8,0,4,6,0,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step220934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220935⟩, True.intro⟩, step220936⟩, True.intro⟩, True.intro⟩, step220937⟩, True.intro⟩, step220938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82123 : Forces 13 101 10 [1,0,8,0,4,6,0,3,0,9,5,2] [] Required := by
  refine advance 4 6 ?_ step142932
  decide +kernel

theorem step39359 : Forces 13 101 9 [1,0,8,0,4,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step82118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82119⟩, True.intro⟩, step82120⟩, True.intro⟩, True.intro⟩, step82121⟩, True.intro⟩, step82122⟩, step82123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39360 : Forces 13 101 9 [1,0,0,8,4,6,0,3,0,0,5,2] [] Required := by
  refine priced 9999 [(595,p 0x32c98941324e610728839069a3082),(357,p 0x32c98941324e61072883906922082),(238,p 0xc92948f1ce60a1082),(239,p 0x1925290a1082)] ?_
  decide +kernel

theorem step39361 : Forces 13 101 9 [1,0,0,0,4,6,8,3,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step39362 : Forces 13 101 9 [1,0,0,0,4,6,0,3,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482649cc24e51e6922082),(1,p 0x294a1238a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step82124 : Forces 13 101 10 [1,0,0,0,4,6,0,3,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step82125 : Forces 13 101 10 [1,9,0,0,4,6,0,3,0,8,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step220939 : Forces 13 101 12 [1,0,9,0,4,6,0,3,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step422412 : Forces 13 101 15 [1,11,9,0,4,6,0,3,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step422413 : Forces 13 101 15 [1,11,9,14,4,6,0,3,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step422414 : Forces 13 101 15 [1,11,9,0,4,6,14,3,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step422415 : Forces 13 101 15 [1,11,9,0,4,6,0,3,14,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x992730839468c41852082902),(666,p 0x2641cc20e51a2906)] ?_
  decide +kernel

theorem step384730 : Forces 13 101 14 [1,11,9,0,4,6,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step422412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422413⟩, True.intro⟩, True.intro⟩, step422414⟩, True.intro⟩, step422415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314223 : Forces 13 101 13 [1,11,9,0,4,6,0,3,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step384730
  decide +kernel

theorem step220940 : Forces 13 101 12 [1,11,9,0,4,6,0,3,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step314223
  decide +kernel

theorem step220941 : Forces 13 101 12 [1,0,9,11,4,6,0,3,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step220942 : Forces 13 101 12 [1,0,9,0,4,6,11,3,0,8,5,2] [] Required := by
  refine priced 10004 [(395,p 0x64c4a0624e31261492912083162882),(526,p 0x992940b14830e1882),(658,p 0x264a5014840e1882),(526,p 0x4a5214840e1882)] ?_
  decide +kernel

theorem step220943 : Forces 13 101 12 [1,0,9,0,4,6,0,3,11,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step142933 : Forces 13 101 11 [1,0,9,0,4,6,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step220939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220940⟩, True.intro⟩, step220941⟩, True.intro⟩, True.intro⟩, step220942⟩, True.intro⟩, step220943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82126 : Forces 13 101 10 [1,0,9,0,4,6,0,3,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step142933
  decide +kernel

theorem step82127 : Forces 13 101 10 [1,0,0,9,4,6,0,3,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step82128 : Forces 13 101 10 [1,0,0,0,4,6,9,3,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step82129 : Forces 13 101 10 [1,0,0,0,4,6,0,3,9,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step39363 : Forces 13 101 9 [1,0,0,0,4,6,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step82124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82125⟩, step82126⟩, step82127⟩, True.intro⟩, True.intro⟩, step82128⟩, True.intro⟩, step82129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17711 : Forces 13 101 8 [1,0,0,0,4,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39358⟩, step39359⟩, step39360⟩, True.intro⟩, True.intro⟩, step39361⟩, True.intro⟩, step39362⟩, step39363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8207 : Forces 13 101 7 [1,0,0,0,4,6,0,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17711
  decide +kernel

end Pure13L101
