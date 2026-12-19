import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36488 : Forces 13 101 9 [1,0,5,0,3,0,0,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step36489 : Forces 13 101 9 [1,8,5,0,3,0,0,0,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step36490 : Forces 13 101 9 [1,0,5,8,3,0,0,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step36491 : Forces 13 101 9 [1,0,5,0,3,8,0,0,0,7,4,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step77134 : Forces 13 101 10 [1,0,5,0,3,0,8,0,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step77135 : Forces 13 101 10 [1,9,5,0,3,0,8,0,0,7,4,2] [] Required := by
  refine priced 10001 [(1429,p 0x32990838f1cc5162906),(1428,p 0x2a890838f18c5162106),(2857,p 0x4210)] ?_
  decide +kernel

theorem step77136 : Forces 13 101 10 [1,0,5,9,3,0,8,0,0,7,4,2] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831439881cc3162882),(2,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step77137 : Forces 13 101 10 [1,0,5,0,3,9,8,0,0,7,4,2] [] Required := by
  refine priced 20 [(1,p 0xca6420e210610828d14830e1882),(1,p 0xca6420e210610828b14830e1882),(1,p 0xba6420e210610828b14830e1882),(1,p 0x2e990838b14830e1882),(1,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step137236 : Forces 13 101 11 [1,0,5,0,3,0,8,9,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step137237 : Forces 13 101 11 [1,10,5,0,3,0,8,9,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step137238 : Forces 13 101 11 [1,0,5,10,3,0,8,9,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step137239 : Forces 13 101 11 [1,0,5,0,3,10,8,9,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step137240 : Forces 13 101 11 [1,0,5,0,3,0,8,9,10,7,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step77138 : Forces 13 101 10 [1,0,5,0,3,0,8,9,0,7,4,2] [] Required := by
  refine splitGap ?_ step137236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137237⟩, True.intro⟩, step137238⟩, True.intro⟩, step137239⟩, True.intro⟩, True.intro⟩, step137240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77139 : Forces 13 101 10 [1,0,5,0,3,0,8,0,9,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36492 : Forces 13 101 9 [1,0,5,0,3,0,8,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step77134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77135⟩, True.intro⟩, step77136⟩, True.intro⟩, step77137⟩, True.intro⟩, step77138⟩, step77139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77140 : Forces 13 101 10 [1,0,5,0,3,0,0,8,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step77141 : Forces 13 101 10 [1,9,5,0,3,0,0,8,0,7,4,2] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(1667,p 0x1294913463142108)] ?_
  decide +kernel

theorem step77142 : Forces 13 101 10 [1,0,5,9,3,0,0,8,0,7,4,2] [] Required := by
  refine priced 10001 [(333,p 0xc98941344831441881cc3162882),(834,p 0xc989411447314318818c3162882),(166,p 0x264a5044f18c50e1882)] ?_
  decide +kernel

theorem step137241 : Forces 13 101 11 [1,0,5,0,3,9,0,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step137242 : Forces 13 101 11 [1,10,5,0,3,9,0,8,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step137243 : Forces 13 101 11 [1,0,5,10,3,9,0,8,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step137244 : Forces 13 101 11 [1,0,5,0,3,9,10,8,0,7,4,2] [] Required := by
  refine priced 10 [(2,p 0xc92940d14830e1882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step137245 : Forces 13 101 11 [1,0,5,0,3,9,0,8,10,7,4,2] [] Required := by
  refine priced 10003 [(385,p 0x1520e610728f1883162882),(769,p 0x1120e610728d14830e1882),(1923,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step77143 : Forces 13 101 10 [1,0,5,0,3,9,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step137241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137242⟩, True.intro⟩, step137243⟩, True.intro⟩, True.intro⟩, step137244⟩, True.intro⟩, step137245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137246 : Forces 13 101 11 [1,0,5,0,3,0,9,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step137247 : Forces 13 101 11 [1,10,5,0,3,0,9,8,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step137248 : Forces 13 101 11 [1,0,5,10,3,0,9,8,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step137249 : Forces 13 101 11 [1,0,5,0,3,10,9,8,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step137250 : Forces 13 101 11 [1,0,5,0,3,0,9,8,10,7,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step77144 : Forces 13 101 10 [1,0,5,0,3,0,9,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step137246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137247⟩, True.intro⟩, step137248⟩, True.intro⟩, step137249⟩, True.intro⟩, True.intro⟩, step137250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77145 : Forces 13 101 10 [1,0,5,0,3,0,0,8,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step36493 : Forces 13 101 9 [1,0,5,0,3,0,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step77140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77141⟩, True.intro⟩, step77142⟩, True.intro⟩, step77143⟩, step77144⟩, True.intro⟩, step77145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36494 : Forces 13 101 9 [1,0,5,0,3,0,0,0,8,7,4,2] [] Required := by
  refine priced 8 [(1,p 0xaa678e628b14830e1882),(1,p 0x9a278c628b14830e1882)] ?_
  decide +kernel

theorem step16371 : Forces 13 101 8 [1,0,5,0,3,0,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step36488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36489⟩, True.intro⟩, step36490⟩, True.intro⟩, step36491⟩, step36492⟩, step36493⟩, step36494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2973 : Forces 13 101 6 [1,0,0,5,3,0,0,0,0,0,4,2] [] Required := by
  refine priced 9998 [(441,p 0xcb2caa89062883106962882),(294,p 0xcb2ca689062873106962882),(294,p 0xcb2aa689062873105962882),(442,p 0x5d344f18c60a1082),(147,p 0x12948f18c60a1082),(294,p 0x4a521ce70a1082)] ?_
  decide +kernel

theorem step16372 : Forces 13 101 8 [1,0,0,0,3,5,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc20e51e5962882),(1,p 0xcb29a641cc1ce51a4922082),(1,p 0x6534d11ce61638e1882)] ?_
  decide +kernel

theorem step16373 : Forces 13 101 8 [1,7,0,0,3,5,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step77146 : Forces 13 101 10 [1,0,7,0,3,5,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step213802 : Forces 13 101 12 [1,9,7,0,3,5,0,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step213803 : Forces 13 101 12 [1,9,7,11,3,5,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step213804 : Forces 13 101 12 [1,9,7,0,3,5,11,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step306355 : Forces 13 101 13 [1,9,7,0,3,5,0,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306356 : Forces 13 101 13 [1,9,7,12,3,5,0,11,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step306357 : Forces 13 101 13 [1,9,7,0,3,5,12,11,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step379074 : Forces 13 101 14 [1,9,7,0,3,5,0,11,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379075 : Forces 13 101 14 [1,9,7,13,3,5,0,11,12,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step419485 : Forces 13 101 15 [1,9,7,0,3,5,13,11,12,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419486 : Forces 13 101 15 [1,9,7,14,3,5,13,11,12,0,4,2] [] Required := by
  refine collision 2 5 6 8 24 ?_
  decide +kernel

theorem step419487 : Forces 13 101 15 [1,9,7,0,3,5,13,11,12,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step379076 : Forces 13 101 14 [1,9,7,0,3,5,13,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step419485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379077 : Forces 13 101 14 [1,9,7,0,3,5,0,11,12,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306358 : Forces 13 101 13 [1,9,7,0,3,5,0,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step379074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379075⟩, True.intro⟩, True.intro⟩, step379076⟩, True.intro⟩, True.intro⟩, step379077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306359 : Forces 13 101 13 [1,9,7,0,3,5,0,11,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step213805 : Forces 13 101 12 [1,9,7,0,3,5,0,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step306355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306356⟩, True.intro⟩, True.intro⟩, step306357⟩, True.intro⟩, step306358⟩, step306359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306360 : Forces 13 101 13 [1,9,7,0,3,5,0,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306361 : Forces 13 101 13 [1,9,7,12,3,5,0,0,11,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step306362 : Forces 13 101 13 [1,9,7,0,3,5,12,0,11,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step379078 : Forces 13 101 14 [1,9,7,0,3,5,0,12,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379079 : Forces 13 101 14 [1,9,7,13,3,5,0,12,11,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step419488 : Forces 13 101 15 [1,9,7,0,3,5,13,12,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419489 : Forces 13 101 15 [1,9,7,14,3,5,13,12,11,0,4,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step419490 : Forces 13 101 15 [1,9,7,0,3,5,13,12,11,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step379080 : Forces 13 101 14 [1,9,7,0,3,5,13,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step419488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379081 : Forces 13 101 14 [1,9,7,0,3,5,0,12,11,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306363 : Forces 13 101 13 [1,9,7,0,3,5,0,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step379078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379079⟩, True.intro⟩, True.intro⟩, step379080⟩, True.intro⟩, True.intro⟩, step379081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306364 : Forces 13 101 13 [1,9,7,0,3,5,0,0,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step213806 : Forces 13 101 12 [1,9,7,0,3,5,0,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step306360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306361⟩, True.intro⟩, True.intro⟩, step306362⟩, step306363⟩, True.intro⟩, step306364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213807 : Forces 13 101 12 [1,9,7,0,3,5,0,0,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137251 : Forces 13 101 11 [1,9,7,0,3,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step213802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213803⟩, True.intro⟩, True.intro⟩, step213804⟩, step213805⟩, step213806⟩, step213807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77147 : Forces 13 101 10 [1,9,7,0,3,5,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137251
  decide +kernel

theorem step77148 : Forces 13 101 10 [1,0,7,9,3,5,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step137252 : Forces 13 101 11 [1,0,7,0,3,5,9,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step137253 : Forces 13 101 11 [1,10,7,0,3,5,9,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step137254 : Forces 13 101 11 [1,0,7,10,3,5,9,0,0,0,4,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step137255 : Forces 13 101 11 [1,0,7,0,3,5,9,10,0,0,4,2] [] Required := by
  refine priced 10001 [(288,p 0x1964c4a0624e312618929320831e3882),(136,p 0x1964b4a04a4e25261292911c831a3082),(1243,p 0xca64a5014840e1882),(106,p 0x25290a1082)] ?_
  decide +kernel

theorem step213808 : Forces 13 101 12 [1,0,7,0,3,5,9,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step379082 : Forces 13 101 14 [1,11,7,0,3,5,9,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379083 : Forces 13 101 14 [1,11,7,13,3,5,9,0,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439075 : Forces 13 101 16 [1,11,7,0,3,5,9,13,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439076 : Forces 13 101 16 [1,11,7,15,3,5,9,13,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step439077 : Forces 13 101 16 [1,11,7,0,3,5,9,13,10,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step419491 : Forces 13 101 15 [1,11,7,0,3,5,9,13,10,0,4,2] [] Required := by
  refine splitGap ?_ step439075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379084 : Forces 13 101 14 [1,11,7,0,3,5,9,13,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step419491
  decide +kernel

theorem step379085 : Forces 13 101 14 [1,11,7,0,3,5,9,0,10,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step306365 : Forces 13 101 13 [1,11,7,0,3,5,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step379082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379084⟩, True.intro⟩, step379085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213809 : Forces 13 101 12 [1,11,7,0,3,5,9,0,10,0,4,2] [] Required := by
  refine advance 0 2 ?_ step306365
  decide +kernel

theorem step213810 : Forces 13 101 12 [1,0,7,11,3,5,9,0,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step213811 : Forces 13 101 12 [1,0,7,0,3,5,9,11,10,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step213812 : Forces 13 101 12 [1,0,7,0,3,5,9,0,10,11,4,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step137256 : Forces 13 101 11 [1,0,7,0,3,5,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step213808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213809⟩, True.intro⟩, step213810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213811⟩, True.intro⟩, step213812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137257 : Forces 13 101 11 [1,0,7,0,3,5,9,0,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step77149 : Forces 13 101 10 [1,0,7,0,3,5,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step137252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137253⟩, True.intro⟩, step137254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137255⟩, step137256⟩, step137257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137258 : Forces 13 101 11 [1,0,7,0,3,5,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step306366 : Forces 13 101 13 [1,10,7,0,3,5,0,9,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306367 : Forces 13 101 13 [1,10,7,12,3,5,0,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step306368 : Forces 13 101 13 [1,10,7,0,3,5,12,9,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step379086 : Forces 13 101 14 [1,10,7,0,3,5,0,9,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379087 : Forces 13 101 14 [1,10,7,13,3,5,0,9,12,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step379088 : Forces 13 101 14 [1,10,7,0,3,5,13,9,12,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step379089 : Forces 13 101 14 [1,10,7,0,3,5,0,9,12,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306369 : Forces 13 101 13 [1,10,7,0,3,5,0,9,12,0,4,2] [] Required := by
  refine splitGap ?_ step379086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379087⟩, True.intro⟩, True.intro⟩, step379088⟩, True.intro⟩, True.intro⟩, step379089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306370 : Forces 13 101 13 [1,10,7,0,3,5,0,9,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step213813 : Forces 13 101 12 [1,10,7,0,3,5,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step306366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306367⟩, True.intro⟩, True.intro⟩, step306368⟩, True.intro⟩, step306369⟩, step306370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137259 : Forces 13 101 11 [1,10,7,0,3,5,0,9,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step213813
  decide +kernel

theorem step137260 : Forces 13 101 11 [1,0,7,10,3,5,0,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step137261 : Forces 13 101 11 [1,0,7,0,3,5,10,9,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x1964c4a0524e25261292911c831a3082),(735,p 0x659252812938d14830e1882),(1030,p 0x32a92940d10830e1882),(735,p 0x25290a1082)] ?_
  decide +kernel

theorem step213814 : Forces 13 101 12 [1,0,7,0,3,5,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step213815 : Forces 13 101 12 [1,11,7,0,3,5,0,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step213816 : Forces 13 101 12 [1,0,7,11,3,5,0,9,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step213817 : Forces 13 101 12 [1,0,7,0,3,5,11,9,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step213818 : Forces 13 101 12 [1,0,7,0,3,5,0,9,10,11,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137262 : Forces 13 101 11 [1,0,7,0,3,5,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step213814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213815⟩, True.intro⟩, step213816⟩, True.intro⟩, True.intro⟩, step213817⟩, True.intro⟩, True.intro⟩, step213818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213819 : Forces 13 101 12 [1,0,7,0,3,5,0,9,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step379090 : Forces 13 101 14 [1,11,7,0,3,5,0,9,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379091 : Forces 13 101 14 [1,11,7,13,3,5,0,9,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step379092 : Forces 13 101 14 [1,11,7,0,3,5,13,9,0,10,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step439078 : Forces 13 101 16 [1,11,7,0,3,5,0,9,13,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439079 : Forces 13 101 16 [1,11,7,15,3,5,0,9,13,10,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step439080 : Forces 13 101 16 [1,11,7,0,3,5,15,9,13,10,4,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step419492 : Forces 13 101 15 [1,11,7,0,3,5,0,9,13,10,4,2] [] Required := by
  refine splitGap ?_ step439078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439079⟩, True.intro⟩, True.intro⟩, step439080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379093 : Forces 13 101 14 [1,11,7,0,3,5,0,9,13,10,4,2] [] Required := by
  refine advance 9 11 ?_ step419492
  decide +kernel

theorem step306371 : Forces 13 101 13 [1,11,7,0,3,5,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step379090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379091⟩, True.intro⟩, True.intro⟩, step379092⟩, True.intro⟩, step379093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213820 : Forces 13 101 12 [1,11,7,0,3,5,0,9,0,10,4,2] [] Required := by
  refine advance 0 2 ?_ step306371
  decide +kernel

theorem step213821 : Forces 13 101 12 [1,0,7,11,3,5,0,9,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step213822 : Forces 13 101 12 [1,0,7,0,3,5,11,9,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step213823 : Forces 13 101 12 [1,0,7,0,3,5,0,9,11,10,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137263 : Forces 13 101 11 [1,0,7,0,3,5,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step213819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213820⟩, True.intro⟩, step213821⟩, True.intro⟩, True.intro⟩, step213822⟩, True.intro⟩, step213823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77150 : Forces 13 101 10 [1,0,7,0,3,5,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step137258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137259⟩, True.intro⟩, step137260⟩, True.intro⟩, True.intro⟩, step137261⟩, True.intro⟩, step137262⟩, step137263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137264 : Forces 13 101 11 [1,0,7,0,3,5,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step306372 : Forces 13 101 13 [1,10,7,0,3,5,0,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306373 : Forces 13 101 13 [1,10,7,12,3,5,0,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step306374 : Forces 13 101 13 [1,10,7,0,3,5,12,0,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step379094 : Forces 13 101 14 [1,10,7,0,3,5,0,12,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379095 : Forces 13 101 14 [1,10,7,13,3,5,0,12,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step379096 : Forces 13 101 14 [1,10,7,0,3,5,13,12,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step379097 : Forces 13 101 14 [1,10,7,0,3,5,0,12,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306375 : Forces 13 101 13 [1,10,7,0,3,5,0,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step379094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379095⟩, True.intro⟩, True.intro⟩, step379096⟩, True.intro⟩, True.intro⟩, step379097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306376 : Forces 13 101 13 [1,10,7,0,3,5,0,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step213824 : Forces 13 101 12 [1,10,7,0,3,5,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step306372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306373⟩, True.intro⟩, True.intro⟩, step306374⟩, step306375⟩, True.intro⟩, step306376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137265 : Forces 13 101 11 [1,10,7,0,3,5,0,0,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step213824
  decide +kernel

theorem step137266 : Forces 13 101 11 [1,0,7,10,3,5,0,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step213825 : Forces 13 101 12 [1,0,7,0,3,5,10,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step213826 : Forces 13 101 12 [1,11,7,0,3,5,10,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step213827 : Forces 13 101 12 [1,0,7,11,3,5,10,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step213828 : Forces 13 101 12 [1,0,7,0,3,5,10,11,9,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step213829 : Forces 13 101 12 [1,0,7,0,3,5,10,0,9,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step137267 : Forces 13 101 11 [1,0,7,0,3,5,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step213825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213826⟩, True.intro⟩, step213827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213828⟩, True.intro⟩, step213829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213830 : Forces 13 101 12 [1,0,7,0,3,5,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step213831 : Forces 13 101 12 [1,11,7,0,3,5,0,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step213832 : Forces 13 101 12 [1,0,7,11,3,5,0,10,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step213833 : Forces 13 101 12 [1,0,7,0,3,5,11,10,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step213834 : Forces 13 101 12 [1,0,7,0,3,5,0,10,9,11,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137268 : Forces 13 101 11 [1,0,7,0,3,5,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step213830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213831⟩, True.intro⟩, step213832⟩, True.intro⟩, True.intro⟩, step213833⟩, True.intro⟩, True.intro⟩, step213834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137269 : Forces 13 101 11 [1,0,7,0,3,5,0,0,9,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step77151 : Forces 13 101 10 [1,0,7,0,3,5,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step137264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137265⟩, True.intro⟩, step137266⟩, True.intro⟩, True.intro⟩, step137267⟩, step137268⟩, True.intro⟩, step137269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137270 : Forces 13 101 11 [1,0,7,0,3,5,0,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step137271 : Forces 13 101 11 [1,10,7,0,3,5,0,0,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c2108)] ?_
  decide +kernel

theorem step137272 : Forces 13 101 11 [1,0,7,10,3,5,0,0,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step137273 : Forces 13 101 11 [1,0,7,0,3,5,10,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step213835 : Forces 13 101 12 [1,0,7,0,3,5,0,10,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step419493 : Forces 13 101 15 [1,11,7,0,3,5,0,10,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419494 : Forces 13 101 15 [1,11,7,14,3,5,0,10,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step419495 : Forces 13 101 15 [1,11,7,0,3,5,14,10,0,9,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step446986 : Forces 13 101 17 [1,11,7,0,3,5,0,10,14,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446987 : Forces 13 101 17 [1,11,7,16,3,5,0,10,14,9,4,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step446988 : Forces 13 101 17 [1,11,7,0,3,5,16,10,14,9,4,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step439081 : Forces 13 101 16 [1,11,7,0,3,5,0,10,14,9,4,2] [] Required := by
  refine splitGap ?_ step446986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446987⟩, True.intro⟩, True.intro⟩, step446988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419496 : Forces 13 101 15 [1,11,7,0,3,5,0,10,14,9,4,2] [] Required := by
  refine advance 9 12 ?_ step439081
  decide +kernel

theorem step379098 : Forces 13 101 14 [1,11,7,0,3,5,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step419493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419494⟩, True.intro⟩, True.intro⟩, step419495⟩, True.intro⟩, step419496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306377 : Forces 13 101 13 [1,11,7,0,3,5,0,10,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step379098
  decide +kernel

theorem step213836 : Forces 13 101 12 [1,11,7,0,3,5,0,10,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step306377
  decide +kernel

theorem step213837 : Forces 13 101 12 [1,0,7,11,3,5,0,10,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step213838 : Forces 13 101 12 [1,0,7,0,3,5,11,10,0,9,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step213839 : Forces 13 101 12 [1,0,7,0,3,5,0,10,11,9,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137274 : Forces 13 101 11 [1,0,7,0,3,5,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step213835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213836⟩, True.intro⟩, step213837⟩, True.intro⟩, True.intro⟩, step213838⟩, True.intro⟩, step213839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137275 : Forces 13 101 11 [1,0,7,0,3,5,0,0,10,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step77152 : Forces 13 101 10 [1,0,7,0,3,5,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step137270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137271⟩, True.intro⟩, step137272⟩, True.intro⟩, True.intro⟩, step137273⟩, step137274⟩, step137275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36495 : Forces 13 101 9 [1,0,7,0,3,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step77146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77147⟩, True.intro⟩, step77148⟩, True.intro⟩, True.intro⟩, step77149⟩, step77150⟩, step77151⟩, step77152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16374 : Forces 13 101 8 [1,0,7,0,3,5,0,0,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step36495
  decide +kernel

theorem step16375 : Forces 13 101 8 [1,0,0,7,3,5,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(616,p 0x65965524e612728839079a3082),(142,p 0x65965320e610728739069a3082),(285,p 0x32aa278e730739438a1082),(142,p 0x65521080a1082),(284,p 0x65321080a1082)] ?_
  decide +kernel

theorem step16376 : Forces 13 101 8 [1,0,0,0,3,5,7,0,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x6594c941c420c21051e58e1882),(2,p 0x55321081238a1082)] ?_
  decide +kernel

end Pure13L101
