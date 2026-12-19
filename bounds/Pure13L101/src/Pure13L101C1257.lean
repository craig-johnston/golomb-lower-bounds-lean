import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step79043 : Forces 13 101 10 [1,0,0,0,5,3,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step216444 : Forces 13 101 12 [1,9,0,0,5,3,0,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step309226 : Forces 13 101 13 [1,9,11,0,5,3,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step309227 : Forces 13 101 13 [1,9,11,12,5,3,0,7,0,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step309228 : Forces 13 101 13 [1,9,11,0,5,3,12,7,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step381103 : Forces 13 101 14 [1,9,11,0,5,3,0,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381104 : Forces 13 101 14 [1,9,11,13,5,3,0,7,12,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step381105 : Forces 13 101 14 [1,9,11,0,5,3,13,7,12,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step381106 : Forces 13 101 14 [1,9,11,0,5,3,0,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step309229 : Forces 13 101 13 [1,9,11,0,5,3,0,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step381103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381104⟩, True.intro⟩, True.intro⟩, step381105⟩, True.intro⟩, True.intro⟩, step381106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381107 : Forces 13 101 14 [1,9,11,0,5,3,0,7,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step381108 : Forces 13 101 14 [1,9,11,13,5,3,0,7,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step381109 : Forces 13 101 14 [1,9,11,0,5,3,13,7,0,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step381110 : Forces 13 101 14 [1,9,11,0,5,3,0,7,13,12,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step309230 : Forces 13 101 13 [1,9,11,0,5,3,0,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step381107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381108⟩, True.intro⟩, True.intro⟩, step381109⟩, True.intro⟩, step381110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216445 : Forces 13 101 12 [1,9,11,0,5,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step309226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309227⟩, True.intro⟩, True.intro⟩, step309228⟩, True.intro⟩, step309229⟩, step309230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216446 : Forces 13 101 12 [1,9,0,11,5,3,0,7,0,0,4,2] [] Required := by
  refine priced 9998 [(278,p 0x1964c4a0a92730939441c83c618830c2),(278,p 0x1964c4a0992730939441c83c618830c2),(277,p 0x1964c4a0992730939441c834518828c2)] ?_
  decide +kernel

theorem step216447 : Forces 13 101 12 [1,9,0,0,5,3,11,7,0,0,4,2] [] Required := by
  refine priced 10006 [(127,p 0x1964c4a0624e31261892954c818840c2),(126,p 0x1964c4a0624e312616929344718838c2),(127,p 0x1964c4a0624e292612929344618830c2),(1266,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step309231 : Forces 13 101 13 [1,9,0,0,5,3,0,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step381111 : Forces 13 101 14 [1,9,12,0,5,3,0,7,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381112 : Forces 13 101 14 [1,9,12,13,5,3,0,7,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step381113 : Forces 13 101 14 [1,9,12,0,5,3,13,7,11,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step420544 : Forces 13 101 15 [1,9,12,0,5,3,0,7,11,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420545 : Forces 13 101 15 [1,9,12,14,5,3,0,7,11,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step420546 : Forces 13 101 15 [1,9,12,0,5,3,14,7,11,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step381114 : Forces 13 101 14 [1,9,12,0,5,3,0,7,11,13,4,2] [] Required := by
  refine splitGap ?_ step420544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420545⟩, True.intro⟩, True.intro⟩, step420546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309232 : Forces 13 101 13 [1,9,12,0,5,3,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step381111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381112⟩, True.intro⟩, True.intro⟩, step381113⟩, True.intro⟩, True.intro⟩, step381114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309233 : Forces 13 101 13 [1,9,0,12,5,3,0,7,11,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step309234 : Forces 13 101 13 [1,9,0,0,5,3,12,7,11,0,4,2] [] Required := by
  refine priced 10006 [(462,p 0xc98a48c520628e314616a29344718838c2),(307,p 0x19314914a40d24318818c2)] ?_
  decide +kernel

theorem step309235 : Forces 13 101 13 [1,9,0,0,5,3,0,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step216448 : Forces 13 101 12 [1,9,0,0,5,3,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step309231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309232⟩, step309233⟩, True.intro⟩, True.intro⟩, step309234⟩, True.intro⟩, True.intro⟩, step309235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309236 : Forces 13 101 13 [1,9,0,0,5,3,0,7,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step381115 : Forces 13 101 14 [1,9,12,0,5,3,0,7,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step381116 : Forces 13 101 14 [1,9,12,13,5,3,0,7,0,11,4,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step381117 : Forces 13 101 14 [1,9,12,0,5,3,13,7,0,11,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step420547 : Forces 13 101 15 [1,9,12,0,5,3,0,7,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420548 : Forces 13 101 15 [1,9,12,14,5,3,0,7,13,11,4,2] [] Required := by
  refine collision 1 4 7 11 35 ?_
  decide +kernel

theorem step420549 : Forces 13 101 15 [1,9,12,0,5,3,14,7,13,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step381118 : Forces 13 101 14 [1,9,12,0,5,3,0,7,13,11,4,2] [] Required := by
  refine splitGap ?_ step420547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420548⟩, True.intro⟩, True.intro⟩, step420549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309237 : Forces 13 101 13 [1,9,12,0,5,3,0,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step381115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381116⟩, True.intro⟩, True.intro⟩, step381117⟩, True.intro⟩, step381118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309238 : Forces 13 101 13 [1,9,0,12,5,3,0,7,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step309239 : Forces 13 101 13 [1,9,0,0,5,3,12,7,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step381119 : Forces 13 101 14 [1,9,0,0,5,3,0,7,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step381120 : Forces 13 101 14 [1,9,13,0,5,3,0,7,12,11,4,2] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step420550 : Forces 13 101 15 [1,9,0,13,5,3,0,7,12,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420551 : Forces 13 101 15 [1,9,14,13,5,3,0,7,12,11,4,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step420552 : Forces 13 101 15 [1,9,0,13,5,3,14,7,12,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step381121 : Forces 13 101 14 [1,9,0,13,5,3,0,7,12,11,4,2] [] Required := by
  refine splitGap ?_ step420550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381122 : Forces 13 101 14 [1,9,0,0,5,3,13,7,12,11,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step309240 : Forces 13 101 13 [1,9,0,0,5,3,0,7,12,11,4,2] [] Required := by
  refine splitGap ?_ step381119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381120⟩, step381121⟩, True.intro⟩, True.intro⟩, step381122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216449 : Forces 13 101 12 [1,9,0,0,5,3,0,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step309236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309237⟩, step309238⟩, True.intro⟩, True.intro⟩, step309239⟩, True.intro⟩, step309240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139372 : Forces 13 101 11 [1,9,0,0,5,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step216444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216445⟩, step216446⟩, True.intro⟩, True.intro⟩, step216447⟩, True.intro⟩, step216448⟩, step216449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79044 : Forces 13 101 10 [1,9,0,0,5,3,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139372
  decide +kernel

theorem step139373 : Forces 13 101 11 [1,0,9,0,5,3,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step309241 : Forces 13 101 13 [1,10,9,0,5,3,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step309242 : Forces 13 101 13 [1,10,9,12,5,3,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step309243 : Forces 13 101 13 [1,10,9,0,5,3,12,7,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step309244 : Forces 13 101 13 [1,10,9,0,5,3,0,7,12,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step381123 : Forces 13 101 14 [1,10,9,0,5,3,0,7,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step381124 : Forces 13 101 14 [1,10,9,13,5,3,0,7,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step381125 : Forces 13 101 14 [1,10,9,0,5,3,13,7,0,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step381126 : Forces 13 101 14 [1,10,9,0,5,3,0,7,13,12,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step309245 : Forces 13 101 13 [1,10,9,0,5,3,0,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step381123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381124⟩, True.intro⟩, True.intro⟩, step381125⟩, True.intro⟩, step381126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216450 : Forces 13 101 12 [1,10,9,0,5,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step309241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309242⟩, True.intro⟩, True.intro⟩, step309243⟩, True.intro⟩, step309244⟩, step309245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139374 : Forces 13 101 11 [1,10,9,0,5,3,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216450
  decide +kernel

theorem step139375 : Forces 13 101 11 [1,0,9,10,5,3,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step139376 : Forces 13 101 11 [1,0,9,0,5,3,10,7,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x1964c4a0524e25261292911c831a3082),(735,p 0x659252812938d14830e1882),(1030,p 0x32a92940d10830e1882),(735,p 0x25290a1082)] ?_
  decide +kernel

theorem step139377 : Forces 13 101 11 [1,0,9,0,5,3,0,7,10,0,4,2] [] Required := by
  refine priced 10001 [(494,p 0x19314918a41324e612728f1883162882),(123,p 0x19314918a41324e612728d1883122082),(371,p 0x19314918a41324e610728d1883122082),(123,p 0x19314918a41324e610728d14830e1882)] ?_
  decide +kernel

theorem step216451 : Forces 13 101 12 [1,0,9,0,5,3,0,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step381127 : Forces 13 101 14 [1,11,9,0,5,3,0,7,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step381128 : Forces 13 101 14 [1,11,9,13,5,3,0,7,0,10,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step381129 : Forces 13 101 14 [1,11,9,0,5,3,13,7,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step381130 : Forces 13 101 14 [1,11,9,0,5,3,0,7,13,10,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step309246 : Forces 13 101 13 [1,11,9,0,5,3,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step381127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381128⟩, True.intro⟩, True.intro⟩, step381129⟩, True.intro⟩, step381130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216452 : Forces 13 101 12 [1,11,9,0,5,3,0,7,0,10,4,2] [] Required := by
  refine advance 0 2 ?_ step309246
  decide +kernel

theorem step216453 : Forces 13 101 12 [1,0,9,11,5,3,0,7,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step216454 : Forces 13 101 12 [1,0,9,0,5,3,11,7,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step216455 : Forces 13 101 12 [1,0,9,0,5,3,0,7,11,10,4,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step139378 : Forces 13 101 11 [1,0,9,0,5,3,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step216451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216452⟩, True.intro⟩, step216453⟩, True.intro⟩, True.intro⟩, step216454⟩, True.intro⟩, step216455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79045 : Forces 13 101 10 [1,0,9,0,5,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step139373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139374⟩, True.intro⟩, step139375⟩, True.intro⟩, True.intro⟩, step139376⟩, True.intro⟩, step139377⟩, step139378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79046 : Forces 13 101 10 [1,0,0,9,5,3,0,7,0,0,4,2] [] Required := by
  refine priced 5001 [(185,p 0x32c98941524e612728839069a3082),(93,p 0x32c98941524e61272883906962882),(185,p 0x32c98941320e61072883906962882)] ?_
  decide +kernel

theorem step79047 : Forces 13 101 10 [1,0,0,0,5,3,9,7,0,0,4,2] [] Required := by
  refine priced 10006 [(42,p 0x32c98940c49c624c31252e9a24082),(251,p 0x32c98940c49c624c3125269a24082),(42,p 0x32c98940c49c624c31252679a3082),(1297,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step79048 : Forces 13 101 10 [1,0,0,0,5,3,0,7,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x32629231482649cc24e51e6962882),(527,p 0x32629231482649cc24e51a6922082),(526,p 0xa52838a1082)] ?_
  decide +kernel

theorem step139379 : Forces 13 101 11 [1,0,0,0,5,3,0,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step309247 : Forces 13 101 13 [1,10,0,0,5,3,0,7,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step420553 : Forces 13 101 15 [1,10,12,0,5,3,0,7,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step420554 : Forces 13 101 15 [1,10,12,14,5,3,0,7,0,9,4,2] [] Required := by
  refine collision 1 3 3 6 22 ?_
  decide +kernel

theorem step420555 : Forces 13 101 15 [1,10,12,0,5,3,14,7,0,9,4,2] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step420556 : Forces 13 101 15 [1,10,12,0,5,3,0,7,14,9,4,2] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step381131 : Forces 13 101 14 [1,10,12,0,5,3,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step420553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420554⟩, True.intro⟩, True.intro⟩, step420555⟩, True.intro⟩, step420556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309248 : Forces 13 101 13 [1,10,12,0,5,3,0,7,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step381131
  decide +kernel

theorem step309249 : Forces 13 101 13 [1,10,0,12,5,3,0,7,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step309250 : Forces 13 101 13 [1,10,0,0,5,3,12,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step309251 : Forces 13 101 13 [1,10,0,0,5,3,0,7,12,9,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e610728d24318818c2),(4285,p 0x1218c6)] ?_
  decide +kernel

theorem step216456 : Forces 13 101 12 [1,10,0,0,5,3,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step309247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309248⟩, step309249⟩, True.intro⟩, True.intro⟩, step309250⟩, True.intro⟩, step309251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139380 : Forces 13 101 11 [1,10,0,0,5,3,0,7,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step216456
  decide +kernel

theorem step216457 : Forces 13 101 12 [1,0,10,0,5,3,0,7,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step420557 : Forces 13 101 15 [1,11,10,0,5,3,0,7,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step420558 : Forces 13 101 15 [1,11,10,14,5,3,0,7,0,9,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step420559 : Forces 13 101 15 [1,11,10,0,5,3,14,7,0,9,4,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step420560 : Forces 13 101 15 [1,11,10,0,5,3,0,7,14,9,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step381132 : Forces 13 101 14 [1,11,10,0,5,3,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step420557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420558⟩, True.intro⟩, True.intro⟩, step420559⟩, True.intro⟩, step420560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309252 : Forces 13 101 13 [1,11,10,0,5,3,0,7,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step381132
  decide +kernel

theorem step216458 : Forces 13 101 12 [1,11,10,0,5,3,0,7,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step309252
  decide +kernel

theorem step216459 : Forces 13 101 12 [1,0,10,11,5,3,0,7,0,9,4,2] [] Required := by
  refine priced 10000 [(833,p 0x3262504c939841ca1ce4162882),(834,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step216460 : Forces 13 101 12 [1,0,10,0,5,3,11,7,0,9,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step216461 : Forces 13 101 12 [1,0,10,0,5,3,0,7,11,9,4,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step139381 : Forces 13 101 11 [1,0,10,0,5,3,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step216457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216458⟩, True.intro⟩, step216459⟩, True.intro⟩, True.intro⟩, step216460⟩, True.intro⟩, step216461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139382 : Forces 13 101 11 [1,0,0,10,5,3,0,7,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step139383 : Forces 13 101 11 [1,0,0,0,5,3,10,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step139384 : Forces 13 101 11 [1,0,0,0,5,3,0,7,10,9,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x2641cc20e51a68e1882),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step79049 : Forces 13 101 10 [1,0,0,0,5,3,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step139379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139380⟩, step139381⟩, step139382⟩, True.intro⟩, True.intro⟩, step139383⟩, True.intro⟩, step139384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37565 : Forces 13 101 9 [1,0,0,0,5,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step79043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79044⟩, step79045⟩, step79046⟩, True.intro⟩, True.intro⟩, step79047⟩, True.intro⟩, step79048⟩, step79049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16871 : Forces 13 101 8 [1,0,0,0,5,3,0,7,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step37565
  decide +kernel

theorem step79050 : Forces 13 101 10 [1,0,0,0,5,3,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step216462 : Forces 13 101 12 [1,9,0,0,5,3,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step309253 : Forces 13 101 13 [1,9,11,0,5,3,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step309254 : Forces 13 101 13 [1,9,11,12,5,3,0,0,7,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step309255 : Forces 13 101 13 [1,9,11,0,5,3,12,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step381133 : Forces 13 101 14 [1,9,11,0,5,3,0,12,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381134 : Forces 13 101 14 [1,9,11,13,5,3,0,12,7,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step381135 : Forces 13 101 14 [1,9,11,0,5,3,13,12,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step381136 : Forces 13 101 14 [1,9,11,0,5,3,0,12,7,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step309256 : Forces 13 101 13 [1,9,11,0,5,3,0,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step381133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381134⟩, True.intro⟩, True.intro⟩, step381135⟩, True.intro⟩, True.intro⟩, step381136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309257 : Forces 13 101 13 [1,9,11,0,5,3,0,0,7,12,4,2] [] Required := by
  refine priced 4 [(1,p 0x9a239cc1ce51a2106)] ?_
  decide +kernel

theorem step216463 : Forces 13 101 12 [1,9,11,0,5,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309254⟩, True.intro⟩, True.intro⟩, step309255⟩, step309256⟩, True.intro⟩, step309257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309258 : Forces 13 101 13 [1,9,0,11,5,3,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step309259 : Forces 13 101 13 [1,9,12,11,5,3,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step309260 : Forces 13 101 13 [1,9,0,11,5,3,12,0,7,0,4,2] [] Required := by
  refine priced 10002 [(625,p 0xc98a499290712830941442083c618830c2),(268,p 0x19314926420e2c318818c2),(536,p 0xc94a48942018c6)] ?_
  decide +kernel

theorem step309261 : Forces 13 101 13 [1,9,0,11,5,3,0,12,7,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step309262 : Forces 13 101 13 [1,9,0,11,5,3,0,0,7,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step216464 : Forces 13 101 12 [1,9,0,11,5,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309260⟩, step309261⟩, True.intro⟩, step309262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309263 : Forces 13 101 13 [1,9,0,0,5,3,11,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step381137 : Forces 13 101 14 [1,9,12,0,5,3,11,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381138 : Forces 13 101 14 [1,9,12,13,5,3,11,0,7,0,4,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step439473 : Forces 13 101 16 [1,9,12,0,5,3,11,13,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439474 : Forces 13 101 16 [1,9,12,15,5,3,11,13,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step439475 : Forces 13 101 16 [1,9,12,0,5,3,11,13,7,15,4,2] [] Required := by
  refine collision 1 3 9 12 21 ?_
  decide +kernel

theorem step420561 : Forces 13 101 15 [1,9,12,0,5,3,11,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step439473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381139 : Forces 13 101 14 [1,9,12,0,5,3,11,13,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step420561
  decide +kernel

theorem step381140 : Forces 13 101 14 [1,9,12,0,5,3,11,0,7,13,4,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step309264 : Forces 13 101 13 [1,9,12,0,5,3,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step381137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381139⟩, True.intro⟩, step381140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309265 : Forces 13 101 13 [1,9,0,12,5,3,11,0,7,0,4,2] [] Required := by
  refine priced 5000 [(263,p 0xc98a499290712830941442083c618830c2),(395,p 0x3262924c841c420c24318818c2)] ?_
  decide +kernel

theorem step309266 : Forces 13 101 13 [1,9,0,0,5,3,11,12,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step309267 : Forces 13 101 13 [1,9,0,0,5,3,11,0,7,12,4,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step216465 : Forces 13 101 12 [1,9,0,0,5,3,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309264⟩, step309265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309266⟩, True.intro⟩, step309267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309268 : Forces 13 101 13 [1,9,0,0,5,3,0,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step381141 : Forces 13 101 14 [1,9,12,0,5,3,0,11,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381142 : Forces 13 101 14 [1,9,12,13,5,3,0,11,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step381143 : Forces 13 101 14 [1,9,12,0,5,3,13,11,7,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step420562 : Forces 13 101 15 [1,9,12,0,5,3,0,11,7,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420563 : Forces 13 101 15 [1,9,12,14,5,3,0,11,7,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step420564 : Forces 13 101 15 [1,9,12,0,5,3,14,11,7,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step381144 : Forces 13 101 14 [1,9,12,0,5,3,0,11,7,13,4,2] [] Required := by
  refine splitGap ?_ step420562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420563⟩, True.intro⟩, True.intro⟩, step420564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309269 : Forces 13 101 13 [1,9,12,0,5,3,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step381141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381142⟩, True.intro⟩, True.intro⟩, step381143⟩, True.intro⟩, True.intro⟩, step381144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309270 : Forces 13 101 13 [1,9,0,12,5,3,0,11,7,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step309271 : Forces 13 101 13 [1,9,0,0,5,3,12,11,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2)] ?_
  decide +kernel

theorem step309272 : Forces 13 101 13 [1,9,0,0,5,3,0,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step216466 : Forces 13 101 12 [1,9,0,0,5,3,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step309268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309269⟩, step309270⟩, True.intro⟩, True.intro⟩, step309271⟩, True.intro⟩, True.intro⟩, step309272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216467 : Forces 13 101 12 [1,9,0,0,5,3,0,0,7,11,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x4d11ce60e728d24318818c2),(1428,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step139385 : Forces 13 101 11 [1,9,0,0,5,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step216462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216463⟩, step216464⟩, True.intro⟩, True.intro⟩, step216465⟩, step216466⟩, True.intro⟩, step216467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79051 : Forces 13 101 10 [1,9,0,0,5,3,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139385
  decide +kernel

theorem step139386 : Forces 13 101 11 [1,0,9,0,5,3,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step309273 : Forces 13 101 13 [1,10,9,0,5,3,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step309274 : Forces 13 101 13 [1,10,9,12,5,3,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step309275 : Forces 13 101 13 [1,10,9,0,5,3,12,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step309276 : Forces 13 101 13 [1,10,9,0,5,3,0,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step309277 : Forces 13 101 13 [1,10,9,0,5,3,0,0,7,12,4,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step216468 : Forces 13 101 12 [1,10,9,0,5,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step309273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309274⟩, True.intro⟩, True.intro⟩, step309275⟩, step309276⟩, True.intro⟩, step309277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139387 : Forces 13 101 11 [1,10,9,0,5,3,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216468
  decide +kernel

theorem step139388 : Forces 13 101 11 [1,0,9,10,5,3,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step216469 : Forces 13 101 12 [1,0,9,0,5,3,10,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step420565 : Forces 13 101 15 [1,11,9,0,5,3,10,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step420566 : Forces 13 101 15 [1,11,9,14,5,3,10,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420567 : Forces 13 101 15 [1,11,9,0,5,3,10,14,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step420568 : Forces 13 101 15 [1,11,9,0,5,3,10,0,7,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step381145 : Forces 13 101 14 [1,11,9,0,5,3,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step420565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420567⟩, True.intro⟩, step420568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309278 : Forces 13 101 13 [1,11,9,0,5,3,10,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381145
  decide +kernel

theorem step216470 : Forces 13 101 12 [1,11,9,0,5,3,10,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step309278
  decide +kernel

theorem step216471 : Forces 13 101 12 [1,0,9,11,5,3,10,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step216472 : Forces 13 101 12 [1,0,9,0,5,3,10,11,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step216473 : Forces 13 101 12 [1,0,9,0,5,3,10,0,7,11,4,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step139389 : Forces 13 101 11 [1,0,9,0,5,3,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step216469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216470⟩, True.intro⟩, step216471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216472⟩, True.intro⟩, step216473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139390 : Forces 13 101 11 [1,0,9,0,5,3,0,10,7,0,4,2] [] Required := by
  refine priced 10001 [(494,p 0x19314918a41324e612728f1883162882),(123,p 0x19314918a41324e612728d1883122082),(371,p 0x19314918a41324e610728d1883122082),(123,p 0x19314918a41324e610728d14830e1882)] ?_
  decide +kernel

theorem step139391 : Forces 13 101 11 [1,0,9,0,5,3,0,0,7,10,4,2] [] Required := by
  refine priced 10 [(2,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step79052 : Forces 13 101 10 [1,0,9,0,5,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step139386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139387⟩, True.intro⟩, step139388⟩, True.intro⟩, True.intro⟩, step139389⟩, step139390⟩, True.intro⟩, step139391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79053 : Forces 13 101 10 [1,0,0,9,5,3,0,0,7,0,4,2] [] Required := by
  refine priced 204 [(3,p 0x32629265728e612728839079a3082),(14,p 0x32629265324e61072873906962882),(6,p 0x3262924d11ce60e728739048e1882),(1,p 0x1931492278e730739438a1082)] ?_
  decide +kernel

theorem step79054 : Forces 13 101 10 [1,0,0,0,5,3,9,0,7,0,4,2] [] Required := by
  refine priced 9998 [(208,p 0x32629264c41c620c29052679e3882),(417,p 0x32629254941c4a0c21051e6922082),(625,p 0x19314926420e21061a48e1882),(1042,p 0x38a1082)] ?_
  decide +kernel

theorem step79055 : Forces 13 101 10 [1,0,0,0,5,3,0,9,7,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x32629231482649cc24e51e6962882),(527,p 0x32629231482649cc24e51a6922082),(526,p 0xa52838a1082)] ?_
  decide +kernel

theorem step79056 : Forces 13 101 10 [1,0,0,0,5,3,0,0,7,9,4,2] [] Required := by
  refine priced 4 [(1,p 0xaa239cc1ce51a48e1882)] ?_
  decide +kernel

theorem step37566 : Forces 13 101 9 [1,0,0,0,5,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step79050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79051⟩, step79052⟩, step79053⟩, True.intro⟩, True.intro⟩, step79054⟩, step79055⟩, True.intro⟩, step79056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16872 : Forces 13 101 8 [1,0,0,0,5,3,0,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step37566
  decide +kernel

theorem step16873 : Forces 13 101 8 [1,0,0,0,5,3,0,0,0,7,4,2] [] Required := by
  refine priced 10001 [(357,p 0x32ca641cc20e51e6962882),(804,p 0x32aa241cc20e51a58e1882),(89,p 0x2a8a239cc1ce51638e1882),(89,p 0x2689e39cc1ce51638a1082),(1697,p 0x4d11ce71238a1082)] ?_
  decide +kernel

theorem step16874 : Forces 13 101 8 [1,0,0,0,0,3,5,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92838941889e5962882),(1,p 0xcb2992838841879a4922082),(1,p 0x6534c841c69638e1882)] ?_
  decide +kernel

theorem step16875 : Forces 13 101 8 [1,7,0,0,0,3,5,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

end Pure13L101
