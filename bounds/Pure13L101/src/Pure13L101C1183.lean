import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77153 : Forces 13 101 10 [1,0,0,0,3,5,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step213840 : Forces 13 101 12 [1,9,0,0,3,5,0,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step306378 : Forces 13 101 13 [1,9,11,0,3,5,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306379 : Forces 13 101 13 [1,9,11,12,3,5,0,7,0,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step306380 : Forces 13 101 13 [1,9,11,0,3,5,12,7,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step379099 : Forces 13 101 14 [1,9,11,0,3,5,0,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379100 : Forces 13 101 14 [1,9,11,13,3,5,0,7,12,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step379101 : Forces 13 101 14 [1,9,11,0,3,5,13,7,12,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step379102 : Forces 13 101 14 [1,9,11,0,3,5,0,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step306381 : Forces 13 101 13 [1,9,11,0,3,5,0,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step379099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379100⟩, True.intro⟩, True.intro⟩, step379101⟩, True.intro⟩, True.intro⟩, step379102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379103 : Forces 13 101 14 [1,9,11,0,3,5,0,7,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379104 : Forces 13 101 14 [1,9,11,13,3,5,0,7,0,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step379105 : Forces 13 101 14 [1,9,11,0,3,5,13,7,0,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step379106 : Forces 13 101 14 [1,9,11,0,3,5,0,7,13,12,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step306382 : Forces 13 101 13 [1,9,11,0,3,5,0,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step379103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379104⟩, True.intro⟩, True.intro⟩, step379105⟩, True.intro⟩, step379106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213841 : Forces 13 101 12 [1,9,11,0,3,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step306378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306379⟩, True.intro⟩, True.intro⟩, step306380⟩, True.intro⟩, step306381⟩, step306382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213842 : Forces 13 101 12 [1,9,0,11,3,5,0,7,0,0,4,2] [] Required := by
  refine priced 9998 [(278,p 0x1964c4a0a92730939441c83c618830c2),(278,p 0x1964c4a0992730939441c83c618830c2),(277,p 0x1964c4a0992730939441c834518828c2)] ?_
  decide +kernel

theorem step213843 : Forces 13 101 12 [1,9,0,0,3,5,11,7,0,0,4,2] [] Required := by
  refine priced 4999 [(185,p 0x1964c4a0524e29261292913c618830c2),(741,p 0x32a92940d1c318818c2)] ?_
  decide +kernel

theorem step306383 : Forces 13 101 13 [1,9,0,0,3,5,0,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379107 : Forces 13 101 14 [1,9,12,0,3,5,0,7,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379108 : Forces 13 101 14 [1,9,12,13,3,5,0,7,11,0,4,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step379109 : Forces 13 101 14 [1,9,12,0,3,5,13,7,11,0,4,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step419497 : Forces 13 101 15 [1,9,12,0,3,5,0,7,11,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419498 : Forces 13 101 15 [1,9,12,14,3,5,0,7,11,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step419499 : Forces 13 101 15 [1,9,12,0,3,5,14,7,11,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step379110 : Forces 13 101 14 [1,9,12,0,3,5,0,7,11,13,4,2] [] Required := by
  refine splitGap ?_ step419497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419498⟩, True.intro⟩, True.intro⟩, step419499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306384 : Forces 13 101 13 [1,9,12,0,3,5,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step379107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379108⟩, True.intro⟩, True.intro⟩, step379109⟩, True.intro⟩, True.intro⟩, step379110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306385 : Forces 13 101 13 [1,9,0,12,3,5,0,7,11,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step379111 : Forces 13 101 14 [1,9,0,0,3,5,12,7,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step419500 : Forces 13 101 15 [1,9,13,0,3,5,12,7,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419501 : Forces 13 101 15 [1,9,13,14,3,5,12,7,11,0,4,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step419502 : Forces 13 101 15 [1,9,13,0,3,5,12,7,11,14,4,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step379112 : Forces 13 101 14 [1,9,13,0,3,5,12,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step419500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379113 : Forces 13 101 14 [1,9,0,13,3,5,12,7,11,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step379114 : Forces 13 101 14 [1,9,0,0,3,5,12,7,11,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step306386 : Forces 13 101 13 [1,9,0,0,3,5,12,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step379111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379112⟩, step379113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306387 : Forces 13 101 13 [1,9,0,0,3,5,0,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step213844 : Forces 13 101 12 [1,9,0,0,3,5,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step306383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306384⟩, step306385⟩, True.intro⟩, True.intro⟩, step306386⟩, True.intro⟩, True.intro⟩, step306387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306388 : Forces 13 101 13 [1,9,0,0,3,5,0,7,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step379115 : Forces 13 101 14 [1,9,12,0,3,5,0,7,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379116 : Forces 13 101 14 [1,9,12,13,3,5,0,7,0,11,4,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step379117 : Forces 13 101 14 [1,9,12,0,3,5,13,7,0,11,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step419503 : Forces 13 101 15 [1,9,12,0,3,5,0,7,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419504 : Forces 13 101 15 [1,9,12,14,3,5,0,7,13,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step419505 : Forces 13 101 15 [1,9,12,0,3,5,14,7,13,11,4,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step379118 : Forces 13 101 14 [1,9,12,0,3,5,0,7,13,11,4,2] [] Required := by
  refine splitGap ?_ step419503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419504⟩, True.intro⟩, True.intro⟩, step419505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306389 : Forces 13 101 13 [1,9,12,0,3,5,0,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step379115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379116⟩, True.intro⟩, True.intro⟩, step379117⟩, True.intro⟩, step379118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306390 : Forces 13 101 13 [1,9,0,12,3,5,0,7,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step306391 : Forces 13 101 13 [1,9,0,0,3,5,12,7,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step379119 : Forces 13 101 14 [1,9,0,0,3,5,0,7,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379120 : Forces 13 101 14 [1,9,13,0,3,5,0,7,12,11,4,2] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step419506 : Forces 13 101 15 [1,9,0,13,3,5,0,7,12,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419507 : Forces 13 101 15 [1,9,14,13,3,5,0,7,12,11,4,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step419508 : Forces 13 101 15 [1,9,0,13,3,5,14,7,12,11,4,2] [] Required := by
  refine collision 4 8 8 12 29 ?_
  decide +kernel

theorem step379121 : Forces 13 101 14 [1,9,0,13,3,5,0,7,12,11,4,2] [] Required := by
  refine splitGap ?_ step419506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379122 : Forces 13 101 14 [1,9,0,0,3,5,13,7,12,11,4,2] [] Required := by
  refine priced 4 [(1,p 0xd24318818c2)] ?_
  decide +kernel

theorem step306392 : Forces 13 101 13 [1,9,0,0,3,5,0,7,12,11,4,2] [] Required := by
  refine splitGap ?_ step379119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379120⟩, step379121⟩, True.intro⟩, True.intro⟩, step379122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213845 : Forces 13 101 12 [1,9,0,0,3,5,0,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step306388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306389⟩, step306390⟩, True.intro⟩, True.intro⟩, step306391⟩, True.intro⟩, step306392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137276 : Forces 13 101 11 [1,9,0,0,3,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step213840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213841⟩, step213842⟩, True.intro⟩, True.intro⟩, step213843⟩, True.intro⟩, step213844⟩, step213845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77154 : Forces 13 101 10 [1,9,0,0,3,5,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137276
  decide +kernel

theorem step137277 : Forces 13 101 11 [1,0,9,0,3,5,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step306393 : Forces 13 101 13 [1,10,9,0,3,5,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306394 : Forces 13 101 13 [1,10,9,12,3,5,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step306395 : Forces 13 101 13 [1,10,9,0,3,5,12,7,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step306396 : Forces 13 101 13 [1,10,9,0,3,5,0,7,12,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step379123 : Forces 13 101 14 [1,10,9,0,3,5,0,7,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379124 : Forces 13 101 14 [1,10,9,13,3,5,0,7,0,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step379125 : Forces 13 101 14 [1,10,9,0,3,5,13,7,0,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step379126 : Forces 13 101 14 [1,10,9,0,3,5,0,7,13,12,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step306397 : Forces 13 101 13 [1,10,9,0,3,5,0,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step379123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379124⟩, True.intro⟩, True.intro⟩, step379125⟩, True.intro⟩, step379126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213846 : Forces 13 101 12 [1,10,9,0,3,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step306393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306394⟩, True.intro⟩, True.intro⟩, step306395⟩, True.intro⟩, step306396⟩, step306397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137278 : Forces 13 101 11 [1,10,9,0,3,5,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step213846
  decide +kernel

theorem step137279 : Forces 13 101 11 [1,0,9,10,3,5,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step137280 : Forces 13 101 11 [1,0,9,0,3,5,10,7,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x1964c4a0524e25261292911c831a3082),(735,p 0x659252812938d14830e1882),(1030,p 0x32a92940d10830e1882),(735,p 0x25290a1082)] ?_
  decide +kernel

theorem step137281 : Forces 13 101 11 [1,0,9,0,3,5,0,7,10,0,4,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41324e612728f1883162882),(357,p 0x19314918a41324e610728d18830e1882),(358,p 0x294a0a1082)] ?_
  decide +kernel

theorem step213847 : Forces 13 101 12 [1,0,9,0,3,5,0,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step379127 : Forces 13 101 14 [1,11,9,0,3,5,0,7,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379128 : Forces 13 101 14 [1,11,9,13,3,5,0,7,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step379129 : Forces 13 101 14 [1,11,9,0,3,5,13,7,0,10,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step379130 : Forces 13 101 14 [1,11,9,0,3,5,0,7,13,10,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step306398 : Forces 13 101 13 [1,11,9,0,3,5,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step379127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379128⟩, True.intro⟩, True.intro⟩, step379129⟩, True.intro⟩, step379130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213848 : Forces 13 101 12 [1,11,9,0,3,5,0,7,0,10,4,2] [] Required := by
  refine advance 0 2 ?_ step306398
  decide +kernel

theorem step213849 : Forces 13 101 12 [1,0,9,11,3,5,0,7,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step213850 : Forces 13 101 12 [1,0,9,0,3,5,11,7,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step213851 : Forces 13 101 12 [1,0,9,0,3,5,0,7,11,10,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137282 : Forces 13 101 11 [1,0,9,0,3,5,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step213847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213848⟩, True.intro⟩, step213849⟩, True.intro⟩, True.intro⟩, step213850⟩, True.intro⟩, step213851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77155 : Forces 13 101 10 [1,0,9,0,3,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step137277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137278⟩, True.intro⟩, step137279⟩, True.intro⟩, True.intro⟩, step137280⟩, True.intro⟩, step137281⟩, step137282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77156 : Forces 13 101 10 [1,0,0,9,3,5,0,7,0,0,4,2] [] Required := by
  refine priced 5001 [(185,p 0x32c98941524e612728839069a3082),(93,p 0x32c98941524e61272883906962882),(185,p 0x32c98941320e61072883906962882)] ?_
  decide +kernel

theorem step77157 : Forces 13 101 10 [1,0,0,0,3,5,9,7,0,0,4,2] [] Required := by
  refine priced 10009 [(48,p 0x32c98940c49c624c31252a9a24082),(240,p 0x32c98940c49c624c3125269a24082),(49,p 0x32c98940c49c624c31252679a3082),(1298,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step77158 : Forces 13 101 10 [1,0,0,0,3,5,0,7,9,0,4,2] [] Required := by
  refine priced 10001 [(684,p 0x32629231482649cc24e51e6962882),(85,p 0x32629231482649cc24e51a68e1882),(257,p 0x32629231482641cc20e51a68e1882),(85,p 0x32629231482641cc20e51a58e1882),(684,p 0x38a1082)] ?_
  decide +kernel

theorem step137283 : Forces 13 101 11 [1,0,0,0,3,5,0,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step306399 : Forces 13 101 13 [1,10,0,0,3,5,0,7,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step419509 : Forces 13 101 15 [1,10,12,0,3,5,0,7,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419510 : Forces 13 101 15 [1,10,12,14,3,5,0,7,0,9,4,2] [] Required := by
  refine collision 1 3 3 6 22 ?_
  decide +kernel

theorem step419511 : Forces 13 101 15 [1,10,12,0,3,5,14,7,0,9,4,2] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step419512 : Forces 13 101 15 [1,10,12,0,3,5,0,7,14,9,4,2] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step379131 : Forces 13 101 14 [1,10,12,0,3,5,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step419509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419510⟩, True.intro⟩, True.intro⟩, step419511⟩, True.intro⟩, step419512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306400 : Forces 13 101 13 [1,10,12,0,3,5,0,7,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step379131
  decide +kernel

theorem step306401 : Forces 13 101 13 [1,10,0,12,3,5,0,7,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step306402 : Forces 13 101 13 [1,10,0,0,3,5,12,7,0,9,4,2] [] Required := by
  refine priced 9999 [(769,p 0x19312812938d2c318818c2),(3077,p 0x25291618c6),(3077,p 0x18c6)] ?_
  decide +kernel

theorem step306403 : Forces 13 101 13 [1,10,0,0,3,5,0,7,12,9,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e610728d2c318818c2),(1428,p 0x1618c6)] ?_
  decide +kernel

theorem step213852 : Forces 13 101 12 [1,10,0,0,3,5,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step306399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306400⟩, step306401⟩, True.intro⟩, True.intro⟩, step306402⟩, True.intro⟩, step306403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137284 : Forces 13 101 11 [1,10,0,0,3,5,0,7,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step213852
  decide +kernel

theorem step213853 : Forces 13 101 12 [1,0,10,0,3,5,0,7,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step419513 : Forces 13 101 15 [1,11,10,0,3,5,0,7,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419514 : Forces 13 101 15 [1,11,10,14,3,5,0,7,0,9,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step419515 : Forces 13 101 15 [1,11,10,0,3,5,14,7,0,9,4,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step419516 : Forces 13 101 15 [1,11,10,0,3,5,0,7,14,9,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step379132 : Forces 13 101 14 [1,11,10,0,3,5,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step419513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419514⟩, True.intro⟩, True.intro⟩, step419515⟩, True.intro⟩, step419516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306404 : Forces 13 101 13 [1,11,10,0,3,5,0,7,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step379132
  decide +kernel

theorem step213854 : Forces 13 101 12 [1,11,10,0,3,5,0,7,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step306404
  decide +kernel

theorem step213855 : Forces 13 101 12 [1,0,10,11,3,5,0,7,0,9,4,2] [] Required := by
  refine priced 10002 [(373,p 0x32625054939841ca1ce4162882),(75,p 0x3262504c939841ca1ce4162882),(74,p 0x3262504c839841ca1ce4162882),(299,p 0x1931282641cc20e5162882),(75,p 0x1929282241cc20e5161882),(149,p 0x1525282239cc1ce50e1882),(373,p 0x29292239cc1ce50e1882),(149,p 0x12948f1ce60e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step213856 : Forces 13 101 12 [1,0,10,0,3,5,11,7,0,9,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step213857 : Forces 13 101 12 [1,0,10,0,3,5,0,7,11,9,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137285 : Forces 13 101 11 [1,0,10,0,3,5,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step213853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213854⟩, True.intro⟩, step213855⟩, True.intro⟩, True.intro⟩, step213856⟩, True.intro⟩, step213857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137286 : Forces 13 101 11 [1,0,0,10,3,5,0,7,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step137287 : Forces 13 101 11 [1,0,0,0,3,5,10,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step137288 : Forces 13 101 11 [1,0,0,0,3,5,0,7,10,9,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x2641cc20e51a68e1882),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step77159 : Forces 13 101 10 [1,0,0,0,3,5,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step137283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137284⟩, step137285⟩, step137286⟩, True.intro⟩, True.intro⟩, step137287⟩, True.intro⟩, step137288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36496 : Forces 13 101 9 [1,0,0,0,3,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step77153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77154⟩, step77155⟩, step77156⟩, True.intro⟩, True.intro⟩, step77157⟩, True.intro⟩, step77158⟩, step77159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16377 : Forces 13 101 8 [1,0,0,0,3,5,0,7,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step36496
  decide +kernel

theorem step77160 : Forces 13 101 10 [1,0,0,0,3,5,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step213858 : Forces 13 101 12 [1,9,0,0,3,5,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step306405 : Forces 13 101 13 [1,9,11,0,3,5,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306406 : Forces 13 101 13 [1,9,11,12,3,5,0,0,7,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step306407 : Forces 13 101 13 [1,9,11,0,3,5,12,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step379133 : Forces 13 101 14 [1,9,11,0,3,5,0,12,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379134 : Forces 13 101 14 [1,9,11,13,3,5,0,12,7,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step379135 : Forces 13 101 14 [1,9,11,0,3,5,13,12,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step379136 : Forces 13 101 14 [1,9,11,0,3,5,0,12,7,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step306408 : Forces 13 101 13 [1,9,11,0,3,5,0,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step379133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379134⟩, True.intro⟩, True.intro⟩, step379135⟩, True.intro⟩, True.intro⟩, step379136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306409 : Forces 13 101 13 [1,9,11,0,3,5,0,0,7,12,4,2] [] Required := by
  refine priced 4 [(1,p 0x9a239cc1ce51a2106)] ?_
  decide +kernel

theorem step213859 : Forces 13 101 12 [1,9,11,0,3,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306406⟩, True.intro⟩, True.intro⟩, step306407⟩, step306408⟩, True.intro⟩, step306409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213860 : Forces 13 101 12 [1,9,0,11,3,5,0,0,7,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0x19314932a92730939441c83c618830c2),(545,p 0x19314932992730939439c834518828c2),(546,p 0xc98a49344739839ca24318818c2)] ?_
  decide +kernel

theorem step306410 : Forces 13 101 13 [1,9,0,0,3,5,11,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step379137 : Forces 13 101 14 [1,9,12,0,3,5,11,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379138 : Forces 13 101 14 [1,9,12,13,3,5,11,0,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step419517 : Forces 13 101 15 [1,9,12,0,3,5,11,13,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419518 : Forces 13 101 15 [1,9,12,14,3,5,11,13,7,0,4,2] [] Required := by
  refine collision 0 4 5 9 36 ?_
  decide +kernel

theorem step419519 : Forces 13 101 15 [1,9,12,0,3,5,11,13,7,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step379139 : Forces 13 101 14 [1,9,12,0,3,5,11,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step419517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379140 : Forces 13 101 14 [1,9,12,0,3,5,11,0,7,13,4,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step306411 : Forces 13 101 13 [1,9,12,0,3,5,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step379137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379139⟩, True.intro⟩, step379140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306412 : Forces 13 101 13 [1,9,0,12,3,5,11,0,7,0,4,2] [] Required := by
  refine priced 10002 [(625,p 0xc98a499290712830941442083c618830c2),(268,p 0x19314926420e2c318818c2),(536,p 0xc94a48942018c6)] ?_
  decide +kernel

theorem step306413 : Forces 13 101 13 [1,9,0,0,3,5,11,12,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step306414 : Forces 13 101 13 [1,9,0,0,3,5,11,0,7,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step213861 : Forces 13 101 12 [1,9,0,0,3,5,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306411⟩, step306412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306413⟩, True.intro⟩, step306414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306415 : Forces 13 101 13 [1,9,0,0,3,5,0,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379141 : Forces 13 101 14 [1,9,12,0,3,5,0,11,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379142 : Forces 13 101 14 [1,9,12,13,3,5,0,11,7,0,4,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step379143 : Forces 13 101 14 [1,9,12,0,3,5,13,11,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step419520 : Forces 13 101 15 [1,9,12,0,3,5,0,11,7,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419521 : Forces 13 101 15 [1,9,12,14,3,5,0,11,7,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step419522 : Forces 13 101 15 [1,9,12,0,3,5,14,11,7,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step379144 : Forces 13 101 14 [1,9,12,0,3,5,0,11,7,13,4,2] [] Required := by
  refine splitGap ?_ step419520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419521⟩, True.intro⟩, True.intro⟩, step419522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306416 : Forces 13 101 13 [1,9,12,0,3,5,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step379141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379142⟩, True.intro⟩, True.intro⟩, step379143⟩, True.intro⟩, True.intro⟩, step379144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306417 : Forces 13 101 13 [1,9,0,12,3,5,0,11,7,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step379145 : Forces 13 101 14 [1,9,0,0,3,5,12,11,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379146 : Forces 13 101 14 [1,9,13,0,3,5,12,11,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step379147 : Forces 13 101 14 [1,9,0,13,3,5,12,11,7,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step379148 : Forces 13 101 14 [1,9,0,0,3,5,12,11,7,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step306418 : Forces 13 101 13 [1,9,0,0,3,5,12,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step379145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379146⟩, step379147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306419 : Forces 13 101 13 [1,9,0,0,3,5,0,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step213862 : Forces 13 101 12 [1,9,0,0,3,5,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step306415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306416⟩, step306417⟩, True.intro⟩, True.intro⟩, step306418⟩, True.intro⟩, True.intro⟩, step306419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213863 : Forces 13 101 12 [1,9,0,0,3,5,0,0,7,11,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x4d11ce60e728d24318818c2),(1428,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step137289 : Forces 13 101 11 [1,9,0,0,3,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step213858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213859⟩, step213860⟩, True.intro⟩, True.intro⟩, step213861⟩, step213862⟩, True.intro⟩, step213863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77161 : Forces 13 101 10 [1,9,0,0,3,5,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137289
  decide +kernel

theorem step137290 : Forces 13 101 11 [1,0,9,0,3,5,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step306420 : Forces 13 101 13 [1,10,9,0,3,5,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306421 : Forces 13 101 13 [1,10,9,12,3,5,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step306422 : Forces 13 101 13 [1,10,9,0,3,5,12,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step306423 : Forces 13 101 13 [1,10,9,0,3,5,0,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step306424 : Forces 13 101 13 [1,10,9,0,3,5,0,0,7,12,4,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step213864 : Forces 13 101 12 [1,10,9,0,3,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306421⟩, True.intro⟩, True.intro⟩, step306422⟩, step306423⟩, True.intro⟩, step306424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137291 : Forces 13 101 11 [1,10,9,0,3,5,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step213864
  decide +kernel

theorem step137292 : Forces 13 101 11 [1,0,9,10,3,5,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step213865 : Forces 13 101 12 [1,0,9,0,3,5,10,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step379149 : Forces 13 101 14 [1,11,9,0,3,5,10,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379150 : Forces 13 101 14 [1,11,9,13,3,5,10,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step379151 : Forces 13 101 14 [1,11,9,0,3,5,10,13,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step379152 : Forces 13 101 14 [1,11,9,0,3,5,10,0,7,13,4,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step306425 : Forces 13 101 13 [1,11,9,0,3,5,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step379149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379151⟩, True.intro⟩, step379152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213866 : Forces 13 101 12 [1,11,9,0,3,5,10,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step306425
  decide +kernel

theorem step213867 : Forces 13 101 12 [1,0,9,11,3,5,10,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step213868 : Forces 13 101 12 [1,0,9,0,3,5,10,11,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step213869 : Forces 13 101 12 [1,0,9,0,3,5,10,0,7,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step137293 : Forces 13 101 11 [1,0,9,0,3,5,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step213865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213866⟩, True.intro⟩, step213867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213868⟩, True.intro⟩, step213869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137294 : Forces 13 101 11 [1,0,9,0,3,5,0,10,7,0,4,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41324e612728f1883162882),(357,p 0x19314918a41324e610728d18830e1882),(358,p 0x294a0a1082)] ?_
  decide +kernel

theorem step137295 : Forces 13 101 11 [1,0,9,0,3,5,0,0,7,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step77162 : Forces 13 101 10 [1,0,9,0,3,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step137290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137291⟩, True.intro⟩, step137292⟩, True.intro⟩, True.intro⟩, step137293⟩, step137294⟩, True.intro⟩, step137295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77163 : Forces 13 101 10 [1,0,0,9,3,5,0,0,7,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x32629265524e612728839079a3082),(109,p 0x3262924d11ce60e728739058e1882),(217,p 0x325a924c739c38a1082)] ?_
  decide +kernel

theorem step137296 : Forces 13 101 11 [1,0,0,0,3,5,9,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step306426 : Forces 13 101 13 [1,10,0,0,3,5,9,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step379153 : Forces 13 101 14 [1,10,12,0,3,5,9,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379154 : Forces 13 101 14 [1,10,12,13,3,5,9,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step379155 : Forces 13 101 14 [1,10,12,0,3,5,9,13,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step379156 : Forces 13 101 14 [1,10,12,0,3,5,9,0,7,13,4,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step306427 : Forces 13 101 13 [1,10,12,0,3,5,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step379153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379155⟩, True.intro⟩, step379156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306428 : Forces 13 101 13 [1,10,0,12,3,5,9,0,7,0,4,2] [] Required := by
  refine priced 10002 [(625,p 0xc98a499290712830941442083c618830c2),(268,p 0x19314926420e2c318818c2),(536,p 0xc94a48942018c6)] ?_
  decide +kernel

theorem step306429 : Forces 13 101 13 [1,10,0,0,3,5,9,12,7,0,4,2] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520628e294614a2913c618830c2),(555,p 0xc94a48d1c318818c2)] ?_
  decide +kernel

theorem step306430 : Forces 13 101 13 [1,10,0,0,3,5,9,0,7,12,4,2] [] Required := by
  refine priced 11 [(1,p 0x990838d24318818c2),(1,p 0x990838d1c318818c2),(1,p 0x990838b1c318818c2),(1,p 0x25081618c6)] ?_
  decide +kernel

theorem step213870 : Forces 13 101 12 [1,10,0,0,3,5,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306427⟩, step306428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306429⟩, True.intro⟩, step306430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137297 : Forces 13 101 11 [1,10,0,0,3,5,9,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step213870
  decide +kernel

theorem step137298 : Forces 13 101 11 [1,0,10,0,3,5,9,0,7,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x19314932520e250612828f1c831a3082),(882,p 0x193149264a0e210610828d14830e1882),(295,p 0xc98a493210710830d14830e1882)] ?_
  decide +kernel

theorem step137299 : Forces 13 101 11 [1,0,0,10,3,5,9,0,7,0,4,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310712830941469a3082),(123,p 0xc98a499250712830941469a3082),(247,p 0xc98a49925071283094146962882),(618,p 0x3262924c941c58e1882)] ?_
  decide +kernel

theorem step137300 : Forces 13 101 11 [1,0,0,0,3,5,9,10,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step137301 : Forces 13 101 11 [1,0,0,0,3,5,9,0,7,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step77164 : Forces 13 101 10 [1,0,0,0,3,5,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step137296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137297⟩, step137298⟩, step137299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137300⟩, True.intro⟩, step137301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77165 : Forces 13 101 10 [1,0,0,0,3,5,0,9,7,0,4,2] [] Required := by
  refine priced 10001 [(684,p 0x32629231482649cc24e51e6962882),(85,p 0x32629231482649cc24e51a68e1882),(257,p 0x32629231482641cc20e51a68e1882),(85,p 0x32629231482641cc20e51a58e1882),(684,p 0x38a1082)] ?_
  decide +kernel

theorem step77166 : Forces 13 101 10 [1,0,0,0,3,5,0,0,7,9,4,2] [] Required := by
  refine priced 10001 [(1364,p 0xba239cc1ce51a58e1882),(454,p 0x9a239cc1ce51a38e1882),(455,p 0x4d11ce61638e1882),(454,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step36497 : Forces 13 101 9 [1,0,0,0,3,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step77160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77161⟩, step77162⟩, step77163⟩, True.intro⟩, True.intro⟩, step77164⟩, step77165⟩, True.intro⟩, step77166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16378 : Forces 13 101 8 [1,0,0,0,3,5,0,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step36497
  decide +kernel

theorem step16379 : Forces 13 101 8 [1,0,0,0,3,5,0,0,0,7,4,2] [] Required := by
  refine priced 10001 [(357,p 0x32ca641cc20e51e6962882),(804,p 0x32aa241cc20e51a58e1882),(89,p 0x2a8a239cc1ce51638e1882),(89,p 0x2689e39cc1ce51638a1082),(1697,p 0x4d11ce71238a1082)] ?_
  decide +kernel

theorem step16380 : Forces 13 101 8 [1,0,0,0,3,0,5,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
