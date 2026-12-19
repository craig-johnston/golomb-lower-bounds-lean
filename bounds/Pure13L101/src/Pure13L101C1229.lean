import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7629 : Forces 13 101 7 [1,0,5,0,4,3,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f1483162882),(1,p 0x196594d320e60e728d1083122082),(1,p 0x32ca69a239cc14840e1882)] ?_
  decide +kernel

theorem step7630 : Forces 13 101 7 [1,6,5,0,4,3,0,0,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step7631 : Forces 13 101 7 [1,0,5,6,4,3,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6596594c939841ca1ce4162882),(1,p 0x32cb29a641cc1ce5122082),(1,p 0x196534d11ce60e1882)] ?_
  decide +kernel

theorem step7632 : Forces 13 101 7 [1,0,5,0,4,3,6,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7633 : Forces 13 101 7 [1,0,5,0,4,3,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c98941728e61472911c831a3082),(167,p 0xcb2c98941524e61272911c831a3082),(250,p 0xcb2c98941524e612728d1883162882),(1500,p 0x19294a0a1082),(667,p 0x5ad6)] ?_
  decide +kernel

theorem step7634 : Forces 13 101 7 [1,0,5,0,4,3,0,0,6,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2629265524e612728f18831a3082),(715,p 0x32c94a4933c739839ca10840e1882)] ?_
  decide +kernel

theorem step7635 : Forces 13 101 7 [1,0,5,0,4,3,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(238,p 0xc98b51965528e612728f1c831a3082),(159,p 0xc98b51965524e610728f18831a3082),(674,p 0xc98b51955120e610728d18830e1882),(159,p 0x3262d45513c739839ca10840e1882),(397,p 0x19316a2a89e39cc10840e1882),(556,p 0x5ad621080a1082)] ?_
  decide +kernel

theorem step78214 : Forces 13 101 10 [1,0,5,0,4,3,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step78215 : Forces 13 101 10 [1,9,5,0,4,3,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(769,p 0x32caa990730839478c41862083102),(3846,p 0x2a9a239ce),(770,p 0xaa64210)] ?_
  decide +kernel

theorem step78216 : Forces 13 101 10 [1,0,5,9,4,3,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step78217 : Forces 13 101 10 [1,0,5,0,4,3,9,0,0,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x32cb2520e250612828f1c831a3082),(1429,p 0x5d321080a1082)] ?_
  decide +kernel

theorem step138515 : Forces 13 101 11 [1,0,5,0,4,3,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step308473 : Forces 13 101 13 [1,10,5,0,4,3,0,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step308474 : Forces 13 101 13 [1,10,5,12,4,3,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step308475 : Forces 13 101 13 [1,10,5,0,4,3,12,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step308476 : Forces 13 101 13 [1,10,5,0,4,3,0,9,12,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0xc98a48c520a92730939478e41862083102),(1429,p 0xa52839ce)] ?_
  decide +kernel

theorem step380648 : Forces 13 101 14 [1,10,5,0,4,3,0,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380649 : Forces 13 101 14 [1,10,5,13,4,3,0,9,0,12,6,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step380650 : Forces 13 101 14 [1,10,5,0,4,3,13,9,0,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step420239 : Forces 13 101 15 [1,10,5,0,4,3,0,9,13,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420240 : Forces 13 101 15 [1,10,5,14,4,3,0,9,13,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step450944 : Forces 13 101 20 [1,10,5,0,4,3,14,9,13,12,6,2] [19] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450945 : Forces 13 101 20 [1,10,5,19,4,3,14,9,13,12,6,2] [] Required := by
  refine collision 2 6 8 11 31 ?_
  decide +kernel

theorem step450699 : Forces 13 101 19 [1,10,5,0,4,3,14,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step450944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449987 : Forces 13 101 18 [1,10,5,0,4,3,14,9,13,12,6,2] [] Required := by
  refine advance 9 11 ?_ step450699
  decide +kernel

theorem step447146 : Forces 13 101 17 [1,10,5,0,4,3,14,9,13,12,6,2] [] Required := by
  refine advance 5 7 ?_ step449987
  decide +kernel

theorem step439360 : Forces 13 101 16 [1,10,5,0,4,3,14,9,13,12,6,2] [] Required := by
  refine advance 0 3 ?_ step447146
  decide +kernel

theorem step420241 : Forces 13 101 15 [1,10,5,0,4,3,14,9,13,12,6,2] [] Required := by
  refine advance 1 3 ?_ step439360
  decide +kernel

theorem step380651 : Forces 13 101 14 [1,10,5,0,4,3,0,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step420239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420240⟩, True.intro⟩, True.intro⟩, step420241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308477 : Forces 13 101 13 [1,10,5,0,4,3,0,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step380648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380649⟩, True.intro⟩, True.intro⟩, step380650⟩, True.intro⟩, step380651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215635 : Forces 13 101 12 [1,10,5,0,4,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step308473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308474⟩, True.intro⟩, True.intro⟩, step308475⟩, True.intro⟩, step308476⟩, step308477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138516 : Forces 13 101 11 [1,10,5,0,4,3,0,9,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step215635
  decide +kernel

theorem step138517 : Forces 13 101 11 [1,0,5,10,4,3,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step138518 : Forces 13 101 11 [1,0,5,0,4,3,10,9,0,0,6,2] [] Required := by
  refine priced 10000 [(147,p 0x1964c4a0524e25261292911c831a3082),(735,p 0x659252812938d14830e1882),(1030,p 0x32a92940d10830e1882),(735,p 0x25290a1082)] ?_
  decide +kernel

theorem step138519 : Forces 13 101 11 [1,0,5,0,4,3,0,9,10,0,6,2] [] Required := by
  refine priced 9998 [(588,p 0x19314918a41528e612728f1c831a3082),(294,p 0x19314914a41320e610728d18830e1882),(294,p 0x52941ce70a1082),(1177,p 0x294a0a1082)] ?_
  decide +kernel

theorem step215636 : Forces 13 101 12 [1,0,5,0,4,3,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step215637 : Forces 13 101 12 [1,11,5,0,4,3,0,9,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step215638 : Forces 13 101 12 [1,0,5,11,4,3,0,9,0,10,6,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step215639 : Forces 13 101 12 [1,0,5,0,4,3,11,9,0,10,6,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step215640 : Forces 13 101 12 [1,0,5,0,4,3,0,9,11,10,6,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step138520 : Forces 13 101 11 [1,0,5,0,4,3,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step215636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215637⟩, True.intro⟩, step215638⟩, True.intro⟩, True.intro⟩, step215639⟩, True.intro⟩, step215640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78218 : Forces 13 101 10 [1,0,5,0,4,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step138515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138516⟩, True.intro⟩, step138517⟩, True.intro⟩, True.intro⟩, step138518⟩, True.intro⟩, step138519⟩, step138520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138521 : Forces 13 101 11 [1,0,5,0,4,3,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step308478 : Forces 13 101 13 [1,10,5,0,4,3,0,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step308479 : Forces 13 101 13 [1,10,5,12,4,3,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step308480 : Forces 13 101 13 [1,10,5,0,4,3,12,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step308481 : Forces 13 101 13 [1,10,5,0,4,3,0,12,9,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0xc98a48c520a92730939478e41862083102),(1429,p 0xa52839ce)] ?_
  decide +kernel

theorem step380652 : Forces 13 101 14 [1,10,5,0,4,3,0,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step380653 : Forces 13 101 14 [1,10,5,13,4,3,0,0,9,12,6,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step380654 : Forces 13 101 14 [1,10,5,0,4,3,13,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step420242 : Forces 13 101 15 [1,10,5,0,4,3,0,13,9,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420243 : Forces 13 101 15 [1,10,5,14,4,3,0,13,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step420244 : Forces 13 101 15 [1,10,5,0,4,3,14,13,9,12,6,2] [] Required := by
  refine collision 6 8 8 11 27 ?_
  decide +kernel

theorem step380655 : Forces 13 101 14 [1,10,5,0,4,3,0,13,9,12,6,2] [] Required := by
  refine splitGap ?_ step420242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420243⟩, True.intro⟩, True.intro⟩, step420244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308482 : Forces 13 101 13 [1,10,5,0,4,3,0,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step380652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380653⟩, True.intro⟩, True.intro⟩, step380654⟩, step380655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215641 : Forces 13 101 12 [1,10,5,0,4,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step308478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308479⟩, True.intro⟩, True.intro⟩, step308480⟩, step308481⟩, True.intro⟩, step308482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138522 : Forces 13 101 11 [1,10,5,0,4,3,0,0,9,0,6,2] [] Required := by
  refine advance 0 2 ?_ step215641
  decide +kernel

theorem step138523 : Forces 13 101 11 [1,0,5,10,4,3,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step138524 : Forces 13 101 11 [1,0,5,0,4,3,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(441,p 0x19314932520e250612828f1c831a3082),(147,p 0x1931492a4a0e250610828d18830e1882),(368,p 0xc98a493210710830d18830e1882),(147,p 0xc98a493210710830d14830e1882),(1471,p 0x529421080a1082)] ?_
  decide +kernel

theorem step138525 : Forces 13 101 11 [1,0,5,0,4,3,0,10,9,0,6,2] [] Required := by
  refine priced 9998 [(588,p 0x19314918a41528e612728f1c831a3082),(294,p 0x19314914a41320e610728d18830e1882),(294,p 0x52941ce70a1082),(1177,p 0x294a0a1082)] ?_
  decide +kernel

theorem step138526 : Forces 13 101 11 [1,0,5,0,4,3,0,0,9,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step78219 : Forces 13 101 10 [1,0,5,0,4,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step138521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138522⟩, True.intro⟩, step138523⟩, True.intro⟩, True.intro⟩, step138524⟩, step138525⟩, True.intro⟩, step138526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78220 : Forces 13 101 10 [1,0,5,0,4,3,0,0,0,9,6,2] [] Required := by
  refine priced 10002 [(294,p 0x1955120e610728d1883122082),(1177,p 0x1955120e610728d18830e1882),(588,p 0x2689e39cc10840e1882),(588,p 0x1321080a1082)] ?_
  decide +kernel

theorem step37088 : Forces 13 101 9 [1,0,5,0,4,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step78214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78215⟩, True.intro⟩, step78216⟩, True.intro⟩, True.intro⟩, step78217⟩, step78218⟩, step78219⟩, step78220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16626 : Forces 13 101 8 [1,0,5,0,4,3,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37088
  decide +kernel

theorem step7636 : Forces 13 101 7 [1,0,5,0,4,3,0,0,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step16626
  decide +kernel

theorem step3000 : Forces 13 101 6 [1,0,5,0,4,3,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7630⟩, True.intro⟩, step7631⟩, True.intro⟩, True.intro⟩, step7632⟩, step7633⟩, step7634⟩, step7635⟩, step7636⟩, True.intro⟩
  decide +kernel

theorem step3001 : Forces 13 101 6 [1,0,0,5,4,3,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x1965965324e610728839069a3082),(417,p 0x6594d13c739839ca1ce40a1082),(417,p 0x1965321080a1082)] ?_
  decide +kernel

theorem step3002 : Forces 13 101 6 [1,0,0,0,4,3,5,0,0,0,0,2] [] Required := by
  refine priced 10008 [(455,p 0x1965964c41c5a0c29052279e3882),(606,p 0x6594d321071638e1882),(1060,p 0x65525291238a1082)] ?_
  decide +kernel

theorem step3003 : Forces 13 101 6 [1,0,0,0,4,3,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(170,p 0x1965931283251cc28e52279a3082),(512,p 0x1965931282a51cc24e52269a3082),(57,p 0x1965931282649cc20e51a58e1882),(56,p 0x195494a438a1082),(1307,p 0x64a52838a1082),(114,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7637 : Forces 13 101 7 [1,0,0,0,4,3,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc20e51e5962882),(1,p 0x1964c5249a641cc1ce51a4922082),(1,p 0x3262944d11ce61638e1882)] ?_
  decide +kernel

theorem step7638 : Forces 13 101 7 [1,6,0,0,4,3,0,0,5,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step7639 : Forces 13 101 7 [1,0,6,0,4,3,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2629265524e612728f18831a3082),(715,p 0x32c94a4933c739839ca10840e1882)] ?_
  decide +kernel

theorem step7640 : Forces 13 101 7 [1,0,0,6,4,3,0,0,5,0,0,2] [] Required := by
  refine priced 10005 [(139,p 0xcb2629265528e612728939079e3882),(417,p 0xcb2629265524e612728939069a3082),(364,p 0xcb2629254f1ce60e72873906922082),(764,p 0x32a94a4911ce70a1082),(226,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step7641 : Forces 13 101 7 [1,0,0,0,4,3,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(216,p 0xcb2629264c41c620c31052679e3882),(431,p 0xcb2629254941c4a0c25051e6962882),(456,p 0x32c98a49321071a38e1882),(360,p 0x64a52838e1882)] ?_
  decide +kernel

theorem step7642 : Forces 13 101 7 [1,0,0,0,4,3,0,6,5,0,0,2] [] Required := by
  refine priced 5000 [(357,p 0xcb2629231482a49cc24e51a69a3082),(143,p 0xcb2629231482a49cc24e51a58e1882)] ?_
  decide +kernel

theorem step7643 : Forces 13 101 7 [1,0,0,0,4,3,0,0,5,6,0,2] [] Required := by
  refine priced 9999 [(63,p 0xc98b50c5a4cb259cc28e51e69a3082),(536,p 0xc98b50c5a4caa49cc24e51e69a3082),(63,p 0xc98b50c5a4caa49cc24e51e6962882),(221,p 0xc98b50c5a49a239cc1ce51a38e1882),(284,p 0xc98b50c5a499e39cc1ce51a38e1882),(221,p 0x19316a2678e730739438e1882),(300,p 0x316b0a1082)] ?_
  decide +kernel

theorem step78221 : Forces 13 101 10 [1,0,0,0,4,3,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step215642 : Forces 13 101 12 [1,9,0,0,4,3,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step308483 : Forces 13 101 13 [1,9,11,0,4,3,0,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step308484 : Forces 13 101 13 [1,9,11,12,4,3,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step380656 : Forces 13 101 14 [1,9,11,0,4,3,12,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step380657 : Forces 13 101 14 [1,9,11,13,4,3,12,0,5,0,6,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step380658 : Forces 13 101 14 [1,9,11,0,4,3,12,13,5,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step380659 : Forces 13 101 14 [1,9,11,0,4,3,12,0,5,13,6,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step308485 : Forces 13 101 13 [1,9,11,0,4,3,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step380656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380658⟩, True.intro⟩, step380659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308486 : Forces 13 101 13 [1,9,11,0,4,3,0,12,5,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939478c41852082902)] ?_
  decide +kernel

theorem step308487 : Forces 13 101 13 [1,9,11,0,4,3,0,0,5,12,6,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step215643 : Forces 13 101 12 [1,9,11,0,4,3,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step308483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308484⟩, True.intro⟩, True.intro⟩, step308485⟩, step308486⟩, True.intro⟩, step308487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215644 : Forces 13 101 12 [1,9,0,11,4,3,0,0,5,0,6,2] [] Required := by
  refine priced 10001 [(182,p 0x19314932a92730939441c83c618830c2),(545,p 0x19314932992730939439c834518828c2),(546,p 0xc98a49344739839ca24318818c2)] ?_
  decide +kernel

theorem step215645 : Forces 13 101 12 [1,9,0,0,4,3,11,0,5,0,6,2] [] Required := by
  refine priced 10003 [(465,p 0x19314932520e290612828f3c618830c2),(233,p 0x193149324a0e250612828f34418820c2),(465,p 0x64c524990838d1c318818c2)] ?_
  decide +kernel

theorem step215646 : Forces 13 101 12 [1,9,0,0,4,3,0,11,5,0,6,2] [] Required := by
  refine priced 10002 [(645,p 0x19314918a41524e612728f34618830c2),(323,p 0x19314918a41324e612728d2c318818c2),(645,p 0xa52818c6)] ?_
  decide +kernel

theorem step215647 : Forces 13 101 12 [1,9,0,0,4,3,0,0,5,11,6,2] [] Required := by
  refine priced 10000 [(1429,p 0x4d11ce60e728d24318818c2),(1428,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step138527 : Forces 13 101 11 [1,9,0,0,4,3,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step215642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215643⟩, step215644⟩, True.intro⟩, True.intro⟩, step215645⟩, step215646⟩, True.intro⟩, step215647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78222 : Forces 13 101 10 [1,9,0,0,4,3,0,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step138527
  decide +kernel

theorem step138528 : Forces 13 101 11 [1,0,9,0,4,3,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step308488 : Forces 13 101 13 [1,10,9,0,4,3,0,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step308489 : Forces 13 101 13 [1,10,9,12,4,3,0,0,5,0,6,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step308490 : Forces 13 101 13 [1,10,9,0,4,3,12,0,5,0,6,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step308491 : Forces 13 101 13 [1,10,9,0,4,3,0,12,5,0,6,2] [] Required := by
  refine priced 9999 [(455,p 0xc98a48c520a92730939478c41852082902),(454,p 0xc98a48c520992730939468c41852082902),(227,p 0x64c52488e73073942908)] ?_
  decide +kernel

theorem step308492 : Forces 13 101 13 [1,10,9,0,4,3,0,0,5,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step215648 : Forces 13 101 12 [1,10,9,0,4,3,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step308488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308489⟩, True.intro⟩, True.intro⟩, step308490⟩, step308491⟩, True.intro⟩, step308492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138529 : Forces 13 101 11 [1,10,9,0,4,3,0,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step215648
  decide +kernel

theorem step138530 : Forces 13 101 11 [1,0,9,10,4,3,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step138531 : Forces 13 101 11 [1,0,9,0,4,3,10,0,5,0,6,2] [] Required := by
  refine priced 10002 [(294,p 0x19314932520e250612828f1c831a3082),(882,p 0x193149264a0e210610828d14830e1882),(295,p 0xc98a493210710830d14830e1882)] ?_
  decide +kernel

theorem step138532 : Forces 13 101 11 [1,0,9,0,4,3,0,10,5,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41324e612728f1883162882),(357,p 0x19314918a41324e610728d18830e1882),(358,p 0x294a0a1082)] ?_
  decide +kernel

theorem step138533 : Forces 13 101 11 [1,0,9,0,4,3,0,0,5,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step78223 : Forces 13 101 10 [1,0,9,0,4,3,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138529⟩, True.intro⟩, step138530⟩, True.intro⟩, True.intro⟩, step138531⟩, step138532⟩, True.intro⟩, step138533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78224 : Forces 13 101 10 [1,0,0,9,4,3,0,0,5,0,6,2] [] Required := by
  refine priced 5000 [(326,p 0x32629265524e612728839079a3082),(109,p 0x3262924d11ce60e728739058e1882),(217,p 0x325a924c739c38a1082)] ?_
  decide +kernel

theorem step78225 : Forces 13 101 10 [1,0,0,0,4,3,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(286,p 0x32629264c41c620c31052679e3882),(285,p 0x32629254941c4a0c25051e79a3082),(286,p 0x19314926420e21061a38e1882),(1143,p 0xa52838a1082)] ?_
  decide +kernel

theorem step78226 : Forces 13 101 10 [1,0,0,0,4,3,0,9,5,0,6,2] [] Required := by
  refine priced 10001 [(684,p 0x32629231482649cc24e51e6962882),(85,p 0x32629231482649cc24e51a68e1882),(257,p 0x32629231482641cc20e51a68e1882),(85,p 0x32629231482641cc20e51a58e1882),(684,p 0x38a1082)] ?_
  decide +kernel

theorem step78227 : Forces 13 101 10 [1,0,0,0,4,3,0,0,5,9,6,2] [] Required := by
  refine priced 10001 [(1364,p 0xba239cc1ce51a58e1882),(454,p 0x9a239cc1ce51a38e1882),(455,p 0x4d11ce61638e1882),(454,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step37089 : Forces 13 101 9 [1,0,0,0,4,3,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step78221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78222⟩, step78223⟩, step78224⟩, True.intro⟩, True.intro⟩, step78225⟩, step78226⟩, True.intro⟩, step78227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16627 : Forces 13 101 8 [1,0,0,0,4,3,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37089
  decide +kernel

theorem step7644 : Forces 13 101 7 [1,0,0,0,4,3,0,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step16627
  decide +kernel

theorem step3004 : Forces 13 101 6 [1,0,0,0,4,3,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7638⟩, step7639⟩, step7640⟩, True.intro⟩, True.intro⟩, step7641⟩, step7642⟩, True.intro⟩, step7643⟩, step7644⟩, True.intro⟩
  decide +kernel

theorem step7645 : Forces 13 101 7 [1,0,0,0,4,3,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc20e51e5962882),(1,p 0x19316a329a641cc1ce51a4922082),(1,p 0xc98b5134d11ce61638e1882)] ?_
  decide +kernel

theorem step7646 : Forces 13 101 7 [1,6,0,0,4,3,0,0,0,5,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step7647 : Forces 13 101 7 [1,0,6,0,4,3,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(238,p 0xc98b51965528e612728f1c831a3082),(159,p 0xc98b51965524e610728f18831a3082),(674,p 0xc98b51955120e610728d18830e1882),(159,p 0x3262d45513c739839ca10840e1882),(397,p 0x19316a2a89e39cc10840e1882),(556,p 0x5ad621080a1082)] ?_
  decide +kernel

theorem step7648 : Forces 13 101 7 [1,0,0,6,4,3,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step7649 : Forces 13 101 7 [1,0,0,0,4,3,6,0,0,5,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step7650 : Forces 13 101 7 [1,0,0,0,4,3,0,6,0,5,0,2] [] Required := by
  refine priced 10004 [(556,p 0xc98b51931282a49cc24e52269a3082),(555,p 0xc98b51929282241cc20e51a48e1882),(1111,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7651 : Forces 13 101 7 [1,0,0,0,4,3,0,0,6,5,0,2] [] Required := by
  refine priced 9999 [(63,p 0xc98b50c5a4cb259cc28e51e69a3082),(536,p 0xc98b50c5a4caa49cc24e51e69a3082),(63,p 0xc98b50c5a4caa49cc24e51e6962882),(221,p 0xc98b50c5a49a239cc1ce51a38e1882),(284,p 0xc98b50c5a499e39cc1ce51a38e1882),(221,p 0x19316a2678e730739438e1882),(300,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7652 : Forces 13 101 7 [1,0,0,0,4,3,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(139,p 0x32ca641cc20e51e6962882),(1111,p 0x32aa241cc20e51a58e1882),(139,p 0x2a8a239cc1ce51a58e1882),(278,p 0x2a8a239cc1ce51a38e1882),(139,p 0x2a89e39cc1ce51a38e1882),(138,p 0x4d11ce71238a1082),(834,p 0x1321081238a1082),(139,p 0x842038a1082)] ?_
  decide +kernel

theorem step3005 : Forces 13 101 6 [1,0,0,0,4,3,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7646⟩, step7647⟩, step7648⟩, True.intro⟩, True.intro⟩, step7649⟩, step7650⟩, step7651⟩, True.intro⟩, step7652⟩, True.intro⟩
  decide +kernel

theorem step3006 : Forces 13 101 6 [1,0,0,0,4,3,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step3007 : Forces 13 101 6 [1,0,0,0,0,3,4,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92838941889e5962882),(1,p 0x32cb2992838841879a4922082),(1,p 0x196534c841c69638e1882)] ?_
  decide +kernel

theorem step37090 : Forces 13 101 9 [1,5,0,0,0,3,4,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step78228 : Forces 13 101 10 [1,5,8,0,0,3,4,0,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062278a41852082902),(1,p 0xcb2ca64a0e21061e68841842082102),(1,p 0x6594d321071a2908)] ?_
  decide +kernel

theorem step78229 : Forces 13 101 10 [1,5,8,9,0,3,4,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb2ca64a0e21061e3148),(1,p 0xcb2aa64a0e21061e3148)] ?_
  decide +kernel

theorem step78230 : Forces 13 101 10 [1,5,8,0,9,3,4,0,0,0,0,2] [] Required := by
  refine priced 10005 [(417,p 0x659659290714830941478e41872083902),(416,p 0x32aaa99083884182108),(2917,p 0x6554c84202108)] ?_
  decide +kernel

theorem step78231 : Forces 13 101 10 [1,5,8,0,0,3,4,9,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step138534 : Forces 13 101 11 [1,5,8,0,0,3,4,0,9,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step138535 : Forces 13 101 11 [1,5,8,10,0,3,4,0,9,0,0,2] [] Required := by
  refine priced 5002 [(54,p 0x32c98a499290714831320a40e51872883942),(215,p 0x6593149264a0e25061e3148),(376,p 0x6593149264a0e21061e3148),(215,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step138536 : Forces 13 101 11 [1,5,8,0,10,3,4,0,9,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step138537 : Forces 13 101 11 [1,5,8,0,0,3,4,10,9,0,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step215649 : Forces 13 101 12 [1,5,8,0,0,3,4,0,9,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step215650 : Forces 13 101 12 [1,5,8,11,0,3,4,0,9,10,0,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step215651 : Forces 13 101 12 [1,5,8,0,11,3,4,0,9,10,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215652 : Forces 13 101 12 [1,5,8,0,0,3,4,11,9,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step215653 : Forces 13 101 12 [1,5,8,0,0,3,4,0,9,10,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step138538 : Forces 13 101 11 [1,5,8,0,0,3,4,0,9,10,0,2] [] Required := by
  refine splitGap ?_ step215649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215650⟩, step215651⟩, True.intro⟩, True.intro⟩, step215652⟩, True.intro⟩, True.intro⟩, step215653⟩, True.intro⟩
  decide +kernel

theorem step138539 : Forces 13 101 11 [1,5,8,0,0,3,4,0,9,0,10,2] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step78232 : Forces 13 101 10 [1,5,8,0,0,3,4,0,9,0,0,2] [] Required := by
  refine splitGap ?_ step138534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138535⟩, step138536⟩, True.intro⟩, True.intro⟩, step138537⟩, True.intro⟩, step138538⟩, step138539⟩, True.intro⟩
  decide +kernel

theorem step138540 : Forces 13 101 11 [1,5,8,0,0,3,4,0,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step138541 : Forces 13 101 11 [1,5,8,10,0,3,4,0,0,9,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8aa6420e21061e3148),(833,p 0x19316a2a9908388418314a)] ?_
  decide +kernel

theorem step138542 : Forces 13 101 11 [1,5,8,0,10,3,4,0,0,9,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step138543 : Forces 13 101 11 [1,5,8,0,0,3,4,10,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step215654 : Forces 13 101 12 [1,5,8,0,0,3,4,0,10,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step215655 : Forces 13 101 12 [1,5,8,11,0,3,4,0,10,9,0,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step215656 : Forces 13 101 12 [1,5,8,0,11,3,4,0,10,9,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215657 : Forces 13 101 12 [1,5,8,0,0,3,4,11,10,9,0,2] [] Required := by
  refine priced 10001 [(83,p 0x64c5a862d231682689041872083902),(209,p 0x64c5a862d231682289041872083902),(83,p 0x64c5a862d231682278c41862083102),(83,p 0x19316a1e48841842082102),(1667,p 0x64c5a86922106)] ?_
  decide +kernel

theorem step215658 : Forces 13 101 12 [1,5,8,0,0,3,4,0,10,9,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step138544 : Forces 13 101 11 [1,5,8,0,0,3,4,0,10,9,0,2] [] Required := by
  refine splitGap ?_ step215654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215655⟩, step215656⟩, True.intro⟩, True.intro⟩, step215657⟩, True.intro⟩, True.intro⟩, step215658⟩, True.intro⟩
  decide +kernel

theorem step138545 : Forces 13 101 11 [1,5,8,0,0,3,4,0,0,9,10,2] [] Required := by
  refine priced 10000 [(741,p 0xaa6420e21061e48841842082102),(1481,p 0xaa2420e21061e48841842082102),(741,p 0xaa2420e21061e2108),(370,p 0x1521081e2108)] ?_
  decide +kernel

theorem step78233 : Forces 13 101 10 [1,5,8,0,0,3,4,0,0,9,0,2] [] Required := by
  refine splitGap ?_ step138540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138541⟩, step138542⟩, True.intro⟩, True.intro⟩, step138543⟩, step138544⟩, True.intro⟩, step138545⟩, True.intro⟩
  decide +kernel

theorem step78234 : Forces 13 101 10 [1,5,8,0,0,3,4,0,0,0,9,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step37091 : Forces 13 101 9 [1,5,8,0,0,3,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step78228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78229⟩, step78230⟩, True.intro⟩, True.intro⟩, step78231⟩, step78232⟩, step78233⟩, step78234⟩, True.intro⟩
  decide +kernel

end Pure13L101
