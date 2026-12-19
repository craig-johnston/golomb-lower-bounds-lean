import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36164 : Forces 13 101 9 [1,0,6,0,3,0,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step136717 : Forces 13 101 11 [1,8,6,0,3,0,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step136718 : Forces 13 101 11 [1,8,6,10,3,0,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step213436 : Forces 13 101 12 [1,8,6,0,3,10,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step213437 : Forces 13 101 12 [1,8,6,11,3,10,0,4,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213438 : Forces 13 101 12 [1,8,6,0,3,10,11,4,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step213439 : Forces 13 101 12 [1,8,6,0,3,10,0,4,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step306105 : Forces 13 101 13 [1,8,6,0,3,10,0,4,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step306106 : Forces 13 101 13 [1,8,6,12,3,10,0,4,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step306107 : Forces 13 101 13 [1,8,6,0,3,10,12,4,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step306108 : Forces 13 101 13 [1,8,6,0,3,10,0,4,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step213440 : Forces 13 101 12 [1,8,6,0,3,10,0,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step306105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306106⟩, True.intro⟩, True.intro⟩, step306107⟩, True.intro⟩, step306108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136719 : Forces 13 101 11 [1,8,6,0,3,10,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step213436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213437⟩, True.intro⟩, True.intro⟩, step213438⟩, True.intro⟩, step213439⟩, step213440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136720 : Forces 13 101 11 [1,8,6,0,3,0,10,4,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step136721 : Forces 13 101 11 [1,8,6,0,3,0,0,4,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step136722 : Forces 13 101 11 [1,8,6,0,3,0,0,4,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step76591 : Forces 13 101 10 [1,8,6,0,3,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step136717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136718⟩, True.intro⟩, step136719⟩, step136720⟩, True.intro⟩, step136721⟩, step136722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36165 : Forces 13 101 9 [1,8,6,0,3,0,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76591
  decide +kernel

theorem step36166 : Forces 13 101 9 [1,0,6,8,3,0,0,4,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x32c9894154c8314418820c3162882),(384,p 0x32c989413447314318818c3162882),(385,p 0xcaa4a504cf18c5122082),(384,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step76592 : Forces 13 101 10 [1,0,6,0,3,8,0,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step306109 : Forces 13 101 13 [1,9,6,0,3,8,0,4,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306110 : Forces 13 101 13 [1,9,6,12,3,8,0,4,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step306111 : Forces 13 101 13 [1,9,6,0,3,8,12,4,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step306112 : Forces 13 101 13 [1,9,6,0,3,8,0,4,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step378900 : Forces 13 101 14 [1,9,6,0,3,8,0,4,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378901 : Forces 13 101 14 [1,9,6,13,3,8,0,4,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step378902 : Forces 13 101 14 [1,9,6,0,3,8,13,4,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step378903 : Forces 13 101 14 [1,9,6,0,3,8,0,4,13,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step306113 : Forces 13 101 13 [1,9,6,0,3,8,0,4,0,12,5,2] [] Required := by
  refine splitGap ?_ step378900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378901⟩, True.intro⟩, True.intro⟩, step378902⟩, True.intro⟩, step378903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213441 : Forces 13 101 12 [1,9,6,0,3,8,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step306109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306110⟩, True.intro⟩, True.intro⟩, step306111⟩, True.intro⟩, step306112⟩, step306113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136723 : Forces 13 101 11 [1,9,6,0,3,8,0,4,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step213441
  decide +kernel

theorem step76593 : Forces 13 101 10 [1,9,6,0,3,8,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136723
  decide +kernel

theorem step76594 : Forces 13 101 10 [1,0,6,9,3,8,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step76595 : Forces 13 101 10 [1,0,6,0,3,8,9,4,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step76596 : Forces 13 101 10 [1,0,6,0,3,8,0,4,9,0,5,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step136724 : Forces 13 101 11 [1,0,6,0,3,8,0,4,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136725 : Forces 13 101 11 [1,10,6,0,3,8,0,4,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step136726 : Forces 13 101 11 [1,0,6,10,3,8,0,4,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step136727 : Forces 13 101 11 [1,0,6,0,3,8,10,4,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step136728 : Forces 13 101 11 [1,0,6,0,3,8,0,4,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step76597 : Forces 13 101 10 [1,0,6,0,3,8,0,4,0,9,5,2] [] Required := by
  refine splitGap ?_ step136724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136725⟩, True.intro⟩, step136726⟩, True.intro⟩, True.intro⟩, step136727⟩, True.intro⟩, step136728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36167 : Forces 13 101 9 [1,0,6,0,3,8,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step76592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76593⟩, True.intro⟩, step76594⟩, True.intro⟩, True.intro⟩, step76595⟩, True.intro⟩, step76596⟩, step76597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76598 : Forces 13 101 10 [1,0,6,0,3,0,8,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step213442 : Forces 13 101 12 [1,9,6,0,3,0,8,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213443 : Forces 13 101 12 [1,9,6,11,3,0,8,4,0,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step213444 : Forces 13 101 12 [1,9,6,0,3,11,8,4,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xca64a502527162906),(1666,p 0x194c94a02908),(834,p 0x264a50)] ?_
  decide +kernel

theorem step213445 : Forces 13 101 12 [1,9,6,0,3,0,8,4,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step213446 : Forces 13 101 12 [1,9,6,0,3,0,8,4,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step136729 : Forces 13 101 11 [1,9,6,0,3,0,8,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step213442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213443⟩, True.intro⟩, step213444⟩, True.intro⟩, True.intro⟩, step213445⟩, step213446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76599 : Forces 13 101 10 [1,9,6,0,3,0,8,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136729
  decide +kernel

theorem step76600 : Forces 13 101 10 [1,0,6,9,3,0,8,4,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step76601 : Forces 13 101 10 [1,0,6,0,3,9,8,4,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step76602 : Forces 13 101 10 [1,0,6,0,3,0,8,4,9,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step136730 : Forces 13 101 11 [1,0,6,0,3,0,8,4,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136731 : Forces 13 101 11 [1,10,6,0,3,0,8,4,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step136732 : Forces 13 101 11 [1,0,6,10,3,0,8,4,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step136733 : Forces 13 101 11 [1,0,6,0,3,10,8,4,0,9,5,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step136734 : Forces 13 101 11 [1,0,6,0,3,0,8,4,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step76603 : Forces 13 101 10 [1,0,6,0,3,0,8,4,0,9,5,2] [] Required := by
  refine splitGap ?_ step136730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136731⟩, True.intro⟩, step136732⟩, True.intro⟩, step136733⟩, True.intro⟩, True.intro⟩, step136734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36168 : Forces 13 101 9 [1,0,6,0,3,0,8,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step76598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76599⟩, True.intro⟩, step76600⟩, True.intro⟩, step76601⟩, True.intro⟩, True.intro⟩, step76602⟩, step76603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36169 : Forces 13 101 9 [1,0,6,0,3,0,0,4,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step76604 : Forces 13 101 10 [1,0,6,0,3,0,0,4,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76605 : Forces 13 101 10 [1,9,6,0,3,0,0,4,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step76606 : Forces 13 101 10 [1,0,6,9,3,0,0,4,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step136735 : Forces 13 101 11 [1,0,6,0,3,9,0,4,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step419371 : Forces 13 101 15 [1,10,6,0,3,9,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419372 : Forces 13 101 15 [1,10,6,14,3,9,0,4,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step419373 : Forces 13 101 15 [1,10,6,0,3,9,14,4,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step419374 : Forces 13 101 15 [1,10,6,0,3,9,0,4,14,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step378904 : Forces 13 101 14 [1,10,6,0,3,9,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step419371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419372⟩, True.intro⟩, True.intro⟩, step419373⟩, True.intro⟩, step419374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306114 : Forces 13 101 13 [1,10,6,0,3,9,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step378904
  decide +kernel

theorem step213447 : Forces 13 101 12 [1,10,6,0,3,9,0,4,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step306114
  decide +kernel

theorem step136736 : Forces 13 101 11 [1,10,6,0,3,9,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step213447
  decide +kernel

theorem step136737 : Forces 13 101 11 [1,0,6,10,3,9,0,4,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step136738 : Forces 13 101 11 [1,0,6,0,3,9,10,4,0,8,5,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step136739 : Forces 13 101 11 [1,0,6,0,3,9,0,4,10,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1120e610728d18830e1882)] ?_
  decide +kernel

theorem step76607 : Forces 13 101 10 [1,0,6,0,3,9,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step136735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136736⟩, True.intro⟩, step136737⟩, True.intro⟩, True.intro⟩, step136738⟩, True.intro⟩, step136739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76608 : Forces 13 101 10 [1,0,6,0,3,0,9,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step76609 : Forces 13 101 10 [1,0,6,0,3,0,0,4,9,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step36170 : Forces 13 101 9 [1,0,6,0,3,0,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step76604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76605⟩, True.intro⟩, step76606⟩, True.intro⟩, step76607⟩, step76608⟩, True.intro⟩, step76609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16206 : Forces 13 101 8 [1,0,6,0,3,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step36164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36165⟩, True.intro⟩, step36166⟩, True.intro⟩, step36167⟩, step36168⟩, True.intro⟩, step36169⟩, step36170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7443 : Forces 13 101 7 [1,0,6,0,3,0,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16206
  decide +kernel

theorem step7444 : Forces 13 101 7 [1,0,0,6,3,0,0,4,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step36171 : Forces 13 101 9 [1,0,0,0,3,6,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step36172 : Forces 13 101 9 [1,8,0,0,3,6,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step136740 : Forces 13 101 11 [1,0,8,0,3,6,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step306115 : Forces 13 101 13 [1,10,8,0,3,6,0,4,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306116 : Forces 13 101 13 [1,10,8,12,3,6,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step306117 : Forces 13 101 13 [1,10,8,0,3,6,12,4,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step378905 : Forces 13 101 14 [1,10,8,0,3,6,0,4,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378906 : Forces 13 101 14 [1,10,8,13,3,6,0,4,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step378907 : Forces 13 101 14 [1,10,8,0,3,6,13,4,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step378908 : Forces 13 101 14 [1,10,8,0,3,6,0,4,12,13,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step306118 : Forces 13 101 13 [1,10,8,0,3,6,0,4,12,0,5,2] [] Required := by
  refine splitGap ?_ step378905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378906⟩, True.intro⟩, True.intro⟩, step378907⟩, True.intro⟩, True.intro⟩, step378908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306119 : Forces 13 101 13 [1,10,8,0,3,6,0,4,0,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step213448 : Forces 13 101 12 [1,10,8,0,3,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step306115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306116⟩, True.intro⟩, True.intro⟩, step306117⟩, True.intro⟩, step306118⟩, step306119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136741 : Forces 13 101 11 [1,10,8,0,3,6,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step213448
  decide +kernel

theorem step136742 : Forces 13 101 11 [1,0,8,10,3,6,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step136743 : Forces 13 101 11 [1,0,8,0,3,6,10,4,0,0,5,2] [] Required := by
  refine priced 10000 [(119,p 0x1964c4a0524e25261292911c831a3082),(357,p 0x1964c4a0524e252612928f1c83162882),(1310,p 0x32a92940b10830e1882),(357,p 0x25290a1082)] ?_
  decide +kernel

theorem step136744 : Forces 13 101 11 [1,0,8,0,3,6,0,4,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step213449 : Forces 13 101 12 [1,0,8,0,3,6,0,4,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step378909 : Forces 13 101 14 [1,11,8,0,3,6,0,4,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378910 : Forces 13 101 14 [1,11,8,13,3,6,0,4,0,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step378911 : Forces 13 101 14 [1,11,8,0,3,6,13,4,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step378912 : Forces 13 101 14 [1,11,8,0,3,6,0,4,13,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step306120 : Forces 13 101 13 [1,11,8,0,3,6,0,4,0,10,5,2] [] Required := by
  refine splitGap ?_ step378909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378910⟩, True.intro⟩, True.intro⟩, step378911⟩, True.intro⟩, step378912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213450 : Forces 13 101 12 [1,11,8,0,3,6,0,4,0,10,5,2] [] Required := by
  refine advance 0 2 ?_ step306120
  decide +kernel

theorem step213451 : Forces 13 101 12 [1,0,8,11,3,6,0,4,0,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step213452 : Forces 13 101 12 [1,0,8,0,3,6,11,4,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step213453 : Forces 13 101 12 [1,0,8,0,3,6,0,4,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step136745 : Forces 13 101 11 [1,0,8,0,3,6,0,4,0,10,5,2] [] Required := by
  refine splitGap ?_ step213449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213450⟩, True.intro⟩, step213451⟩, True.intro⟩, True.intro⟩, step213452⟩, True.intro⟩, step213453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76610 : Forces 13 101 10 [1,0,8,0,3,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step136740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136741⟩, True.intro⟩, step136742⟩, True.intro⟩, True.intro⟩, step136743⟩, True.intro⟩, step136744⟩, step136745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36173 : Forces 13 101 9 [1,0,8,0,3,6,0,4,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step76610
  decide +kernel

theorem step36174 : Forces 13 101 9 [1,0,0,8,3,6,0,4,0,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c96941120e61072883906962882)] ?_
  decide +kernel

theorem step36175 : Forces 13 101 9 [1,0,0,0,3,6,8,4,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step36176 : Forces 13 101 9 [1,0,0,0,3,6,0,4,8,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x32629231482a49cc24e51a6962882),(727,p 0x32629231482649cc24e51a6962882),(182,p 0x32629231482649cc24e51a58e1882)] ?_
  decide +kernel

theorem step136746 : Forces 13 101 11 [1,0,0,0,3,6,0,4,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step306121 : Forces 13 101 13 [1,10,0,0,3,6,0,4,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step419375 : Forces 13 101 15 [1,10,12,0,3,6,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419376 : Forces 13 101 15 [1,10,12,14,3,6,0,4,0,8,5,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step419377 : Forces 13 101 15 [1,10,12,0,3,6,14,4,0,8,5,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step419378 : Forces 13 101 15 [1,10,12,0,3,6,0,4,14,8,5,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step378913 : Forces 13 101 14 [1,10,12,0,3,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step419375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419376⟩, True.intro⟩, True.intro⟩, step419377⟩, True.intro⟩, step419378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306122 : Forces 13 101 13 [1,10,12,0,3,6,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step378913
  decide +kernel

theorem step306123 : Forces 13 101 13 [1,10,0,12,3,6,0,4,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step306124 : Forces 13 101 13 [1,10,0,0,3,6,12,4,0,8,5,2] [] Required := by
  refine priced 4998 [(135,p 0x64c4a0624e31261892933c618830c2),(1081,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step306125 : Forces 13 101 13 [1,10,0,0,3,6,0,4,12,8,5,2] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c318818c2)] ?_
  decide +kernel

theorem step213454 : Forces 13 101 12 [1,10,0,0,3,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step306121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306122⟩, step306123⟩, True.intro⟩, True.intro⟩, step306124⟩, True.intro⟩, step306125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136747 : Forces 13 101 11 [1,10,0,0,3,6,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step213454
  decide +kernel

theorem step213455 : Forces 13 101 12 [1,0,10,0,3,6,0,4,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step419379 : Forces 13 101 15 [1,11,10,0,3,6,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419380 : Forces 13 101 15 [1,11,10,14,3,6,0,4,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step419381 : Forces 13 101 15 [1,11,10,0,3,6,14,4,0,8,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x1929281a2906),(667,p 0x1525281a2906)] ?_
  decide +kernel

theorem step419382 : Forces 13 101 15 [1,11,10,0,3,6,0,4,14,8,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step378914 : Forces 13 101 14 [1,11,10,0,3,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step419379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419380⟩, True.intro⟩, True.intro⟩, step419381⟩, True.intro⟩, step419382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306126 : Forces 13 101 13 [1,11,10,0,3,6,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step378914
  decide +kernel

theorem step213456 : Forces 13 101 12 [1,11,10,0,3,6,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step306126
  decide +kernel

theorem step213457 : Forces 13 101 12 [1,0,10,11,3,6,0,4,0,8,5,2] [] Required := by
  refine priced 10001 [(335,p 0x3262504c939841ca20e41a3082),(439,p 0x1931282649cc20e5122082),(105,p 0x1931282241cc20e5122082),(167,p 0xa92941120e6122082),(460,p 0x992941120e60e1882),(272,p 0xa1082)] ?_
  decide +kernel

theorem step213458 : Forces 13 101 12 [1,0,10,0,3,6,11,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step213459 : Forces 13 101 12 [1,0,10,0,3,6,0,4,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step136748 : Forces 13 101 11 [1,0,10,0,3,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step213455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213456⟩, True.intro⟩, step213457⟩, True.intro⟩, True.intro⟩, step213458⟩, True.intro⟩, step213459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136749 : Forces 13 101 11 [1,0,0,10,3,6,0,4,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step136750 : Forces 13 101 11 [1,0,0,0,3,6,10,4,0,8,5,2] [] Required := by
  refine priced 10007 [(323,p 0xc98940c49c624c31252689e3882),(215,p 0x1325281a58e1882),(1182,p 0x1325281638e1882),(215,p 0x1325281638a1082)] ?_
  decide +kernel

theorem step136751 : Forces 13 101 11 [1,0,0,0,3,6,0,4,10,8,5,2] [] Required := by
  refine priced 10002 [(75,p 0x2a49cc20e51e6962882),(298,p 0x2a49cc20e51e5962882),(75,p 0x2649cc20e51e5962882),(74,p 0x2641cc20e51e5962882),(299,p 0x2641cc20e51a5962882),(75,p 0x2241cc20e51a5961882),(149,p 0x2239cc1ce51a38e1882),(373,p 0x2239cc1ce51638e1882),(149,p 0xf1ce61638e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step76611 : Forces 13 101 10 [1,0,0,0,3,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step136746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136747⟩, step136748⟩, step136749⟩, True.intro⟩, True.intro⟩, step136750⟩, True.intro⟩, step136751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36177 : Forces 13 101 9 [1,0,0,0,3,6,0,4,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step76611
  decide +kernel

theorem step16207 : Forces 13 101 8 [1,0,0,0,3,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step36171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36172⟩, step36173⟩, step36174⟩, True.intro⟩, True.intro⟩, step36175⟩, True.intro⟩, step36176⟩, step36177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7445 : Forces 13 101 7 [1,0,0,0,3,6,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16207
  decide +kernel

theorem step36178 : Forces 13 101 9 [1,0,0,0,3,0,6,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step213460 : Forces 13 101 12 [1,8,0,0,3,0,6,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step306127 : Forces 13 101 13 [1,8,11,0,3,0,6,4,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step378915 : Forces 13 101 14 [1,8,11,12,3,0,6,4,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step378916 : Forces 13 101 14 [1,8,11,12,3,13,6,4,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step378917 : Forces 13 101 14 [1,8,11,12,3,0,6,4,13,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step378918 : Forces 13 101 14 [1,8,11,12,3,0,6,4,0,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step306128 : Forces 13 101 13 [1,8,11,12,3,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step378915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378916⟩, True.intro⟩, True.intro⟩, step378917⟩, step378918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306129 : Forces 13 101 13 [1,8,11,0,3,12,6,4,0,0,5,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a502527162906),(1666,p 0x194c94a02908),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step306130 : Forces 13 101 13 [1,8,11,0,3,0,6,4,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931488e41852082902),(277,p 0xc98a48c520628e4c931468c41852082902)] ?_
  decide +kernel

theorem step306131 : Forces 13 101 13 [1,8,11,0,3,0,6,4,0,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step213461 : Forces 13 101 12 [1,8,11,0,3,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step306127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306128⟩, True.intro⟩, step306129⟩, True.intro⟩, True.intro⟩, step306130⟩, step306131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306132 : Forces 13 101 13 [1,8,0,11,3,0,6,4,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378919 : Forces 13 101 14 [1,8,12,11,3,0,6,4,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step378920 : Forces 13 101 14 [1,8,12,11,3,13,6,4,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step378921 : Forces 13 101 14 [1,8,12,11,3,0,6,4,13,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step378922 : Forces 13 101 14 [1,8,12,11,3,0,6,4,0,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step306133 : Forces 13 101 13 [1,8,12,11,3,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step378919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378920⟩, True.intro⟩, True.intro⟩, step378921⟩, step378922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306134 : Forces 13 101 13 [1,8,0,11,3,12,6,4,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x32c98940a49c4a4c34518828c2),(172,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step306135 : Forces 13 101 13 [1,8,0,11,3,0,6,4,12,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c9314418834518828c2),(454,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step378923 : Forces 13 101 14 [1,8,0,11,3,0,6,4,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step439003 : Forces 13 101 16 [1,8,13,11,3,0,6,4,0,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step439004 : Forces 13 101 16 [1,8,13,11,3,15,6,4,0,12,5,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step439005 : Forces 13 101 16 [1,8,13,11,3,0,6,4,15,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step419383 : Forces 13 101 15 [1,8,13,11,3,0,6,4,0,12,5,2] [] Required := by
  refine splitGap ?_ step439003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439004⟩, True.intro⟩, True.intro⟩, step439005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378924 : Forces 13 101 14 [1,8,13,11,3,0,6,4,0,12,5,2] [] Required := by
  refine advance 3 5 ?_ step419383
  decide +kernel

theorem step378925 : Forces 13 101 14 [1,8,0,11,3,13,6,4,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step378926 : Forces 13 101 14 [1,8,0,11,3,0,6,4,13,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step306136 : Forces 13 101 13 [1,8,0,11,3,0,6,4,0,12,5,2] [] Required := by
  refine splitGap ?_ step378923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378924⟩, True.intro⟩, True.intro⟩, step378925⟩, True.intro⟩, True.intro⟩, step378926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213462 : Forces 13 101 12 [1,8,0,11,3,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step306132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306133⟩, True.intro⟩, True.intro⟩, step306134⟩, True.intro⟩, True.intro⟩, step306135⟩, step306136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213463 : Forces 13 101 12 [1,8,0,0,3,11,6,4,0,0,5,2] [] Required := by
  refine priced 10006 [(127,p 0x1964c4a0624e31261892954c818840c2),(126,p 0x1964c4a0624e312616929344718838c2),(127,p 0x1964c4a0624e292612929344618830c2),(1266,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step213464 : Forces 13 101 12 [1,8,0,0,3,0,6,4,11,0,5,2] [] Required := by
  refine priced 10002 [(222,p 0x19314918a40c51c992629134518828c2),(445,p 0x19314918a40c51c99262912c518828c2),(222,p 0x19314916a40a51c99262912c518828c2)] ?_
  decide +kernel

theorem step306137 : Forces 13 101 13 [1,8,0,0,3,0,6,4,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step378927 : Forces 13 101 14 [1,8,12,0,3,0,6,4,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378928 : Forces 13 101 14 [1,8,12,13,3,0,6,4,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step378929 : Forces 13 101 14 [1,8,12,0,3,13,6,4,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step378930 : Forces 13 101 14 [1,8,12,0,3,0,6,4,13,11,5,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step306138 : Forces 13 101 13 [1,8,12,0,3,0,6,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step378927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378928⟩, True.intro⟩, step378929⟩, True.intro⟩, True.intro⟩, step378930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378931 : Forces 13 101 14 [1,8,0,12,3,0,6,4,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419384 : Forces 13 101 15 [1,8,13,12,3,0,6,4,0,11,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step450941 : Forces 13 101 20 [1,8,13,12,3,14,6,4,0,11,5,2] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450942 : Forces 13 101 20 [1,8,13,12,3,14,6,4,19,11,5,2] [] Required := by
  refine collision 0 5 8 12 37 ?_
  decide +kernel

theorem step450693 : Forces 13 101 19 [1,8,13,12,3,14,6,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step450941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449956 : Forces 13 101 18 [1,8,13,12,3,14,6,4,0,11,5,2] [] Required := by
  refine advance 9 12 ?_ step450693
  decide +kernel

theorem step446935 : Forces 13 101 17 [1,8,13,12,3,14,6,4,0,11,5,2] [] Required := by
  refine advance 4 6 ?_ step449956
  decide +kernel

theorem step439006 : Forces 13 101 16 [1,8,13,12,3,14,6,4,0,11,5,2] [] Required := by
  refine advance 9 11 ?_ step446935
  decide +kernel

theorem step419385 : Forces 13 101 15 [1,8,13,12,3,14,6,4,0,11,5,2] [] Required := by
  refine advance 3 5 ?_ step439006
  decide +kernel

theorem step419386 : Forces 13 101 15 [1,8,13,12,3,0,6,4,14,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step378932 : Forces 13 101 14 [1,8,13,12,3,0,6,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step419384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419385⟩, True.intro⟩, True.intro⟩, step419386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378933 : Forces 13 101 14 [1,8,0,12,3,13,6,4,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step378934 : Forces 13 101 14 [1,8,0,12,3,0,6,4,13,11,5,2] [] Required := by
  refine priced 11 [(1,p 0x4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step306139 : Forces 13 101 13 [1,8,0,12,3,0,6,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step378931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378932⟩, True.intro⟩, True.intro⟩, step378933⟩, True.intro⟩, True.intro⟩, step378934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306140 : Forces 13 101 13 [1,8,0,0,3,12,6,4,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step306141 : Forces 13 101 13 [1,8,0,0,3,0,6,4,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step213465 : Forces 13 101 12 [1,8,0,0,3,0,6,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step306137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306138⟩, step306139⟩, True.intro⟩, step306140⟩, True.intro⟩, True.intro⟩, step306141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136752 : Forces 13 101 11 [1,8,0,0,3,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step213460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213461⟩, step213462⟩, True.intro⟩, step213463⟩, True.intro⟩, True.intro⟩, step213464⟩, step213465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76612 : Forces 13 101 10 [1,8,0,0,3,0,6,4,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step136752
  decide +kernel

theorem step36179 : Forces 13 101 9 [1,8,0,0,3,0,6,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76612
  decide +kernel

theorem step76613 : Forces 13 101 10 [1,0,8,0,3,0,6,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step76614 : Forces 13 101 10 [1,9,8,0,3,0,6,4,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step76615 : Forces 13 101 10 [1,0,8,9,3,0,6,4,0,0,5,2] [] Required := by
  refine priced 10002 [(370,p 0x1964c4a0624e4c831441881cc3162882),(186,p 0x1964b4a0524e4c831441881cc3162882),(370,p 0x1964b4a0524e448314398818c3162882),(555,p 0x294a0a1082),(741,p 0xa1082)] ?_
  decide +kernel

theorem step76616 : Forces 13 101 10 [1,0,8,0,3,9,6,4,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step76617 : Forces 13 101 10 [1,0,8,0,3,0,6,4,9,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step213466 : Forces 13 101 12 [1,0,8,0,3,0,6,4,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step378935 : Forces 13 101 14 [1,11,8,0,3,0,6,4,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378936 : Forces 13 101 14 [1,11,8,13,3,0,6,4,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step378937 : Forces 13 101 14 [1,11,8,0,3,13,6,4,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step378938 : Forces 13 101 14 [1,11,8,0,3,0,6,4,13,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step306142 : Forces 13 101 13 [1,11,8,0,3,0,6,4,0,9,5,2] [] Required := by
  refine splitGap ?_ step378935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378936⟩, True.intro⟩, step378937⟩, True.intro⟩, True.intro⟩, step378938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213467 : Forces 13 101 12 [1,11,8,0,3,0,6,4,0,9,5,2] [] Required := by
  refine advance 0 2 ?_ step306142
  decide +kernel

theorem step213468 : Forces 13 101 12 [1,0,8,11,3,0,6,4,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step213469 : Forces 13 101 12 [1,0,8,0,3,11,6,4,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step213470 : Forces 13 101 12 [1,0,8,0,3,0,6,4,11,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step136753 : Forces 13 101 11 [1,0,8,0,3,0,6,4,0,9,5,2] [] Required := by
  refine splitGap ?_ step213466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213467⟩, True.intro⟩, step213468⟩, True.intro⟩, step213469⟩, True.intro⟩, True.intro⟩, step213470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76618 : Forces 13 101 10 [1,0,8,0,3,0,6,4,0,9,5,2] [] Required := by
  refine advance 6 8 ?_ step136753
  decide +kernel

theorem step36180 : Forces 13 101 9 [1,0,8,0,3,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step76613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76614⟩, True.intro⟩, step76615⟩, True.intro⟩, step76616⟩, True.intro⟩, True.intro⟩, step76617⟩, step76618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36181 : Forces 13 101 9 [1,0,0,8,3,0,6,4,0,0,5,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940b49c89062883107962882),(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step36182 : Forces 13 101 9 [1,0,0,0,3,8,6,4,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step36183 : Forces 13 101 9 [1,0,0,0,3,0,6,4,8,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5922082),(1945,p 0x38a1082)] ?_
  decide +kernel

theorem step76619 : Forces 13 101 10 [1,0,0,0,3,0,6,4,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step76620 : Forces 13 101 10 [1,9,0,0,3,0,6,4,0,8,5,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step213471 : Forces 13 101 12 [1,0,9,0,3,0,6,4,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419387 : Forces 13 101 15 [1,11,9,0,3,0,6,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446936 : Forces 13 101 17 [1,11,9,14,3,0,6,4,0,8,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446937 : Forces 13 101 17 [1,11,9,14,3,16,6,4,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step446938 : Forces 13 101 17 [1,11,9,14,3,0,6,4,16,8,5,2] [] Required := by
  refine collision 0 4 7 12 35 ?_
  decide +kernel

theorem step439007 : Forces 13 101 16 [1,11,9,14,3,0,6,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step446936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446937⟩, True.intro⟩, True.intro⟩, step446938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419388 : Forces 13 101 15 [1,11,9,14,3,0,6,4,0,8,5,2] [] Required := by
  refine advance 9 12 ?_ step439007
  decide +kernel

theorem step419389 : Forces 13 101 15 [1,11,9,0,3,14,6,4,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step419390 : Forces 13 101 15 [1,11,9,0,3,0,6,4,14,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step378939 : Forces 13 101 14 [1,11,9,0,3,0,6,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step419387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419388⟩, True.intro⟩, step419389⟩, True.intro⟩, True.intro⟩, step419390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306143 : Forces 13 101 13 [1,11,9,0,3,0,6,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step378939
  decide +kernel

theorem step213472 : Forces 13 101 12 [1,11,9,0,3,0,6,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step306143
  decide +kernel

theorem step213473 : Forces 13 101 12 [1,0,9,11,3,0,6,4,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831441881cc3162882),(834,p 0x18c60a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step213474 : Forces 13 101 12 [1,0,9,0,3,11,6,4,0,8,5,2] [] Required := by
  refine priced 20 [(2,p 0x19292812938b14830e1882),(3,p 0x14948b14830e1882)] ?_
  decide +kernel

theorem step213475 : Forces 13 101 12 [1,0,9,0,3,0,6,4,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step136754 : Forces 13 101 11 [1,0,9,0,3,0,6,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step213471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213472⟩, True.intro⟩, step213473⟩, True.intro⟩, step213474⟩, True.intro⟩, True.intro⟩, step213475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76621 : Forces 13 101 10 [1,0,9,0,3,0,6,4,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step136754
  decide +kernel

theorem step76622 : Forces 13 101 10 [1,0,0,9,3,0,6,4,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062883107962882),(167,p 0x44731438a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step76623 : Forces 13 101 10 [1,0,0,0,3,9,6,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step76624 : Forces 13 101 10 [1,0,0,0,3,0,6,4,9,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step36184 : Forces 13 101 9 [1,0,0,0,3,0,6,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step76619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76620⟩, step76621⟩, step76622⟩, True.intro⟩, step76623⟩, True.intro⟩, True.intro⟩, step76624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16208 : Forces 13 101 8 [1,0,0,0,3,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step36178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36179⟩, step36180⟩, step36181⟩, True.intro⟩, step36182⟩, True.intro⟩, True.intro⟩, step36183⟩, step36184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7446 : Forces 13 101 7 [1,0,0,0,3,0,6,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16208
  decide +kernel

end Pure13L101
