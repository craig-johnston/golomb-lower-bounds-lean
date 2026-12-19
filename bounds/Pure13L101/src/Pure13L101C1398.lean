import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39748 : Forces 13 101 9 [1,0,5,0,7,0,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step143584 : Forces 13 101 11 [1,8,5,0,7,0,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step143585 : Forces 13 101 11 [1,8,5,10,7,0,0,3,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a089a318a),(1,p 0x154c94a089a318a)] ?_
  decide +kernel

theorem step221442 : Forces 13 101 12 [1,8,5,0,7,10,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221443 : Forces 13 101 12 [1,8,5,11,7,10,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221444 : Forces 13 101 12 [1,8,5,0,7,10,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step221445 : Forces 13 101 12 [1,8,5,0,7,10,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step221446 : Forces 13 101 12 [1,8,5,0,7,10,0,3,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step143586 : Forces 13 101 11 [1,8,5,0,7,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221443⟩, True.intro⟩, True.intro⟩, step221444⟩, True.intro⟩, step221445⟩, step221446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143587 : Forces 13 101 11 [1,8,5,0,7,0,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step143588 : Forces 13 101 11 [1,8,5,0,7,0,0,3,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step143589 : Forces 13 101 11 [1,8,5,0,7,0,0,3,0,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step82810 : Forces 13 101 10 [1,8,5,0,7,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143585⟩, True.intro⟩, step143586⟩, step143587⟩, True.intro⟩, step143588⟩, step143589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39749 : Forces 13 101 9 [1,8,5,0,7,0,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step82810
  decide +kernel

theorem step39750 : Forces 13 101 9 [1,0,5,8,7,0,0,3,0,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x32c9894194c9314418820c31a3082),(371,p 0x32c989413448314318818c3162882),(185,p 0x194c94a089a318a18c4122082),(555,p 0x32992941118c60e1882)] ?_
  decide +kernel

theorem step82811 : Forces 13 101 10 [1,0,5,0,7,8,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step82812 : Forces 13 101 10 [1,9,5,0,7,8,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step82813 : Forces 13 101 10 [1,0,5,9,7,8,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82814 : Forces 13 101 10 [1,0,5,0,7,8,9,3,0,0,4,2] [] Required := by
  refine priced 10005 [(128,p 0x1964c4a0624e312614929120831a3082),(257,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step82815 : Forces 13 101 10 [1,0,5,0,7,8,0,3,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step82816 : Forces 13 101 10 [1,0,5,0,7,8,0,3,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step39751 : Forces 13 101 9 [1,0,5,0,7,8,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82812⟩, True.intro⟩, step82813⟩, True.intro⟩, True.intro⟩, step82814⟩, True.intro⟩, step82815⟩, step82816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82817 : Forces 13 101 10 [1,0,5,0,7,0,8,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step314629 : Forces 13 101 13 [1,9,5,0,7,0,8,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step314630 : Forces 13 101 13 [1,9,5,12,7,0,8,3,0,0,4,2] [] Required := by
  refine priced 10 [(2,p 0xca64a50252722318a),(1,p 0x194c94a0318c),(1,p 0x154c94a0318c)] ?_
  decide +kernel

theorem step385050 : Forces 13 101 14 [1,9,5,0,7,12,8,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step385051 : Forces 13 101 14 [1,9,5,13,7,12,8,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step450117 : Forces 13 101 18 [1,9,5,0,7,12,8,3,13,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450118 : Forces 13 101 18 [1,9,5,17,7,12,8,3,13,0,4,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step450119 : Forces 13 101 18 [1,9,5,0,7,12,8,3,13,17,4,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step447797 : Forces 13 101 17 [1,9,5,0,7,12,8,3,13,0,4,2] [] Required := by
  refine splitGap ?_ step450117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440436 : Forces 13 101 16 [1,9,5,0,7,12,8,3,13,0,4,2] [] Required := by
  refine advance 7 9 ?_ step447797
  decide +kernel

theorem step422619 : Forces 13 101 15 [1,9,5,0,7,12,8,3,13,0,4,2] [] Required := by
  refine advance 0 3 ?_ step440436
  decide +kernel

theorem step385052 : Forces 13 101 14 [1,9,5,0,7,12,8,3,13,0,4,2] [] Required := by
  refine advance 1 3 ?_ step422619
  decide +kernel

theorem step385053 : Forces 13 101 14 [1,9,5,0,7,12,8,3,0,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step314631 : Forces 13 101 13 [1,9,5,0,7,12,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385052⟩, step385053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314632 : Forces 13 101 13 [1,9,5,0,7,0,8,3,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step385054 : Forces 13 101 14 [1,9,5,0,7,0,8,3,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step385055 : Forces 13 101 14 [1,9,5,13,7,0,8,3,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step385056 : Forces 13 101 14 [1,9,5,0,7,13,8,3,0,12,4,2] [] Required := by
  refine priced 4 [(2,p 0x132528122106)] ?_
  decide +kernel

theorem step385057 : Forces 13 101 14 [1,9,5,0,7,0,8,3,13,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step314633 : Forces 13 101 13 [1,9,5,0,7,0,8,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step385054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385055⟩, True.intro⟩, step385056⟩, True.intro⟩, True.intro⟩, step385057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221447 : Forces 13 101 12 [1,9,5,0,7,0,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314630⟩, True.intro⟩, step314631⟩, True.intro⟩, True.intro⟩, step314632⟩, step314633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143590 : Forces 13 101 11 [1,9,5,0,7,0,8,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step221447
  decide +kernel

theorem step82818 : Forces 13 101 10 [1,9,5,0,7,0,8,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143590
  decide +kernel

theorem step82819 : Forces 13 101 10 [1,0,5,9,7,0,8,3,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a0524e4c8314418818c3162882),(238,p 0x653252812939118c5122082),(238,p 0x32992940f18c50e1882),(477,p 0xca64a5018c60e1882)] ?_
  decide +kernel

theorem step82820 : Forces 13 101 10 [1,0,5,0,7,9,8,3,0,0,4,2] [] Required := by
  refine priced 10005 [(128,p 0x1964c4a0624e312614929120831a3082),(257,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step82821 : Forces 13 101 10 [1,0,5,0,7,0,8,3,9,0,4,2] [] Required := by
  refine priced 9998 [(278,p 0x19314918a40c51c99262911c83162882),(555,p 0x19314918a40c51c992628d1883162882),(834,p 0x318c10840a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step143591 : Forces 13 101 11 [1,0,5,0,7,0,8,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step143592 : Forces 13 101 11 [1,10,5,0,7,0,8,3,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step143593 : Forces 13 101 11 [1,0,5,10,7,0,8,3,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step143594 : Forces 13 101 11 [1,0,5,0,7,10,8,3,0,9,4,2] [] Required := by
  refine priced 10000 [(238,p 0x64c4a0624e29261292912083162882),(595,p 0x17292812938b14830e1882),(1429,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step143595 : Forces 13 101 11 [1,0,5,0,7,0,8,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82822 : Forces 13 101 10 [1,0,5,0,7,0,8,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143592⟩, True.intro⟩, step143593⟩, True.intro⟩, step143594⟩, True.intro⟩, True.intro⟩, step143595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39752 : Forces 13 101 9 [1,0,5,0,7,0,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82818⟩, True.intro⟩, step82819⟩, True.intro⟩, step82820⟩, True.intro⟩, True.intro⟩, step82821⟩, step82822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39753 : Forces 13 101 9 [1,0,5,0,7,0,0,3,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step82823 : Forces 13 101 10 [1,0,5,0,7,0,0,3,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82824 : Forces 13 101 10 [1,9,5,0,7,0,0,3,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step82825 : Forces 13 101 10 [1,0,5,9,7,0,0,3,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step143596 : Forces 13 101 11 [1,0,5,0,7,9,0,3,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143597 : Forces 13 101 11 [1,10,5,0,7,9,0,3,0,8,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143598 : Forces 13 101 11 [1,0,5,10,7,9,0,3,0,8,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step221448 : Forces 13 101 12 [1,0,5,0,7,9,10,3,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step221449 : Forces 13 101 12 [1,11,5,0,7,9,10,3,0,8,4,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step221450 : Forces 13 101 12 [1,0,5,11,7,9,10,3,0,8,4,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step221451 : Forces 13 101 12 [1,0,5,0,7,9,10,3,11,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143599 : Forces 13 101 11 [1,0,5,0,7,9,10,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step221448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221449⟩, True.intro⟩, step221450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143600 : Forces 13 101 11 [1,0,5,0,7,9,0,3,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step82826 : Forces 13 101 10 [1,0,5,0,7,9,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step143596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143597⟩, True.intro⟩, step143598⟩, True.intro⟩, True.intro⟩, step143599⟩, True.intro⟩, step143600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82827 : Forces 13 101 10 [1,0,5,0,7,0,9,3,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82828 : Forces 13 101 10 [1,0,5,0,7,0,0,3,9,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39754 : Forces 13 101 9 [1,0,5,0,7,0,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step82823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82824⟩, True.intro⟩, step82825⟩, True.intro⟩, step82826⟩, step82827⟩, True.intro⟩, step82828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17951 : Forces 13 101 8 [1,0,5,0,7,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39749⟩, True.intro⟩, step39750⟩, True.intro⟩, step39751⟩, step39752⟩, True.intro⟩, step39753⟩, step39754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39755 : Forces 13 101 9 [1,0,5,0,0,7,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step143601 : Forces 13 101 11 [1,8,5,0,0,7,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step221452 : Forces 13 101 12 [1,8,5,10,0,7,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221453 : Forces 13 101 12 [1,8,5,10,11,7,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221454 : Forces 13 101 12 [1,8,5,10,0,7,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step221455 : Forces 13 101 12 [1,8,5,10,0,7,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step221456 : Forces 13 101 12 [1,8,5,10,0,7,0,3,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step143602 : Forces 13 101 11 [1,8,5,10,0,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221453⟩, True.intro⟩, step221454⟩, True.intro⟩, step221455⟩, step221456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221457 : Forces 13 101 12 [1,8,5,0,10,7,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221458 : Forces 13 101 12 [1,8,5,11,10,7,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(411,p 0xcb2625054939841ca),(222,p 0xcb262504c939841ca),(126,p 0xcb25a504c839841ca),(159,p 0xcae52504c839841ca),(601,p 0x65325282241cc),(32,p 0x194c94a041ce),(31,p 0x5494a441ce)] ?_
  decide +kernel

theorem step221459 : Forces 13 101 12 [1,8,5,0,10,7,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step221460 : Forces 13 101 12 [1,8,5,0,10,7,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step221461 : Forces 13 101 12 [1,8,5,0,10,7,0,3,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step143603 : Forces 13 101 11 [1,8,5,0,10,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221458⟩, True.intro⟩, True.intro⟩, step221459⟩, True.intro⟩, step221460⟩, step221461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143604 : Forces 13 101 11 [1,8,5,0,0,7,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step143605 : Forces 13 101 11 [1,8,5,0,0,7,0,3,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step143606 : Forces 13 101 11 [1,8,5,0,0,7,0,3,0,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step82829 : Forces 13 101 10 [1,8,5,0,0,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143602⟩, step143603⟩, True.intro⟩, step143604⟩, True.intro⟩, step143605⟩, step143606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39756 : Forces 13 101 9 [1,8,5,0,0,7,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step82829
  decide +kernel

theorem step82830 : Forces 13 101 10 [1,0,5,8,0,7,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step82831 : Forces 13 101 10 [1,9,5,8,0,7,0,3,0,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0992730f18a40c51852882942),(1333,p 0x32992941120e61a2948),(667,p 0x4a52)] ?_
  decide +kernel

theorem step82832 : Forces 13 101 10 [1,0,5,8,9,7,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step143607 : Forces 13 101 11 [1,0,5,8,0,7,9,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step143608 : Forces 13 101 11 [1,10,5,8,0,7,9,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143609 : Forces 13 101 11 [1,0,5,8,10,7,9,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step143610 : Forces 13 101 11 [1,0,5,8,0,7,9,3,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step143611 : Forces 13 101 11 [1,0,5,8,0,7,9,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step82833 : Forces 13 101 10 [1,0,5,8,0,7,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143608⟩, True.intro⟩, True.intro⟩, step143609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143610⟩, step143611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82834 : Forces 13 101 10 [1,0,5,8,0,7,0,3,9,0,4,2] [] Required := by
  refine priced 10000 [(370,p 0x19314918a41324e622314818a3162882),(649,p 0x19314918a41324e622314818a3122082),(92,p 0x19314918a41324e61a314814a3122082),(648,p 0x41ce14a50e1882)] ?_
  decide +kernel

theorem step82835 : Forces 13 101 10 [1,0,5,8,0,7,0,3,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step39757 : Forces 13 101 9 [1,0,5,8,0,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82831⟩, True.intro⟩, True.intro⟩, step82832⟩, True.intro⟩, step82833⟩, True.intro⟩, step82834⟩, step82835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82836 : Forces 13 101 10 [1,0,5,0,8,7,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step82837 : Forces 13 101 10 [1,9,5,0,8,7,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step82838 : Forces 13 101 10 [1,0,5,9,8,7,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82839 : Forces 13 101 10 [1,0,5,0,8,7,9,3,0,0,4,2] [] Required := by
  refine priced 10005 [(128,p 0x1964c4a0624e312614929120831a3082),(257,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step82840 : Forces 13 101 10 [1,0,5,0,8,7,0,3,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step82841 : Forces 13 101 10 [1,0,5,0,8,7,0,3,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step39758 : Forces 13 101 9 [1,0,5,0,8,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82837⟩, True.intro⟩, step82838⟩, True.intro⟩, True.intro⟩, step82839⟩, True.intro⟩, step82840⟩, step82841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39759 : Forces 13 101 9 [1,0,5,0,0,7,8,3,0,0,4,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49c5a4c4d120831a3082),(909,p 0xca64a5034910830e1882),(227,p 0xca64a502c910830e1882),(227,p 0xaa64a502c910830e1882)] ?_
  decide +kernel

theorem step82842 : Forces 13 101 10 [1,0,5,0,0,7,0,3,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step314634 : Forces 13 101 13 [1,9,5,0,0,7,0,3,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step385058 : Forces 13 101 14 [1,9,5,12,0,7,0,3,8,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385059 : Forces 13 101 14 [1,9,5,12,13,7,0,3,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step385060 : Forces 13 101 14 [1,9,5,12,0,7,13,3,8,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step385061 : Forces 13 101 14 [1,9,5,12,0,7,0,3,8,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step314635 : Forces 13 101 13 [1,9,5,12,0,7,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step385058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385059⟩, True.intro⟩, step385060⟩, True.intro⟩, True.intro⟩, step385061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385062 : Forces 13 101 14 [1,9,5,0,12,7,0,3,8,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step385063 : Forces 13 101 14 [1,9,5,13,12,7,0,3,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step385064 : Forces 13 101 14 [1,9,5,0,12,7,13,3,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52068a41842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step385065 : Forces 13 101 14 [1,9,5,0,12,7,0,3,8,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step314636 : Forces 13 101 13 [1,9,5,0,12,7,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step385062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385063⟩, True.intro⟩, True.intro⟩, step385064⟩, True.intro⟩, True.intro⟩, step385065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314637 : Forces 13 101 13 [1,9,5,0,0,7,12,3,8,0,4,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step314638 : Forces 13 101 13 [1,9,5,0,0,7,0,3,8,12,4,2] [] Required := by
  refine priced 10002 [(411,p 0x1524e62268c41852082902),(222,p 0x1324e62268c41852082902),(126,p 0x1320e62268a41852082902),(159,p 0x1320e62258a41852082902),(601,p 0x4483986922106),(32,p 0x839c5922106),(31,p 0x839c294a)] ?_
  decide +kernel

theorem step221462 : Forces 13 101 12 [1,9,5,0,0,7,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step314634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314635⟩, step314636⟩, True.intro⟩, step314637⟩, True.intro⟩, True.intro⟩, step314638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143612 : Forces 13 101 11 [1,9,5,0,0,7,0,3,8,0,4,2] [] Required := by
  refine advance 7 9 ?_ step221462
  decide +kernel

theorem step82843 : Forces 13 101 10 [1,9,5,0,0,7,0,3,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143612
  decide +kernel

theorem step82844 : Forces 13 101 10 [1,0,5,9,0,7,0,3,8,0,4,2] [] Required := by
  refine priced 10000 [(370,p 0x19314918a41324e622314818a3162882),(649,p 0x19314918a41324e622314818a3122082),(92,p 0x19314918a41324e61a314814a3122082),(648,p 0x41ce14a50e1882)] ?_
  decide +kernel

theorem step82845 : Forces 13 101 10 [1,0,5,0,9,7,0,3,8,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step82846 : Forces 13 101 10 [1,0,5,0,0,7,9,3,8,0,4,2] [] Required := by
  refine priced 9997 [(769,p 0xc98a48c520628e4cf1883162882),(769,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step82847 : Forces 13 101 10 [1,0,5,0,0,7,0,3,8,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39760 : Forces 13 101 9 [1,0,5,0,0,7,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step82842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82843⟩, True.intro⟩, step82844⟩, step82845⟩, True.intro⟩, step82846⟩, True.intro⟩, True.intro⟩, step82847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82848 : Forces 13 101 10 [1,0,5,0,0,7,0,3,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82849 : Forces 13 101 10 [1,9,5,0,0,7,0,3,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step82850 : Forces 13 101 10 [1,0,5,9,0,7,0,3,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step143613 : Forces 13 101 11 [1,0,5,0,9,7,0,3,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143614 : Forces 13 101 11 [1,10,5,0,9,7,0,3,0,8,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143615 : Forces 13 101 11 [1,0,5,10,9,7,0,3,0,8,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143616 : Forces 13 101 11 [1,0,5,0,9,7,10,3,0,8,4,2] [] Required := by
  refine priced 9999 [(96,p 0x64c4a0624e312612929120831a3082),(481,p 0x326250292712930d1883122082),(1538,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step143617 : Forces 13 101 11 [1,0,5,0,9,7,0,3,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step82851 : Forces 13 101 10 [1,0,5,0,9,7,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step143613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143614⟩, True.intro⟩, step143615⟩, True.intro⟩, True.intro⟩, step143616⟩, True.intro⟩, step143617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82852 : Forces 13 101 10 [1,0,5,0,0,7,9,3,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82853 : Forces 13 101 10 [1,0,5,0,0,7,0,3,9,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39761 : Forces 13 101 9 [1,0,5,0,0,7,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step82848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82849⟩, True.intro⟩, step82850⟩, step82851⟩, True.intro⟩, step82852⟩, True.intro⟩, step82853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17952 : Forces 13 101 8 [1,0,5,0,0,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39756⟩, True.intro⟩, step39757⟩, step39758⟩, True.intro⟩, step39759⟩, True.intro⟩, step39760⟩, step39761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39762 : Forces 13 101 9 [1,0,5,0,0,0,7,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step39763 : Forces 13 101 9 [1,8,5,0,0,0,7,3,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325281e5922106),(3334,p 0x94a46962108),(3333,p 0x294a)] ?_
  decide +kernel

theorem step82854 : Forces 13 101 10 [1,0,5,8,0,0,7,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step82855 : Forces 13 101 10 [1,9,5,8,0,0,7,3,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step82856 : Forces 13 101 10 [1,0,5,8,9,0,7,3,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a0524e4c8314418818c3162882),(238,p 0x653252812939118c5122082),(238,p 0x32992940f18c50e1882),(477,p 0xca64a5018c60e1882)] ?_
  decide +kernel

theorem step82857 : Forces 13 101 10 [1,0,5,8,0,9,7,3,0,0,4,2] [] Required := by
  refine priced 10007 [(455,p 0x1964c4a0624e2d2626414820a31a3082),(303,p 0x653252812938d14a4122082),(227,p 0x32992940d14a40e1882),(682,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step82858 : Forces 13 101 10 [1,0,5,8,0,0,7,3,9,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40c51c9a641481ca3162882),(1,p 0x64a52489a294814a3122082),(1,p 0x32529244b14a4122082)] ?_
  decide +kernel

theorem step82859 : Forces 13 101 10 [1,0,5,8,0,0,7,3,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step39764 : Forces 13 101 9 [1,0,5,8,0,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82855⟩, True.intro⟩, True.intro⟩, step82856⟩, step82857⟩, True.intro⟩, True.intro⟩, step82858⟩, step82859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82860 : Forces 13 101 10 [1,0,5,0,8,0,7,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step82861 : Forces 13 101 10 [1,9,5,0,8,0,7,3,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step82862 : Forces 13 101 10 [1,0,5,9,8,0,7,3,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a0524e4c8314418818c3162882),(238,p 0x653252812939118c5122082),(238,p 0x32992940f18c50e1882),(477,p 0xca64a5018c60e1882)] ?_
  decide +kernel

theorem step82863 : Forces 13 101 10 [1,0,5,0,8,9,7,3,0,0,4,2] [] Required := by
  refine priced 10005 [(128,p 0x1964c4a0624e312614929120831a3082),(257,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step82864 : Forces 13 101 10 [1,0,5,0,8,0,7,3,9,0,4,2] [] Required := by
  refine priced 9998 [(278,p 0x19314918a40c51c99262911c83162882),(555,p 0x19314918a40c51c992628d1883162882),(834,p 0x318c10840a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step221463 : Forces 13 101 12 [1,0,5,0,8,0,7,3,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step221464 : Forces 13 101 12 [1,11,5,0,8,0,7,3,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step221465 : Forces 13 101 12 [1,0,5,11,8,0,7,3,0,9,4,2] [] Required := by
  refine priced 5000 [(326,p 0x64c4a0624e4c831441881cc3162882),(163,p 0x992941118c50e1882),(435,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step221466 : Forces 13 101 12 [1,0,5,0,8,11,7,3,0,9,4,2] [] Required := by
  refine priced 10005 [(455,p 0x64c4a0624e29261292912083162882),(454,p 0x992940b10830e1882),(1136,p 0x992940910830e1882)] ?_
  decide +kernel

theorem step221467 : Forces 13 101 12 [1,0,5,0,8,0,7,3,11,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step143618 : Forces 13 101 11 [1,0,5,0,8,0,7,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step221463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221464⟩, True.intro⟩, step221465⟩, True.intro⟩, step221466⟩, True.intro⟩, True.intro⟩, step221467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82865 : Forces 13 101 10 [1,0,5,0,8,0,7,3,0,9,4,2] [] Required := by
  refine advance 6 8 ?_ step143618
  decide +kernel

theorem step39765 : Forces 13 101 9 [1,0,5,0,8,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82861⟩, True.intro⟩, step82862⟩, True.intro⟩, step82863⟩, True.intro⟩, True.intro⟩, step82864⟩, step82865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39766 : Forces 13 101 9 [1,0,5,0,0,8,7,3,0,0,4,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49c5a4c4d120831a3082),(909,p 0xca64a5034910830e1882),(227,p 0xca64a502c910830e1882),(227,p 0xaa64a502c910830e1882)] ?_
  decide +kernel

theorem step39767 : Forces 13 101 9 [1,0,5,0,0,0,7,3,8,0,4,2] [] Required := by
  refine priced 10003 [(593,p 0x326292314818a3934cf1883162882),(222,p 0x326292314818a39344d1483162882),(222,p 0x14a50f2c910830e1882),(407,p 0xf2c910830e1882),(223,p 0x3cb10840e1882),(37,p 0x14a50a1082)] ?_
  decide +kernel

theorem step82866 : Forces 13 101 10 [1,0,5,0,0,0,7,3,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step82867 : Forces 13 101 10 [1,9,5,0,0,0,7,3,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step82868 : Forces 13 101 10 [1,0,5,9,0,0,7,3,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step221468 : Forces 13 101 12 [1,0,5,0,9,0,7,3,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step221469 : Forces 13 101 12 [1,11,5,0,9,0,7,3,0,8,4,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step221470 : Forces 13 101 12 [1,0,5,11,9,0,7,3,0,8,4,2] [] Required := by
  refine priced 10001 [(435,p 0x64c4a0624e4c8314418820c3162882),(362,p 0x326250312722418a18c4162882),(1812,p 0x18c60a1082)] ?_
  decide +kernel

theorem step221471 : Forces 13 101 12 [1,0,5,0,9,11,7,3,0,8,4,2] [] Required := by
  refine priced 10005 [(455,p 0x64c4a0624e29261292912083162882),(454,p 0x992940b10830e1882),(1136,p 0x992940910830e1882)] ?_
  decide +kernel

theorem step221472 : Forces 13 101 12 [1,0,5,0,9,0,7,3,11,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143619 : Forces 13 101 11 [1,0,5,0,9,0,7,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step221468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221469⟩, True.intro⟩, step221470⟩, True.intro⟩, step221471⟩, True.intro⟩, True.intro⟩, step221472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82869 : Forces 13 101 10 [1,0,5,0,9,0,7,3,0,8,4,2] [] Required := by
  refine advance 6 8 ?_ step143619
  decide +kernel

theorem step82870 : Forces 13 101 10 [1,0,5,0,0,9,7,3,0,8,4,2] [] Required := by
  refine priced 10000 [(172,p 0xc98940c49c524c45120831a3082),(345,p 0xc98940c49c524c4511c83162882),(1380,p 0x264a5034910830e1882)] ?_
  decide +kernel

theorem step82871 : Forces 13 101 10 [1,0,5,0,0,0,7,3,9,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39768 : Forces 13 101 9 [1,0,5,0,0,0,7,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step82866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82867⟩, True.intro⟩, step82868⟩, step82869⟩, step82870⟩, True.intro⟩, True.intro⟩, step82871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17953 : Forces 13 101 8 [1,0,5,0,0,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39763⟩, True.intro⟩, step39764⟩, step39765⟩, step39766⟩, True.intro⟩, True.intro⟩, step39767⟩, step39768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17954 : Forces 13 101 8 [1,0,5,0,0,0,0,3,7,0,4,2] [] Required := by
  refine priced 10002 [(556,p 0x64c52462904d344d1883162882),(555,p 0x64c52462904d344d1483122082),(556,p 0x1134b10840e1882)] ?_
  decide +kernel

end Pure13L101
