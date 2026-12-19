import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39520 : Forces 13 101 9 [1,0,6,0,0,4,0,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step143165 : Forces 13 101 11 [1,8,6,0,0,4,0,3,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step221107 : Forces 13 101 12 [1,8,6,10,0,4,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221108 : Forces 13 101 12 [1,8,6,10,11,4,0,3,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step221109 : Forces 13 101 12 [1,8,6,10,0,4,11,3,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step221110 : Forces 13 101 12 [1,8,6,10,0,4,0,3,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step221111 : Forces 13 101 12 [1,8,6,10,0,4,0,3,0,11,5,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step143166 : Forces 13 101 11 [1,8,6,10,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step221107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221108⟩, True.intro⟩, step221109⟩, True.intro⟩, step221110⟩, step221111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143167 : Forces 13 101 11 [1,8,6,0,10,4,0,3,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step143168 : Forces 13 101 11 [1,8,6,0,0,4,10,3,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step221112 : Forces 13 101 12 [1,8,6,0,0,4,0,3,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step314390 : Forces 13 101 13 [1,8,6,11,0,4,0,3,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314391 : Forces 13 101 13 [1,8,6,11,12,4,0,3,10,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step314392 : Forces 13 101 13 [1,8,6,11,0,4,12,3,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step314393 : Forces 13 101 13 [1,8,6,11,0,4,0,3,10,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step221113 : Forces 13 101 12 [1,8,6,11,0,4,0,3,10,0,5,2] [] Required := by
  refine splitGap ?_ step314390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314391⟩, True.intro⟩, step314392⟩, True.intro⟩, True.intro⟩, step314393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221114 : Forces 13 101 12 [1,8,6,0,11,4,0,3,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step221115 : Forces 13 101 12 [1,8,6,0,0,4,11,3,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step221116 : Forces 13 101 12 [1,8,6,0,0,4,0,3,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step143169 : Forces 13 101 11 [1,8,6,0,0,4,0,3,10,0,5,2] [] Required := by
  refine splitGap ?_ step221112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221113⟩, step221114⟩, True.intro⟩, step221115⟩, True.intro⟩, True.intro⟩, step221116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143170 : Forces 13 101 11 [1,8,6,0,0,4,0,3,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step82359 : Forces 13 101 10 [1,8,6,0,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step143165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143166⟩, step143167⟩, True.intro⟩, step143168⟩, True.intro⟩, step143169⟩, step143170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39521 : Forces 13 101 9 [1,8,6,0,0,4,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step82359
  decide +kernel

theorem step82360 : Forces 13 101 10 [1,0,6,8,0,4,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step221117 : Forces 13 101 12 [1,9,6,8,0,4,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221118 : Forces 13 101 12 [1,9,6,8,11,4,0,3,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step221119 : Forces 13 101 12 [1,9,6,8,0,4,11,3,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step221120 : Forces 13 101 12 [1,9,6,8,0,4,0,3,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step221121 : Forces 13 101 12 [1,9,6,8,0,4,0,3,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step143171 : Forces 13 101 11 [1,9,6,8,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step221117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221118⟩, True.intro⟩, step221119⟩, True.intro⟩, step221120⟩, step221121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82361 : Forces 13 101 10 [1,9,6,8,0,4,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step143171
  decide +kernel

theorem step82362 : Forces 13 101 10 [1,0,6,8,9,4,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82363 : Forces 13 101 10 [1,0,6,8,0,4,9,3,0,0,5,2] [] Required := by
  refine priced 10007 [(426,p 0x1964c4a0624e312626494820a31e3882),(35,p 0x653252812938d14a4122082),(106,p 0x32992940d14a40e1882),(958,p 0xca64a5014a50e1882),(106,p 0x324a5214a50e1882)] ?_
  decide +kernel

theorem step82364 : Forces 13 101 10 [1,0,6,8,0,4,0,3,9,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e622314818a3122082)] ?_
  decide +kernel

theorem step82365 : Forces 13 101 10 [1,0,6,8,0,4,0,3,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step39522 : Forces 13 101 9 [1,0,6,8,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step82360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82361⟩, True.intro⟩, True.intro⟩, step82362⟩, True.intro⟩, step82363⟩, True.intro⟩, step82364⟩, step82365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82366 : Forces 13 101 10 [1,0,6,0,8,4,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step221122 : Forces 13 101 12 [1,9,6,0,8,4,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221123 : Forces 13 101 12 [1,9,6,11,8,4,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221124 : Forces 13 101 12 [1,9,6,0,8,4,11,3,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step384829 : Forces 13 101 14 [1,9,6,0,8,4,0,3,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step384830 : Forces 13 101 14 [1,9,6,13,8,4,0,3,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step384831 : Forces 13 101 14 [1,9,6,0,8,4,13,3,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step384832 : Forces 13 101 14 [1,9,6,0,8,4,0,3,11,13,5,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step314394 : Forces 13 101 13 [1,9,6,0,8,4,0,3,11,0,5,2] [] Required := by
  refine splitGap ?_ step384829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384830⟩, True.intro⟩, True.intro⟩, step384831⟩, True.intro⟩, True.intro⟩, step384832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221125 : Forces 13 101 12 [1,9,6,0,8,4,0,3,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step314394
  decide +kernel

theorem step221126 : Forces 13 101 12 [1,9,6,0,8,4,0,3,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step143172 : Forces 13 101 11 [1,9,6,0,8,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step221122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221123⟩, True.intro⟩, True.intro⟩, step221124⟩, True.intro⟩, step221125⟩, step221126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82367 : Forces 13 101 10 [1,9,6,0,8,4,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step143172
  decide +kernel

theorem step82368 : Forces 13 101 10 [1,0,6,9,8,4,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82369 : Forces 13 101 10 [1,0,6,0,8,4,9,3,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step82370 : Forces 13 101 10 [1,0,6,0,8,4,0,3,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step143173 : Forces 13 101 11 [1,0,6,0,8,4,0,3,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143174 : Forces 13 101 11 [1,10,6,0,8,4,0,3,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step143175 : Forces 13 101 11 [1,0,6,10,8,4,0,3,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step143176 : Forces 13 101 11 [1,0,6,0,8,4,10,3,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step143177 : Forces 13 101 11 [1,0,6,0,8,4,0,3,10,9,5,2] [] Required := by
  refine priced 10003 [(46,p 0x1930e618729320831a3082),(91,p 0x1524e612729320831a3082),(46,p 0x1524e612729120831a3082),(867,p 0x1324e610728d1883122082)] ?_
  decide +kernel

theorem step82371 : Forces 13 101 10 [1,0,6,0,8,4,0,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step143173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143174⟩, True.intro⟩, step143175⟩, True.intro⟩, True.intro⟩, step143176⟩, True.intro⟩, step143177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39523 : Forces 13 101 9 [1,0,6,0,8,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step82366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82367⟩, True.intro⟩, step82368⟩, True.intro⟩, True.intro⟩, step82369⟩, True.intro⟩, step82370⟩, step82371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39524 : Forces 13 101 9 [1,0,6,0,0,4,8,3,0,0,5,2] [] Required := by
  refine priced 10006 [(455,p 0x32c98940c49c624c4d120831a3082),(90,p 0x32992940949c4a4c34b10830e1882),(91,p 0xca64a5034b10830e1882),(546,p 0xca64a5034910830e1882),(182,p 0x324a522c910830e1882),(272,p 0x2a4a522c910830e1882),(182,p 0xa92948b10840e1882)] ?_
  decide +kernel

theorem step39525 : Forces 13 101 9 [1,0,6,0,0,4,0,3,8,0,5,2] [] Required := by
  refine priced 9999 [(185,p 0x32629231482649cc44d1883162882),(926,p 0x32629231482649cc44d1883122082),(370,p 0x2239cc34910830e1882)] ?_
  decide +kernel

theorem step82372 : Forces 13 101 10 [1,0,6,0,0,4,0,3,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82373 : Forces 13 101 10 [1,9,6,0,0,4,0,3,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step82374 : Forces 13 101 10 [1,0,6,9,0,4,0,3,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step82375 : Forces 13 101 10 [1,0,6,0,9,4,0,3,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step82376 : Forces 13 101 10 [1,0,6,0,0,4,9,3,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step82377 : Forces 13 101 10 [1,0,6,0,0,4,0,3,9,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39526 : Forces 13 101 9 [1,0,6,0,0,4,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step82372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82373⟩, True.intro⟩, step82374⟩, step82375⟩, True.intro⟩, step82376⟩, True.intro⟩, step82377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17810 : Forces 13 101 8 [1,0,6,0,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39521⟩, True.intro⟩, step39522⟩, step39523⟩, True.intro⟩, step39524⟩, True.intro⟩, step39525⟩, step39526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8246 : Forces 13 101 7 [1,0,6,0,0,4,0,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17810
  decide +kernel

theorem step39527 : Forces 13 101 9 [1,0,0,6,0,4,0,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step143178 : Forces 13 101 11 [1,8,0,6,0,4,0,3,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221127 : Forces 13 101 12 [1,8,10,6,0,4,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221128 : Forces 13 101 12 [1,8,10,6,11,4,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221129 : Forces 13 101 12 [1,8,10,6,0,4,11,3,0,0,5,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step314395 : Forces 13 101 13 [1,8,10,6,0,4,0,3,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314396 : Forces 13 101 13 [1,8,10,6,12,4,0,3,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step314397 : Forces 13 101 13 [1,8,10,6,0,4,12,3,11,0,5,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step314398 : Forces 13 101 13 [1,8,10,6,0,4,0,3,11,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step221130 : Forces 13 101 12 [1,8,10,6,0,4,0,3,11,0,5,2] [] Required := by
  refine splitGap ?_ step314395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314396⟩, True.intro⟩, step314397⟩, True.intro⟩, True.intro⟩, step314398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221131 : Forces 13 101 12 [1,8,10,6,0,4,0,3,0,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step143179 : Forces 13 101 11 [1,8,10,6,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step221127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221128⟩, True.intro⟩, step221129⟩, True.intro⟩, step221130⟩, step221131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143180 : Forces 13 101 11 [1,8,0,6,10,4,0,3,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730839441c834618830c2),(454,p 0x1964c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step221132 : Forces 13 101 12 [1,8,0,6,0,4,10,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step221133 : Forces 13 101 12 [1,8,11,6,0,4,10,3,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step221134 : Forces 13 101 12 [1,8,0,6,11,4,10,3,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step221135 : Forces 13 101 12 [1,8,0,6,0,4,10,3,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step314399 : Forces 13 101 13 [1,8,0,6,0,4,10,3,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314400 : Forces 13 101 13 [1,8,12,6,0,4,10,3,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step314401 : Forces 13 101 13 [1,8,0,6,12,4,10,3,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step314402 : Forces 13 101 13 [1,8,0,6,0,4,10,3,12,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step221136 : Forces 13 101 12 [1,8,0,6,0,4,10,3,0,11,5,2] [] Required := by
  refine splitGap ?_ step314399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314400⟩, True.intro⟩, step314401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143181 : Forces 13 101 11 [1,8,0,6,0,4,10,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step221132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221133⟩, True.intro⟩, step221134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221135⟩, step221136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221137 : Forces 13 101 12 [1,8,0,6,0,4,0,3,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314403 : Forces 13 101 13 [1,8,11,6,0,4,0,3,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314404 : Forces 13 101 13 [1,8,11,6,12,4,0,3,10,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step314405 : Forces 13 101 13 [1,8,11,6,0,4,12,3,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step314406 : Forces 13 101 13 [1,8,11,6,0,4,0,3,10,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step221138 : Forces 13 101 12 [1,8,11,6,0,4,0,3,10,0,5,2] [] Required := by
  refine splitGap ?_ step314403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314404⟩, True.intro⟩, step314405⟩, True.intro⟩, True.intro⟩, step314406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221139 : Forces 13 101 12 [1,8,0,6,11,4,0,3,10,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730839441c834518828c2)] ?_
  decide +kernel

theorem step314407 : Forces 13 101 13 [1,8,0,6,0,4,11,3,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314408 : Forces 13 101 13 [1,8,12,6,0,4,11,3,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step314409 : Forces 13 101 13 [1,8,0,6,12,4,11,3,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step314410 : Forces 13 101 13 [1,8,0,6,0,4,11,3,10,12,5,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step221140 : Forces 13 101 12 [1,8,0,6,0,4,11,3,10,0,5,2] [] Required := by
  refine splitGap ?_ step314407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314408⟩, True.intro⟩, step314409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221141 : Forces 13 101 12 [1,8,0,6,0,4,0,3,10,11,5,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step143182 : Forces 13 101 11 [1,8,0,6,0,4,0,3,10,0,5,2] [] Required := by
  refine splitGap ?_ step221137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221138⟩, True.intro⟩, step221139⟩, True.intro⟩, step221140⟩, True.intro⟩, True.intro⟩, step221141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221142 : Forces 13 101 12 [1,8,0,6,0,4,0,3,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221143 : Forces 13 101 12 [1,8,11,6,0,4,0,3,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step221144 : Forces 13 101 12 [1,8,0,6,11,4,0,3,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step221145 : Forces 13 101 12 [1,8,0,6,0,4,11,3,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step221146 : Forces 13 101 12 [1,8,0,6,0,4,0,3,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step143183 : Forces 13 101 11 [1,8,0,6,0,4,0,3,0,10,5,2] [] Required := by
  refine splitGap ?_ step221142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221143⟩, True.intro⟩, step221144⟩, True.intro⟩, step221145⟩, True.intro⟩, step221146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82378 : Forces 13 101 10 [1,8,0,6,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step143178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143179⟩, True.intro⟩, step143180⟩, True.intro⟩, step143181⟩, True.intro⟩, step143182⟩, step143183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39528 : Forces 13 101 9 [1,8,0,6,0,4,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step82378
  decide +kernel

theorem step82379 : Forces 13 101 10 [1,0,8,6,0,4,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step221147 : Forces 13 101 12 [1,9,8,6,0,4,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221148 : Forces 13 101 12 [1,9,8,6,11,4,0,3,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step221149 : Forces 13 101 12 [1,9,8,6,0,4,11,3,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step221150 : Forces 13 101 12 [1,9,8,6,0,4,0,3,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step221151 : Forces 13 101 12 [1,9,8,6,0,4,0,3,0,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step143184 : Forces 13 101 11 [1,9,8,6,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step221147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221148⟩, True.intro⟩, step221149⟩, True.intro⟩, step221150⟩, step221151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82380 : Forces 13 101 10 [1,9,8,6,0,4,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step143184
  decide +kernel

theorem step82381 : Forces 13 101 10 [1,0,8,6,9,4,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82382 : Forces 13 101 10 [1,0,8,6,0,4,9,3,0,0,5,2] [] Required := by
  refine priced 10007 [(426,p 0x1964c4a0624e312626494820a31e3882),(35,p 0x653252812938d14a4122082),(106,p 0x32992940d14a40e1882),(958,p 0xca64a5014a50e1882),(106,p 0x324a5214a50e1882)] ?_
  decide +kernel

theorem step82383 : Forces 13 101 10 [1,0,8,6,0,4,0,3,9,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e622314818a3122082)] ?_
  decide +kernel

theorem step82384 : Forces 13 101 10 [1,0,8,6,0,4,0,3,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step39529 : Forces 13 101 9 [1,0,8,6,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step82379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82380⟩, True.intro⟩, True.intro⟩, step82381⟩, True.intro⟩, step82382⟩, True.intro⟩, step82383⟩, step82384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39530 : Forces 13 101 9 [1,0,0,6,8,4,0,3,0,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step39531 : Forces 13 101 9 [1,0,0,6,0,4,8,3,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x32c98940c49c624c4c829089a3082),(1177,p 0xa52838a1082),(588,p 0x38a1082)] ?_
  decide +kernel

theorem step39532 : Forces 13 101 9 [1,0,0,6,0,4,0,3,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step82385 : Forces 13 101 10 [1,0,0,6,0,4,0,3,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step221152 : Forces 13 101 12 [1,9,0,6,0,4,0,3,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314411 : Forces 13 101 13 [1,9,11,6,0,4,0,3,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step314412 : Forces 13 101 13 [1,9,11,6,12,4,0,3,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x3262504c939841ca),(2,p 0x1525282241cc)] ?_
  decide +kernel

theorem step314413 : Forces 13 101 13 [1,9,11,6,0,4,12,3,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step314414 : Forces 13 101 13 [1,9,11,6,0,4,0,3,12,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221153 : Forces 13 101 12 [1,9,11,6,0,4,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step314411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314412⟩, True.intro⟩, step314413⟩, True.intro⟩, step314414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221154 : Forces 13 101 12 [1,9,0,6,11,4,0,3,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step221155 : Forces 13 101 12 [1,9,0,6,0,4,11,3,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step221156 : Forces 13 101 12 [1,9,0,6,0,4,0,3,11,8,5,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step143185 : Forces 13 101 11 [1,9,0,6,0,4,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step221152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221153⟩, True.intro⟩, step221154⟩, True.intro⟩, step221155⟩, True.intro⟩, step221156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82386 : Forces 13 101 10 [1,9,0,6,0,4,0,3,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step143185
  decide +kernel

theorem step82387 : Forces 13 101 10 [1,0,9,6,0,4,0,3,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step82388 : Forces 13 101 10 [1,0,0,6,9,4,0,3,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step82389 : Forces 13 101 10 [1,0,0,6,0,4,9,3,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step82390 : Forces 13 101 10 [1,0,0,6,0,4,0,3,9,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39533 : Forces 13 101 9 [1,0,0,6,0,4,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step82385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82386⟩, step82387⟩, True.intro⟩, step82388⟩, True.intro⟩, step82389⟩, True.intro⟩, step82390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17811 : Forces 13 101 8 [1,0,0,6,0,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39528⟩, step39529⟩, True.intro⟩, step39530⟩, True.intro⟩, step39531⟩, True.intro⟩, step39532⟩, step39533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8247 : Forces 13 101 7 [1,0,0,6,0,4,0,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17811
  decide +kernel

theorem step39534 : Forces 13 101 9 [1,0,0,0,6,4,0,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step221157 : Forces 13 101 12 [1,8,0,0,6,4,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314415 : Forces 13 101 13 [1,8,11,0,6,4,0,3,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314416 : Forces 13 101 13 [1,8,11,12,6,4,0,3,0,0,5,2] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step314417 : Forces 13 101 13 [1,8,11,0,6,4,12,3,0,0,5,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step384833 : Forces 13 101 14 [1,8,11,0,6,4,0,3,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step384834 : Forces 13 101 14 [1,8,11,13,6,4,0,3,12,0,5,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step384835 : Forces 13 101 14 [1,8,11,0,6,4,13,3,12,0,5,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step384836 : Forces 13 101 14 [1,8,11,0,6,4,0,3,12,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step314418 : Forces 13 101 13 [1,8,11,0,6,4,0,3,12,0,5,2] [] Required := by
  refine splitGap ?_ step384833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384834⟩, True.intro⟩, True.intro⟩, step384835⟩, True.intro⟩, True.intro⟩, step384836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314419 : Forces 13 101 13 [1,8,11,0,6,4,0,3,0,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step221158 : Forces 13 101 12 [1,8,11,0,6,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step314415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314416⟩, True.intro⟩, True.intro⟩, step314417⟩, True.intro⟩, step314418⟩, step314419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221159 : Forces 13 101 12 [1,8,0,11,6,4,0,3,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730939441c834618830c2),(454,p 0x1964c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step221160 : Forces 13 101 12 [1,8,0,0,6,4,11,3,0,0,5,2] [] Required := by
  refine priced 10000 [(238,p 0x1964c4a0624e31261892933c618830c2),(1191,p 0x653252812938d24318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step314420 : Forces 13 101 13 [1,8,0,0,6,4,0,3,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step384837 : Forces 13 101 14 [1,8,12,0,6,4,0,3,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step384838 : Forces 13 101 14 [1,8,12,13,6,4,0,3,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step384839 : Forces 13 101 14 [1,8,12,0,6,4,13,3,11,0,5,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step384840 : Forces 13 101 14 [1,8,12,0,6,4,0,3,11,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step314421 : Forces 13 101 13 [1,8,12,0,6,4,0,3,11,0,5,2] [] Required := by
  refine splitGap ?_ step384837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384838⟩, True.intro⟩, True.intro⟩, step384839⟩, True.intro⟩, True.intro⟩, step384840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314422 : Forces 13 101 13 [1,8,0,12,6,4,0,3,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step314423 : Forces 13 101 13 [1,8,0,0,6,4,12,3,11,0,5,2] [] Required := by
  refine priced 50 [(4,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d24418820c2)] ?_
  decide +kernel

theorem step314424 : Forces 13 101 13 [1,8,0,0,6,4,0,3,11,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step221161 : Forces 13 101 12 [1,8,0,0,6,4,0,3,11,0,5,2] [] Required := by
  refine splitGap ?_ step314420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314421⟩, step314422⟩, True.intro⟩, True.intro⟩, step314423⟩, True.intro⟩, True.intro⟩, step314424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314425 : Forces 13 101 13 [1,8,0,0,6,4,0,3,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step384841 : Forces 13 101 14 [1,8,12,0,6,4,0,3,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384842 : Forces 13 101 14 [1,8,12,13,6,4,0,3,0,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c8)] ?_
  decide +kernel

theorem step384843 : Forces 13 101 14 [1,8,12,0,6,4,13,3,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step384844 : Forces 13 101 14 [1,8,12,0,6,4,0,3,13,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step314426 : Forces 13 101 13 [1,8,12,0,6,4,0,3,0,11,5,2] [] Required := by
  refine splitGap ?_ step384841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384842⟩, True.intro⟩, True.intro⟩, step384843⟩, True.intro⟩, step384844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314427 : Forces 13 101 13 [1,8,0,12,6,4,0,3,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step314428 : Forces 13 101 13 [1,8,0,0,6,4,12,3,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step314429 : Forces 13 101 13 [1,8,0,0,6,4,0,3,12,11,5,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step221162 : Forces 13 101 12 [1,8,0,0,6,4,0,3,0,11,5,2] [] Required := by
  refine splitGap ?_ step314425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314426⟩, step314427⟩, True.intro⟩, True.intro⟩, step314428⟩, True.intro⟩, step314429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143186 : Forces 13 101 11 [1,8,0,0,6,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step221157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221158⟩, step221159⟩, True.intro⟩, True.intro⟩, step221160⟩, True.intro⟩, step221161⟩, step221162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82391 : Forces 13 101 10 [1,8,0,0,6,4,0,3,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step143186
  decide +kernel

theorem step39535 : Forces 13 101 9 [1,8,0,0,6,4,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step82391
  decide +kernel

theorem step82392 : Forces 13 101 10 [1,0,8,0,6,4,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step82393 : Forces 13 101 10 [1,9,8,0,6,4,0,3,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step82394 : Forces 13 101 10 [1,0,8,9,6,4,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82395 : Forces 13 101 10 [1,0,8,0,6,4,9,3,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(185,p 0x1964c4a0524e252612928f1883162882),(1667,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step82396 : Forces 13 101 10 [1,0,8,0,6,4,0,3,9,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step221163 : Forces 13 101 12 [1,0,8,0,6,4,0,3,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step384845 : Forces 13 101 14 [1,11,8,0,6,4,0,3,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384846 : Forces 13 101 14 [1,11,8,13,6,4,0,3,0,9,5,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step384847 : Forces 13 101 14 [1,11,8,0,6,4,13,3,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step384848 : Forces 13 101 14 [1,11,8,0,6,4,0,3,13,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314430 : Forces 13 101 13 [1,11,8,0,6,4,0,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step384845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384846⟩, True.intro⟩, True.intro⟩, step384847⟩, True.intro⟩, step384848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221164 : Forces 13 101 12 [1,11,8,0,6,4,0,3,0,9,5,2] [] Required := by
  refine advance 0 2 ?_ step314430
  decide +kernel

theorem step221165 : Forces 13 101 12 [1,0,8,11,6,4,0,3,0,9,5,2] [] Required := by
  refine priced 10004 [(323,p 0x64c4a0a92730839441c820e31a3082),(645,p 0x3262504c939841ca1ce4162882)] ?_
  decide +kernel

theorem step221166 : Forces 13 101 12 [1,0,8,0,6,4,11,3,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step221167 : Forces 13 101 12 [1,0,8,0,6,4,0,3,11,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143187 : Forces 13 101 11 [1,0,8,0,6,4,0,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step221163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221164⟩, True.intro⟩, step221165⟩, True.intro⟩, True.intro⟩, step221166⟩, True.intro⟩, step221167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82397 : Forces 13 101 10 [1,0,8,0,6,4,0,3,0,9,5,2] [] Required := by
  refine advance 4 6 ?_ step143187
  decide +kernel

theorem step39536 : Forces 13 101 9 [1,0,8,0,6,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step82392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82393⟩, True.intro⟩, step82394⟩, True.intro⟩, True.intro⟩, step82395⟩, True.intro⟩, step82396⟩, step82397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39537 : Forces 13 101 9 [1,0,0,8,6,4,0,3,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step39538 : Forces 13 101 9 [1,0,0,0,6,4,8,3,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step39539 : Forces 13 101 9 [1,0,0,0,6,4,0,3,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482649cc24e51e6922082),(1,p 0x294a1238a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step82398 : Forces 13 101 10 [1,0,0,0,6,4,0,3,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step82399 : Forces 13 101 10 [1,9,0,0,6,4,0,3,0,8,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step221168 : Forces 13 101 12 [1,0,9,0,6,4,0,3,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step422489 : Forces 13 101 15 [1,11,9,0,6,4,0,3,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step422490 : Forces 13 101 15 [1,11,9,14,6,4,0,3,0,8,5,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step422491 : Forces 13 101 15 [1,11,9,0,6,4,14,3,0,8,5,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step422492 : Forces 13 101 15 [1,11,9,0,6,4,0,3,14,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x992730839468c41852082902),(666,p 0x2641cc20e51a2906)] ?_
  decide +kernel

theorem step384849 : Forces 13 101 14 [1,11,9,0,6,4,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step422489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422490⟩, True.intro⟩, True.intro⟩, step422491⟩, True.intro⟩, step422492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314431 : Forces 13 101 13 [1,11,9,0,6,4,0,3,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step384849
  decide +kernel

theorem step221169 : Forces 13 101 12 [1,11,9,0,6,4,0,3,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step314431
  decide +kernel

theorem step221170 : Forces 13 101 12 [1,0,9,11,6,4,0,3,0,8,5,2] [] Required := by
  refine priced 10004 [(323,p 0x64c4a0a92730839441c820e31a3082),(645,p 0x3262504c939841ca1ce4162882)] ?_
  decide +kernel

theorem step221171 : Forces 13 101 12 [1,0,9,0,6,4,11,3,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step221172 : Forces 13 101 12 [1,0,9,0,6,4,0,3,11,8,5,2] [] Required := by
  refine priced 9998 [(345,p 0x1324e610728d1883122082),(689,p 0x1320e610728d1883122082),(345,p 0x1320e610728d14830e1882)] ?_
  decide +kernel

theorem step143188 : Forces 13 101 11 [1,0,9,0,6,4,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step221168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221169⟩, True.intro⟩, step221170⟩, True.intro⟩, True.intro⟩, step221171⟩, True.intro⟩, step221172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82400 : Forces 13 101 10 [1,0,9,0,6,4,0,3,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step143188
  decide +kernel

theorem step82401 : Forces 13 101 10 [1,0,0,9,6,4,0,3,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step82402 : Forces 13 101 10 [1,0,0,0,6,4,9,3,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step82403 : Forces 13 101 10 [1,0,0,0,6,4,0,3,9,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step39540 : Forces 13 101 9 [1,0,0,0,6,4,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step82398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82399⟩, step82400⟩, step82401⟩, True.intro⟩, True.intro⟩, step82402⟩, True.intro⟩, step82403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17812 : Forces 13 101 8 [1,0,0,0,6,4,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39535⟩, step39536⟩, step39537⟩, True.intro⟩, True.intro⟩, step39538⟩, True.intro⟩, step39539⟩, step39540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8248 : Forces 13 101 7 [1,0,0,0,6,4,0,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17812
  decide +kernel

theorem step8249 : Forces 13 101 7 [1,0,0,0,0,4,6,3,0,0,5,2] [] Required := by
  refine priced 10003 [(345,p 0x659312818938c4989a689a3082),(345,p 0x657292812938949889a4922082),(344,p 0x194c94a069648e1882),(345,p 0x194c94a069238e1882),(690,p 0x294a1238a1082)] ?_
  decide +kernel

theorem step8250 : Forces 13 101 7 [1,0,0,0,0,4,0,3,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939899a6922082),(1,p 0x1238a1082)] ?_
  decide +kernel

end Pure13L101
