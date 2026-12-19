import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8129 : Forces 13 101 7 [1,0,4,0,0,0,0,3,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step8130 : Forces 13 101 7 [1,6,4,0,0,0,0,3,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step8131 : Forces 13 101 7 [1,0,4,6,0,0,0,3,0,0,5,2] [] Required := by
  refine priced 10002 [(98,p 0x659312832aa2414820a3162882),(196,p 0x65931282a9a241481ca3162882),(833,p 0x65729282689a314814a3122082),(148,p 0x65525282689a314814a3122082),(294,p 0x65525282289a294814a3122082),(196,p 0x318c)] ?_
  decide +kernel

theorem step39103 : Forces 13 101 9 [1,0,4,0,6,0,0,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step142528 : Forces 13 101 11 [1,8,4,0,6,0,0,3,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step142529 : Forces 13 101 11 [1,8,4,10,6,0,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step220642 : Forces 13 101 12 [1,8,4,0,6,10,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step220643 : Forces 13 101 12 [1,8,4,11,6,10,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step440250 : Forces 13 101 16 [1,8,4,0,6,10,11,3,0,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step440251 : Forces 13 101 16 [1,8,4,15,6,10,11,3,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step440252 : Forces 13 101 16 [1,8,4,0,6,10,11,3,15,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step440253 : Forces 13 101 16 [1,8,4,0,6,10,11,3,0,15,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x132528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step422313 : Forces 13 101 15 [1,8,4,0,6,10,11,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step440250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440252⟩, step440253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384528 : Forces 13 101 14 [1,8,4,0,6,10,11,3,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step422313
  decide +kernel

theorem step313944 : Forces 13 101 13 [1,8,4,0,6,10,11,3,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step384528
  decide +kernel

theorem step220644 : Forces 13 101 12 [1,8,4,0,6,10,11,3,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step313944
  decide +kernel

theorem step220645 : Forces 13 101 12 [1,8,4,0,6,10,0,3,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468c41852082902),(1,p 0xa52841ce)] ?_
  decide +kernel

theorem step220646 : Forces 13 101 12 [1,8,4,0,6,10,0,3,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step142530 : Forces 13 101 11 [1,8,4,0,6,10,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step220642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220643⟩, True.intro⟩, True.intro⟩, step220644⟩, True.intro⟩, step220645⟩, step220646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142531 : Forces 13 101 11 [1,8,4,0,6,0,10,3,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142532 : Forces 13 101 11 [1,8,4,0,6,0,0,3,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step142533 : Forces 13 101 11 [1,8,4,0,6,0,0,3,0,10,5,2] [] Required := by
  refine priced 2 [(1,p 0x264a5044d18c5122106)] ?_
  decide +kernel

theorem step81725 : Forces 13 101 10 [1,8,4,0,6,0,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step142528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142529⟩, True.intro⟩, step142530⟩, step142531⟩, True.intro⟩, step142532⟩, step142533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39104 : Forces 13 101 9 [1,8,4,0,6,0,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step81725
  decide +kernel

theorem step39105 : Forces 13 101 9 [1,0,4,8,6,0,0,3,0,0,5,2] [] Required := by
  refine priced 10000 [(411,p 0x32c9894154c8314318818c3162882),(222,p 0x32c9894134c8314318818c3162882),(126,p 0x1964b4a09a2418a18c4162882),(159,p 0xcae52504d120c5162882),(601,p 0xca64a5045118c50e1882),(32,p 0x32992941118c60e1882),(31,p 0xa92949118c60e1882)] ?_
  decide +kernel

theorem step81726 : Forces 13 101 10 [1,0,4,0,6,8,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step81727 : Forces 13 101 10 [1,9,4,0,6,8,0,3,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step81728 : Forces 13 101 10 [1,0,4,9,6,8,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step81729 : Forces 13 101 10 [1,0,4,0,6,8,9,3,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(185,p 0x1964c4a0524e252612928f1883162882),(1667,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step81730 : Forces 13 101 10 [1,0,4,0,6,8,0,3,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step81731 : Forces 13 101 10 [1,0,4,0,6,8,0,3,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step39106 : Forces 13 101 9 [1,0,4,0,6,8,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step81726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81727⟩, True.intro⟩, step81728⟩, True.intro⟩, True.intro⟩, step81729⟩, True.intro⟩, step81730⟩, step81731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81732 : Forces 13 101 10 [1,0,4,0,6,0,8,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step313945 : Forces 13 101 13 [1,9,4,0,6,0,8,3,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step313946 : Forces 13 101 13 [1,9,4,12,6,0,8,3,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271e318a)] ?_
  decide +kernel

theorem step440254 : Forces 13 101 16 [1,9,4,0,6,12,8,3,0,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step440255 : Forces 13 101 16 [1,9,4,15,6,12,8,3,0,0,5,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step440256 : Forces 13 101 16 [1,9,4,0,6,12,8,3,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step440257 : Forces 13 101 16 [1,9,4,0,6,12,8,3,0,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step422314 : Forces 13 101 15 [1,9,4,0,6,12,8,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step440254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440256⟩, step440257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384529 : Forces 13 101 14 [1,9,4,0,6,12,8,3,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step422314
  decide +kernel

theorem step313947 : Forces 13 101 13 [1,9,4,0,6,12,8,3,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step384529
  decide +kernel

theorem step313948 : Forces 13 101 13 [1,9,4,0,6,0,8,3,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step440258 : Forces 13 101 16 [1,9,4,0,6,0,8,3,0,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step440259 : Forces 13 101 16 [1,9,4,15,6,0,8,3,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step447680 : Forces 13 101 17 [1,9,4,0,6,15,8,3,0,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447681 : Forces 13 101 17 [1,9,4,16,6,15,8,3,0,12,5,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step447682 : Forces 13 101 17 [1,9,4,0,6,15,8,3,16,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step440260 : Forces 13 101 16 [1,9,4,0,6,15,8,3,0,12,5,2] [] Required := by
  refine splitGap ?_ step447680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440261 : Forces 13 101 16 [1,9,4,0,6,0,8,3,15,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step422315 : Forces 13 101 15 [1,9,4,0,6,0,8,3,0,12,5,2] [] Required := by
  refine splitGap ?_ step440258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440259⟩, True.intro⟩, step440260⟩, True.intro⟩, True.intro⟩, step440261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384530 : Forces 13 101 14 [1,9,4,0,6,0,8,3,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step422315
  decide +kernel

theorem step313949 : Forces 13 101 13 [1,9,4,0,6,0,8,3,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step384530
  decide +kernel

theorem step220647 : Forces 13 101 12 [1,9,4,0,6,0,8,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step313945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313946⟩, True.intro⟩, step313947⟩, True.intro⟩, True.intro⟩, step313948⟩, step313949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142534 : Forces 13 101 11 [1,9,4,0,6,0,8,3,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step220647
  decide +kernel

theorem step81733 : Forces 13 101 10 [1,9,4,0,6,0,8,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step142534
  decide +kernel

theorem step81734 : Forces 13 101 10 [1,0,4,9,6,0,8,3,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(625,p 0xcb25250252722418a1cc4162882),(208,p 0x1925290e1882),(417,p 0xa1082)] ?_
  decide +kernel

theorem step81735 : Forces 13 101 10 [1,0,4,0,6,9,8,3,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(185,p 0x1964c4a0524e252612928f1883162882),(1667,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step81736 : Forces 13 101 10 [1,0,4,0,6,0,8,3,9,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step142535 : Forces 13 101 11 [1,0,4,0,6,0,8,3,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142536 : Forces 13 101 11 [1,10,4,0,6,0,8,3,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step142537 : Forces 13 101 11 [1,0,4,10,6,0,8,3,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step142538 : Forces 13 101 11 [1,0,4,0,6,10,8,3,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step142539 : Forces 13 101 11 [1,0,4,0,6,0,8,3,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step81737 : Forces 13 101 10 [1,0,4,0,6,0,8,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step142535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142536⟩, True.intro⟩, step142537⟩, True.intro⟩, step142538⟩, True.intro⟩, True.intro⟩, step142539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39107 : Forces 13 101 9 [1,0,4,0,6,0,8,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step81732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81733⟩, True.intro⟩, step81734⟩, True.intro⟩, step81735⟩, True.intro⟩, True.intro⟩, step81736⟩, step81737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39108 : Forces 13 101 9 [1,0,4,0,6,0,0,3,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step81738 : Forces 13 101 10 [1,0,4,0,6,0,0,3,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step81739 : Forces 13 101 10 [1,9,4,0,6,0,0,3,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step81740 : Forces 13 101 10 [1,0,4,9,6,0,0,3,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step81741 : Forces 13 101 10 [1,0,4,0,6,9,0,3,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step142540 : Forces 13 101 11 [1,0,4,0,6,0,9,3,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142541 : Forces 13 101 11 [1,10,4,0,6,0,9,3,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step142542 : Forces 13 101 11 [1,0,4,10,6,0,9,3,0,8,5,2] [] Required := by
  refine priced 5001 [(265,p 0x64c4a0624e4c831441881cc3162882),(76,p 0x326250312726418a1cc4162882),(568,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step220648 : Forces 13 101 12 [1,0,4,0,6,10,9,3,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step220649 : Forces 13 101 12 [1,11,4,0,6,10,9,3,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step220650 : Forces 13 101 12 [1,0,4,11,6,10,9,3,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step220651 : Forces 13 101 12 [1,0,4,0,6,10,9,3,11,8,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step142543 : Forces 13 101 11 [1,0,4,0,6,10,9,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step220648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220649⟩, True.intro⟩, step220650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142544 : Forces 13 101 11 [1,0,4,0,6,0,9,3,10,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81742 : Forces 13 101 10 [1,0,4,0,6,0,9,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step142540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142541⟩, True.intro⟩, step142542⟩, True.intro⟩, step142543⟩, True.intro⟩, True.intro⟩, step142544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81743 : Forces 13 101 10 [1,0,4,0,6,0,0,3,9,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39109 : Forces 13 101 9 [1,0,4,0,6,0,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step81738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81739⟩, True.intro⟩, step81740⟩, True.intro⟩, step81741⟩, step81742⟩, True.intro⟩, step81743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17568 : Forces 13 101 8 [1,0,4,0,6,0,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39104⟩, True.intro⟩, step39105⟩, True.intro⟩, step39106⟩, step39107⟩, True.intro⟩, step39108⟩, step39109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8132 : Forces 13 101 7 [1,0,4,0,6,0,0,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17568
  decide +kernel

theorem step39110 : Forces 13 101 9 [1,0,4,0,0,6,0,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step142545 : Forces 13 101 11 [1,8,4,0,0,6,0,3,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step142546 : Forces 13 101 11 [1,8,4,10,0,6,0,3,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x3299294111ce61a2948),(1,p 0x2a992940739c294a)] ?_
  decide +kernel

theorem step220652 : Forces 13 101 12 [1,8,4,0,10,6,0,3,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step220653 : Forces 13 101 12 [1,8,4,11,10,6,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step220654 : Forces 13 101 12 [1,8,4,0,10,6,11,3,0,0,5,2] [] Required := by
  refine priced 2 [(1,p 0x154c94a02108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step440262 : Forces 13 101 16 [1,8,4,0,10,6,0,3,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440263 : Forces 13 101 16 [1,8,4,15,10,6,0,3,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step440264 : Forces 13 101 16 [1,8,4,0,10,6,15,3,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step450078 : Forces 13 101 18 [1,8,4,0,10,6,0,3,11,15,5,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450079 : Forces 13 101 18 [1,8,4,17,10,6,0,3,11,15,5,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step450080 : Forces 13 101 18 [1,8,4,0,10,6,17,3,11,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step447683 : Forces 13 101 17 [1,8,4,0,10,6,0,3,11,15,5,2] [] Required := by
  refine splitGap ?_ step450078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450079⟩, True.intro⟩, True.intro⟩, step450080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440265 : Forces 13 101 16 [1,8,4,0,10,6,0,3,11,15,5,2] [] Required := by
  refine advance 4 6 ?_ step447683
  decide +kernel

theorem step422316 : Forces 13 101 15 [1,8,4,0,10,6,0,3,11,0,5,2] [] Required := by
  refine splitGap ?_ step440262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440263⟩, True.intro⟩, True.intro⟩, step440264⟩, True.intro⟩, True.intro⟩, step440265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384531 : Forces 13 101 14 [1,8,4,0,10,6,0,3,11,0,5,2] [] Required := by
  refine advance 7 9 ?_ step422316
  decide +kernel

theorem step313950 : Forces 13 101 13 [1,8,4,0,10,6,0,3,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step384531
  decide +kernel

theorem step220655 : Forces 13 101 12 [1,8,4,0,10,6,0,3,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step313950
  decide +kernel

theorem step220656 : Forces 13 101 12 [1,8,4,0,10,6,0,3,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step142547 : Forces 13 101 11 [1,8,4,0,10,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step220652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220653⟩, True.intro⟩, True.intro⟩, step220654⟩, True.intro⟩, step220655⟩, step220656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142548 : Forces 13 101 11 [1,8,4,0,0,6,10,3,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142549 : Forces 13 101 11 [1,8,4,0,0,6,0,3,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step142550 : Forces 13 101 11 [1,8,4,0,0,6,0,3,0,10,5,2] [] Required := by
  refine priced 2 [(1,p 0x992940839c6922106)] ?_
  decide +kernel

theorem step81744 : Forces 13 101 10 [1,8,4,0,0,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step142545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142546⟩, step142547⟩, True.intro⟩, step142548⟩, True.intro⟩, step142549⟩, step142550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39111 : Forces 13 101 9 [1,8,4,0,0,6,0,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step81744
  decide +kernel

theorem step81745 : Forces 13 101 10 [1,0,4,8,0,6,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step81746 : Forces 13 101 10 [1,9,4,8,0,6,0,3,0,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0x1964c4a0992730f18a40c51852882942),(2083,p 0x3299294111ce61a2948),(833,p 0x4c94a039ce)] ?_
  decide +kernel

theorem step81747 : Forces 13 101 10 [1,0,4,8,9,6,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step81748 : Forces 13 101 10 [1,0,4,8,0,6,9,3,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step81749 : Forces 13 101 10 [1,0,4,8,0,6,0,3,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step142551 : Forces 13 101 11 [1,0,4,8,0,6,0,3,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step142552 : Forces 13 101 11 [1,10,4,8,0,6,0,3,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step142553 : Forces 13 101 11 [1,0,4,8,10,6,0,3,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step142554 : Forces 13 101 11 [1,0,4,8,0,6,10,3,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step142555 : Forces 13 101 11 [1,0,4,8,0,6,0,3,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step81750 : Forces 13 101 10 [1,0,4,8,0,6,0,3,0,9,5,2] [] Required := by
  refine splitGap ?_ step142551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142552⟩, True.intro⟩, True.intro⟩, step142553⟩, True.intro⟩, step142554⟩, True.intro⟩, step142555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39112 : Forces 13 101 9 [1,0,4,8,0,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step81745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81746⟩, True.intro⟩, True.intro⟩, step81747⟩, True.intro⟩, step81748⟩, True.intro⟩, step81749⟩, step81750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81751 : Forces 13 101 10 [1,0,4,0,8,6,0,3,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step81752 : Forces 13 101 10 [1,9,4,0,8,6,0,3,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step81753 : Forces 13 101 10 [1,0,4,9,8,6,0,3,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step81754 : Forces 13 101 10 [1,0,4,0,8,6,9,3,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(185,p 0x1964c4a0524e252612928f1883162882),(1667,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step81755 : Forces 13 101 10 [1,0,4,0,8,6,0,3,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step81756 : Forces 13 101 10 [1,0,4,0,8,6,0,3,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step39113 : Forces 13 101 9 [1,0,4,0,8,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step81751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81752⟩, True.intro⟩, step81753⟩, True.intro⟩, True.intro⟩, step81754⟩, True.intro⟩, step81755⟩, step81756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39114 : Forces 13 101 9 [1,0,4,0,0,6,8,3,0,0,5,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98940c49c624c4d120831a3082),(833,p 0xca64a5034910830e1882),(625,p 0xba64a5034910830e1882)] ?_
  decide +kernel

theorem step39115 : Forces 13 101 9 [1,0,4,0,0,6,0,3,8,0,5,2] [] Required := by
  refine priced 10000 [(278,p 0x32629231482649cc44d1883162882),(833,p 0x32629231482649cc44d1883122082),(556,p 0x10738b10840e1882)] ?_
  decide +kernel

theorem step81757 : Forces 13 101 10 [1,0,4,0,0,6,0,3,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step81758 : Forces 13 101 10 [1,9,4,0,0,6,0,3,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step81759 : Forces 13 101 10 [1,0,4,9,0,6,0,3,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step81760 : Forces 13 101 10 [1,0,4,0,9,6,0,3,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step81761 : Forces 13 101 10 [1,0,4,0,0,6,9,3,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step81762 : Forces 13 101 10 [1,0,4,0,0,6,0,3,9,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39116 : Forces 13 101 9 [1,0,4,0,0,6,0,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step81757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81758⟩, True.intro⟩, step81759⟩, step81760⟩, True.intro⟩, step81761⟩, True.intro⟩, step81762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17569 : Forces 13 101 8 [1,0,4,0,0,6,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39111⟩, True.intro⟩, step39112⟩, step39113⟩, True.intro⟩, step39114⟩, True.intro⟩, step39115⟩, step39116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8133 : Forces 13 101 7 [1,0,4,0,0,6,0,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17569
  decide +kernel

theorem step39117 : Forces 13 101 9 [1,0,4,0,0,0,6,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step39118 : Forces 13 101 9 [1,8,4,0,0,0,6,3,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step39119 : Forces 13 101 9 [1,0,4,8,0,0,6,3,0,0,5,2] [] Required := by
  refine priced 10000 [(488,p 0x32c98940c49c9a241481ca3162882),(853,p 0x32a92940949c89a294814a3122082),(244,p 0xc92949114a50e1882)] ?_
  decide +kernel

theorem step142556 : Forces 13 101 11 [1,0,4,0,8,0,6,3,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step313951 : Forces 13 101 13 [1,10,4,0,8,0,6,3,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step313952 : Forces 13 101 13 [1,10,4,12,8,0,6,3,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xcaa4a50252722318a)] ?_
  decide +kernel

theorem step313953 : Forces 13 101 13 [1,10,4,0,8,12,6,3,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step313954 : Forces 13 101 13 [1,10,4,0,8,0,6,3,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step384532 : Forces 13 101 14 [1,10,4,0,8,0,6,3,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384533 : Forces 13 101 14 [1,10,4,13,8,0,6,3,0,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step384534 : Forces 13 101 14 [1,10,4,0,8,13,6,3,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step384535 : Forces 13 101 14 [1,10,4,0,8,0,6,3,13,12,5,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step313955 : Forces 13 101 13 [1,10,4,0,8,0,6,3,0,12,5,2] [] Required := by
  refine splitGap ?_ step384532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384533⟩, True.intro⟩, step384534⟩, True.intro⟩, True.intro⟩, step384535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220657 : Forces 13 101 12 [1,10,4,0,8,0,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step313951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313952⟩, True.intro⟩, step313953⟩, True.intro⟩, True.intro⟩, step313954⟩, step313955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142557 : Forces 13 101 11 [1,10,4,0,8,0,6,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step220657
  decide +kernel

theorem step142558 : Forces 13 101 11 [1,0,4,10,8,0,6,3,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(833,p 0x65525281293911cc5122082),(417,p 0x194c94a04a4e1cc60e1882)] ?_
  decide +kernel

theorem step142559 : Forces 13 101 11 [1,0,4,0,8,10,6,3,0,0,5,2] [] Required := by
  refine priced 10000 [(294,p 0x1964c4a0624e2d2612929120831a3082),(1765,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step142560 : Forces 13 101 11 [1,0,4,0,8,0,6,3,10,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x19314918a40c51c992628f1883162882),(666,p 0xc52888c628b10830e1882)] ?_
  decide +kernel

theorem step220658 : Forces 13 101 12 [1,0,4,0,8,0,6,3,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step220659 : Forces 13 101 12 [1,11,4,0,8,0,6,3,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step220660 : Forces 13 101 12 [1,0,4,11,8,0,6,3,0,10,5,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step220661 : Forces 13 101 12 [1,0,4,0,8,11,6,3,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step220662 : Forces 13 101 12 [1,0,4,0,8,0,6,3,11,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step142561 : Forces 13 101 11 [1,0,4,0,8,0,6,3,0,10,5,2] [] Required := by
  refine splitGap ?_ step220658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220659⟩, True.intro⟩, step220660⟩, True.intro⟩, step220661⟩, True.intro⟩, True.intro⟩, step220662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81763 : Forces 13 101 10 [1,0,4,0,8,0,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step142556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142557⟩, True.intro⟩, step142558⟩, True.intro⟩, step142559⟩, True.intro⟩, True.intro⟩, step142560⟩, step142561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39120 : Forces 13 101 9 [1,0,4,0,8,0,6,3,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step81763
  decide +kernel

theorem step39121 : Forces 13 101 9 [1,0,4,0,0,8,6,3,0,0,5,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98940c49c624c4d120831a3082),(833,p 0xca64a5034910830e1882),(625,p 0xba64a5034910830e1882)] ?_
  decide +kernel

theorem step39122 : Forces 13 101 9 [1,0,4,0,0,0,6,3,8,0,5,2] [] Required := by
  refine priced 10003 [(593,p 0x326292314818a3934cf1883162882),(222,p 0x326292314818a39344d1483162882),(222,p 0x14a50f2c910830e1882),(407,p 0xf2c910830e1882),(223,p 0x3cb10840e1882),(37,p 0x14a50a1082)] ?_
  decide +kernel

theorem step142562 : Forces 13 101 11 [1,0,4,0,0,0,6,3,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step142563 : Forces 13 101 11 [1,10,4,0,0,0,6,3,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step142564 : Forces 13 101 11 [1,0,4,10,0,0,6,3,0,8,5,2] [] Required := by
  refine priced 5001 [(265,p 0xc98940c49c9a241481ca3162882),(76,p 0xc98940c49c9a2394814a3162882),(227,p 0x4a523cb14a40e1882),(341,p 0x12948f14a50e1882)] ?_
  decide +kernel

theorem step220663 : Forces 13 101 12 [1,0,4,0,10,0,6,3,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step220664 : Forces 13 101 12 [1,11,4,0,10,0,6,3,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step220665 : Forces 13 101 12 [1,0,4,11,10,0,6,3,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step220666 : Forces 13 101 12 [1,0,4,0,10,11,6,3,0,8,5,2] [] Required := by
  refine priced 9998 [(571,p 0x64c4a0624e29261292911c83162882),(1286,p 0x12948910830e1882),(143,p 0x25290a1082)] ?_
  decide +kernel

theorem step220667 : Forces 13 101 12 [1,0,4,0,10,0,6,3,11,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step142565 : Forces 13 101 11 [1,0,4,0,10,0,6,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step220663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220664⟩, True.intro⟩, step220665⟩, True.intro⟩, step220666⟩, True.intro⟩, True.intro⟩, step220667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142566 : Forces 13 101 11 [1,0,4,0,0,10,6,3,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0xc98940c49c524c4511c83162882),(3,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step142567 : Forces 13 101 11 [1,0,4,0,0,0,6,3,10,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81764 : Forces 13 101 10 [1,0,4,0,0,0,6,3,0,8,5,2] [] Required := by
  refine splitGap ?_ step142562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142563⟩, True.intro⟩, step142564⟩, step142565⟩, step142566⟩, True.intro⟩, True.intro⟩, step142567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39123 : Forces 13 101 9 [1,0,4,0,0,0,6,3,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step81764
  decide +kernel

theorem step17570 : Forces 13 101 8 [1,0,4,0,0,0,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39118⟩, True.intro⟩, step39119⟩, step39120⟩, step39121⟩, True.intro⟩, True.intro⟩, step39122⟩, step39123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8134 : Forces 13 101 7 [1,0,4,0,0,0,6,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17570
  decide +kernel

theorem step8135 : Forces 13 101 7 [1,0,4,0,0,0,0,3,6,0,5,2] [] Required := by
  refine priced 10000 [(748,p 0x64c524629055344d1883162882),(233,p 0x64c52462904d344d1883122082),(47,p 0x64c52462904d344b1483122082),(187,p 0x44f2c910830e1882),(187,p 0x3cd14a50e1882),(280,p 0xf18c60e1082)] ?_
  decide +kernel

theorem step39124 : Forces 13 101 9 [1,0,4,0,0,0,0,3,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step39125 : Forces 13 101 9 [1,8,4,0,0,0,0,3,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step39126 : Forces 13 101 9 [1,0,4,8,0,0,0,3,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x193128268a2314818a3122082),(455,p 0x1529282289a294814a3122082),(909,p 0x44d14a50a1082)] ?_
  decide +kernel

theorem step81765 : Forces 13 101 10 [1,0,4,0,8,0,0,3,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step81766 : Forces 13 101 10 [1,9,4,0,8,0,0,3,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step81767 : Forces 13 101 10 [1,0,4,9,8,0,0,3,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step142568 : Forces 13 101 11 [1,0,4,0,8,9,0,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142569 : Forces 13 101 11 [1,10,4,0,8,9,0,3,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step142570 : Forces 13 101 11 [1,0,4,10,8,9,0,3,0,6,5,2] [] Required := by
  refine priced 10000 [(411,p 0x1931282a49cc20e5162882),(222,p 0x1931282649cc20e5162882),(126,p 0x192d282641cc20e5162882),(159,p 0x1729282641cc20e5162882),(601,p 0x992941120e60e1882),(32,p 0x264a5020e70e1882),(31,p 0x4a5220e70e1882)] ?_
  decide +kernel

theorem step142571 : Forces 13 101 11 [1,0,4,0,8,9,10,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step142572 : Forces 13 101 11 [1,0,4,0,8,9,0,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step81768 : Forces 13 101 10 [1,0,4,0,8,9,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step142568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142569⟩, True.intro⟩, step142570⟩, True.intro⟩, True.intro⟩, step142571⟩, True.intro⟩, step142572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142573 : Forces 13 101 11 [1,0,4,0,8,0,9,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142574 : Forces 13 101 11 [1,10,4,0,8,0,9,3,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step142575 : Forces 13 101 11 [1,0,4,10,8,0,9,3,0,6,5,2] [] Required := by
  refine priced 5001 [(265,p 0x64c4a0624e4c831441881cc3162882),(76,p 0x326250312726418a1cc4162882),(568,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step422317 : Forces 13 101 15 [1,0,4,0,8,10,9,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step422318 : Forces 13 101 15 [1,14,4,0,8,10,9,3,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step422319 : Forces 13 101 15 [1,0,4,14,8,10,9,3,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step422320 : Forces 13 101 15 [1,0,4,0,8,10,9,3,14,6,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step384536 : Forces 13 101 14 [1,0,4,0,8,10,9,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step422318⟩, True.intro⟩, step422319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313956 : Forces 13 101 13 [1,0,4,0,8,10,9,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384536
  decide +kernel

theorem step220668 : Forces 13 101 12 [1,0,4,0,8,10,9,3,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step313956
  decide +kernel

theorem step142576 : Forces 13 101 11 [1,0,4,0,8,10,9,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step220668
  decide +kernel

theorem step142577 : Forces 13 101 11 [1,0,4,0,8,0,9,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step81769 : Forces 13 101 10 [1,0,4,0,8,0,9,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step142573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142574⟩, True.intro⟩, step142575⟩, True.intro⟩, step142576⟩, True.intro⟩, True.intro⟩, step142577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81770 : Forces 13 101 10 [1,0,4,0,8,0,0,3,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39127 : Forces 13 101 9 [1,0,4,0,8,0,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step81765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81766⟩, True.intro⟩, step81767⟩, True.intro⟩, step81768⟩, step81769⟩, True.intro⟩, step81770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81771 : Forces 13 101 10 [1,0,4,0,0,8,0,3,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step81772 : Forces 13 101 10 [1,9,4,0,0,8,0,3,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step81773 : Forces 13 101 10 [1,0,4,9,0,8,0,3,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step142578 : Forces 13 101 11 [1,0,4,0,9,8,0,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142579 : Forces 13 101 11 [1,10,4,0,9,8,0,3,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step142580 : Forces 13 101 11 [1,0,4,10,9,8,0,3,0,6,5,2] [] Required := by
  refine priced 10000 [(411,p 0x1931282a49cc20e5162882),(222,p 0x1931282649cc20e5162882),(126,p 0x192d282641cc20e5162882),(159,p 0x1729282641cc20e5162882),(601,p 0x992941120e60e1882),(32,p 0x264a5020e70e1882),(31,p 0x4a5220e70e1882)] ?_
  decide +kernel

theorem step142581 : Forces 13 101 11 [1,0,4,0,9,8,10,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step142582 : Forces 13 101 11 [1,0,4,0,9,8,0,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step81774 : Forces 13 101 10 [1,0,4,0,9,8,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step142578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142579⟩, True.intro⟩, step142580⟩, True.intro⟩, True.intro⟩, step142581⟩, True.intro⟩, step142582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81775 : Forces 13 101 10 [1,0,4,0,0,8,9,3,0,6,5,2] [] Required := by
  refine priced 10000 [(172,p 0xc98940c49c524c45120831a3082),(345,p 0xc98940c49c524c4511c83162882),(1380,p 0x264a5034910830e1882)] ?_
  decide +kernel

theorem step81776 : Forces 13 101 10 [1,0,4,0,0,8,0,3,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39128 : Forces 13 101 9 [1,0,4,0,0,8,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step81771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81772⟩, True.intro⟩, step81773⟩, step81774⟩, True.intro⟩, step81775⟩, True.intro⟩, step81776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39129 : Forces 13 101 9 [1,0,4,0,0,0,8,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39130 : Forces 13 101 9 [1,0,4,0,0,0,0,3,8,6,5,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17571 : Forces 13 101 8 [1,0,4,0,0,0,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step39124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39125⟩, True.intro⟩, step39126⟩, step39127⟩, step39128⟩, step39129⟩, True.intro⟩, step39130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8136 : Forces 13 101 7 [1,0,4,0,0,0,0,3,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step17571
  decide +kernel

theorem step3134 : Forces 13 101 6 [1,0,4,0,0,0,0,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step8129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8130⟩, True.intro⟩, step8131⟩, step8132⟩, step8133⟩, step8134⟩, True.intro⟩, step8135⟩, step8136⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
