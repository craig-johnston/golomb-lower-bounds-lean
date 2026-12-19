import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4581 : Forces 13 101 7 [1,0,2,0,0,0,0,5,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step4582 : Forces 13 101 7 [1,6,2,0,0,0,0,5,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4583 : Forces 13 101 7 [1,0,2,6,0,0,0,5,0,0,4,3] [] Required := by
  refine priced 10000 [(200,p 0x659312832ca2414820a3162882),(57,p 0x65931282a9a241481ca3162882),(28,p 0x6592d282699e314818a3162882),(376,p 0x6592d282699a314818a3162882),(29,p 0x65729282699a314818a3122082),(33,p 0x65525282699a294814a3122082),(723,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step25071 : Forces 13 101 9 [1,0,2,0,6,0,0,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step25072 : Forces 13 101 9 [1,8,2,0,6,0,0,5,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32c96941344831468c41852082902),(2,p 0x1525291e318c),(1,p 0x39ce)] ?_
  decide +kernel

theorem step25073 : Forces 13 101 9 [1,0,2,8,6,0,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step55565 : Forces 13 101 10 [1,0,2,0,6,8,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step352962 : Forces 13 101 14 [1,9,2,0,6,8,0,5,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step352963 : Forces 13 101 14 [1,9,2,13,6,8,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step432935 : Forces 13 101 16 [1,9,2,0,6,8,13,5,0,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step432936 : Forces 13 101 16 [1,9,2,15,6,8,13,5,0,0,4,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step444743 : Forces 13 101 17 [1,9,2,0,6,8,13,5,15,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444744 : Forces 13 101 17 [1,9,2,16,6,8,13,5,15,0,4,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step444745 : Forces 13 101 17 [1,9,2,0,6,8,13,5,15,16,4,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step432937 : Forces 13 101 16 [1,9,2,0,6,8,13,5,15,0,4,3] [] Required := by
  refine splitGap ?_ step444743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432938 : Forces 13 101 16 [1,9,2,0,6,8,13,5,0,15,4,3] [] Required := by
  refine priced 2 [(1,p 0x132528122106)] ?_
  decide +kernel

theorem step405865 : Forces 13 101 15 [1,9,2,0,6,8,13,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step432935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432937⟩, step432938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352964 : Forces 13 101 14 [1,9,2,0,6,8,13,5,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step405865
  decide +kernel

theorem step352965 : Forces 13 101 14 [1,9,2,0,6,8,0,5,13,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step352966 : Forces 13 101 14 [1,9,2,0,6,8,0,5,0,13,4,3] [] Required := by
  refine priced 9999 [(714,p 0x64c4a0992730839468c41852082902),(1429,p 0x99294111ce6122106)] ?_
  decide +kernel

theorem step261941 : Forces 13 101 13 [1,9,2,0,6,8,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step352962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352963⟩, True.intro⟩, True.intro⟩, step352964⟩, True.intro⟩, step352965⟩, step352966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173678 : Forces 13 101 12 [1,9,2,0,6,8,0,5,0,0,4,3] [] Required := by
  refine advance 0 3 ?_ step261941
  decide +kernel

theorem step107359 : Forces 13 101 11 [1,9,2,0,6,8,0,5,0,0,4,3] [] Required := by
  refine advance 1 3 ?_ step173678
  decide +kernel

theorem step55566 : Forces 13 101 10 [1,9,2,0,6,8,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step107359
  decide +kernel

theorem step55567 : Forces 13 101 10 [1,0,2,9,6,8,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step55568 : Forces 13 101 10 [1,0,2,0,6,8,9,5,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step55569 : Forces 13 101 10 [1,0,2,0,6,8,0,5,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step107360 : Forces 13 101 11 [1,0,2,0,6,8,0,5,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step107361 : Forces 13 101 11 [1,10,2,0,6,8,0,5,0,9,4,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step107362 : Forces 13 101 11 [1,0,2,10,6,8,0,5,0,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step107363 : Forces 13 101 11 [1,0,2,0,6,8,10,5,0,9,4,3] [] Required := by
  refine priced 16 [(1,p 0x19292812938b14830e1882),(3,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step107364 : Forces 13 101 11 [1,0,2,0,6,8,0,5,10,9,4,3] [] Required := by
  refine priced 10000 [(48,p 0x1728e612729120831a3082),(104,p 0x1728e612728f1c831a3082),(48,p 0x1728e610728f1c831a3082),(19,p 0x1720e610728f1c83162882),(200,p 0x1720e610728d1883162882),(219,p 0x1520e610728d1883162882),(19,p 0x1120e60e728d1483162882),(95,p 0x1120e60e728b1483122082),(19,p 0x890730b1483122082),(915,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step55570 : Forces 13 101 10 [1,0,2,0,6,8,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step107360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107361⟩, True.intro⟩, step107362⟩, True.intro⟩, True.intro⟩, step107363⟩, True.intro⟩, step107364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25074 : Forces 13 101 9 [1,0,2,0,6,8,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step55565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55566⟩, True.intro⟩, step55567⟩, True.intro⟩, True.intro⟩, step55568⟩, True.intro⟩, step55569⟩, step55570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55571 : Forces 13 101 10 [1,0,2,0,6,0,8,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step405866 : Forces 13 101 15 [1,9,2,0,6,0,8,5,0,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step405867 : Forces 13 101 15 [1,9,2,14,6,0,8,5,0,0,4,3] [] Required := by
  refine priced 10000 [(411,p 0x32c98940a49c99062863103186),(222,p 0x32c98940949c99062863103186),(126,p 0x1964b4a04a4e4483143188),(159,p 0xcae5250252722418a),(601,p 0x653252822318a),(32,p 0x194c94a0318c),(31,p 0x5494a4318c)] ?_
  decide +kernel

theorem step432939 : Forces 13 101 16 [1,9,2,0,6,14,8,5,0,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step432940 : Forces 13 101 16 [1,9,2,15,6,14,8,5,0,0,4,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step432941 : Forces 13 101 16 [1,9,2,0,6,14,8,5,15,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step432942 : Forces 13 101 16 [1,9,2,0,6,14,8,5,0,15,4,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step405868 : Forces 13 101 15 [1,9,2,0,6,14,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step432939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432941⟩, step432942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432943 : Forces 13 101 16 [1,9,2,0,6,0,8,5,14,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432944 : Forces 13 101 16 [1,9,2,15,6,0,8,5,14,0,4,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step444746 : Forces 13 101 17 [1,9,2,0,6,15,8,5,14,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444747 : Forces 13 101 17 [1,9,2,16,6,15,8,5,14,0,4,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step444748 : Forces 13 101 17 [1,9,2,0,6,15,8,5,14,16,4,3] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step432945 : Forces 13 101 16 [1,9,2,0,6,15,8,5,14,0,4,3] [] Required := by
  refine splitGap ?_ step444746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432946 : Forces 13 101 16 [1,9,2,0,6,0,8,5,14,15,4,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step405869 : Forces 13 101 15 [1,9,2,0,6,0,8,5,14,0,4,3] [] Required := by
  refine splitGap ?_ step432943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432944⟩, True.intro⟩, step432945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432947 : Forces 13 101 16 [1,9,2,0,6,0,8,5,0,14,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step432948 : Forces 13 101 16 [1,9,2,15,6,0,8,5,0,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step432949 : Forces 13 101 16 [1,9,2,0,6,15,8,5,0,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step444749 : Forces 13 101 17 [1,9,2,0,6,0,8,5,15,14,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444750 : Forces 13 101 17 [1,9,2,16,6,0,8,5,15,14,4,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step444751 : Forces 13 101 17 [1,9,2,0,6,16,8,5,15,14,4,3] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step432950 : Forces 13 101 16 [1,9,2,0,6,0,8,5,15,14,4,3] [] Required := by
  refine splitGap ?_ step444749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444750⟩, True.intro⟩, step444751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405870 : Forces 13 101 15 [1,9,2,0,6,0,8,5,0,14,4,3] [] Required := by
  refine splitGap ?_ step432947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432948⟩, True.intro⟩, step432949⟩, True.intro⟩, True.intro⟩, step432950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352967 : Forces 13 101 14 [1,9,2,0,6,0,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step405866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405867⟩, True.intro⟩, step405868⟩, True.intro⟩, True.intro⟩, step405869⟩, step405870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261942 : Forces 13 101 13 [1,9,2,0,6,0,8,5,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step352967
  decide +kernel

theorem step173679 : Forces 13 101 12 [1,9,2,0,6,0,8,5,0,0,4,3] [] Required := by
  refine advance 0 3 ?_ step261942
  decide +kernel

theorem step107365 : Forces 13 101 11 [1,9,2,0,6,0,8,5,0,0,4,3] [] Required := by
  refine advance 1 3 ?_ step173679
  decide +kernel

theorem step55572 : Forces 13 101 10 [1,9,2,0,6,0,8,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step107365
  decide +kernel

theorem step55573 : Forces 13 101 10 [1,0,2,9,6,0,8,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step55574 : Forces 13 101 10 [1,0,2,0,6,9,8,5,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step55575 : Forces 13 101 10 [1,0,2,0,6,0,8,5,9,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step55576 : Forces 13 101 10 [1,0,2,0,6,0,8,5,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step25075 : Forces 13 101 9 [1,0,2,0,6,0,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step55571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55572⟩, True.intro⟩, step55573⟩, True.intro⟩, step55574⟩, True.intro⟩, True.intro⟩, step55575⟩, step55576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25076 : Forces 13 101 9 [1,0,2,0,6,0,0,5,8,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step55577 : Forces 13 101 10 [1,0,2,0,6,0,0,5,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step55578 : Forces 13 101 10 [1,9,2,0,6,0,0,5,0,8,4,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step55579 : Forces 13 101 10 [1,0,2,9,6,0,0,5,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step55580 : Forces 13 101 10 [1,0,2,0,6,9,0,5,0,8,4,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step107366 : Forces 13 101 11 [1,0,2,0,6,0,9,5,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107367 : Forces 13 101 11 [1,10,2,0,6,0,9,5,0,8,4,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step107368 : Forces 13 101 11 [1,0,2,10,6,0,9,5,0,8,4,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step107369 : Forces 13 101 11 [1,0,2,0,6,10,9,5,0,8,4,3] [] Required := by
  refine priced 16 [(1,p 0x19292812938b14830e1882),(3,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step107370 : Forces 13 101 11 [1,0,2,0,6,0,9,5,10,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step55581 : Forces 13 101 10 [1,0,2,0,6,0,9,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step107366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107367⟩, True.intro⟩, step107368⟩, True.intro⟩, step107369⟩, True.intro⟩, True.intro⟩, step107370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55582 : Forces 13 101 10 [1,0,2,0,6,0,0,5,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step25077 : Forces 13 101 9 [1,0,2,0,6,0,0,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step55577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55578⟩, True.intro⟩, step55579⟩, True.intro⟩, step55580⟩, step55581⟩, True.intro⟩, step55582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11357 : Forces 13 101 8 [1,0,2,0,6,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step25071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25072⟩, True.intro⟩, step25073⟩, True.intro⟩, step25074⟩, step25075⟩, True.intro⟩, step25076⟩, step25077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4584 : Forces 13 101 7 [1,0,2,0,6,0,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11357
  decide +kernel

theorem step25078 : Forces 13 101 9 [1,0,2,0,0,6,0,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step25079 : Forces 13 101 9 [1,8,2,0,0,6,0,5,0,0,4,3] [] Required := by
  refine priced 9999 [(714,p 0x32c98941324e62268c41852082902),(1072,p 0xca64a504473986922106),(357,p 0xaa64a504473986922106)] ?_
  decide +kernel

theorem step25080 : Forces 13 101 9 [1,0,2,8,0,6,0,5,0,0,4,3] [] Required := by
  refine priced 9999 [(163,p 0x32c98941930e626414820a31a3082),(338,p 0x32c98941324e61e314818a3122082),(351,p 0x32b92941320e61a314818a3122082),(689,p 0x32a92941120e61a294814a3122082),(25,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step55583 : Forces 13 101 10 [1,0,2,0,8,6,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55584 : Forces 13 101 10 [1,9,2,0,8,6,0,5,0,0,4,3] [] Required := by
  refine priced 9999 [(385,p 0x1964c4a0992730839468c41852082902),(384,p 0x1964b4a0992730839468c41852082902),(1154,p 0x3299294111ce6122106),(385,p 0x94a439ce)] ?_
  decide +kernel

theorem step55585 : Forces 13 101 10 [1,0,2,9,8,6,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step55586 : Forces 13 101 10 [1,0,2,0,8,6,9,5,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step55587 : Forces 13 101 10 [1,0,2,0,8,6,0,5,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step55588 : Forces 13 101 10 [1,0,2,0,8,6,0,5,0,9,4,3] [] Required := by
  refine priced 10 [(1,p 0xc96941320e610728d1883122082),(1,p 0x4c94a088e730910830e1882)] ?_
  decide +kernel

theorem step25081 : Forces 13 101 9 [1,0,2,0,8,6,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step55583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55584⟩, True.intro⟩, step55585⟩, True.intro⟩, True.intro⟩, step55586⟩, True.intro⟩, step55587⟩, step55588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25082 : Forces 13 101 9 [1,0,2,0,0,6,8,5,0,0,4,3] [] Required := by
  refine priced 10005 [(391,p 0x32c98940c49c624c4d120831e3882),(234,p 0x195494a04a4e3c91083122082),(78,p 0x195494a04a4e3491083122082),(313,p 0x195494a04a4e34910830e1882),(312,p 0xca64a5034910830e1882),(234,p 0x324a5234910830e1882)] ?_
  decide +kernel

theorem step25083 : Forces 13 101 9 [1,0,2,0,0,6,0,5,8,0,4,3] [] Required := by
  refine priced 10000 [(455,p 0x32629231482649cc44d1883162882),(454,p 0x32629231482649cc44d1883122082),(909,p 0x2d4a2239cc34910830e1882)] ?_
  decide +kernel

theorem step25084 : Forces 13 101 9 [1,0,2,0,0,6,0,5,0,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x192d282641cc44d1883122082),(1,p 0x1325282239cc34910830e1882)] ?_
  decide +kernel

theorem step11358 : Forces 13 101 8 [1,0,2,0,0,6,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step25078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25079⟩, True.intro⟩, step25080⟩, step25081⟩, True.intro⟩, step25082⟩, True.intro⟩, step25083⟩, step25084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4585 : Forces 13 101 7 [1,0,2,0,0,6,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11358
  decide +kernel

theorem step25085 : Forces 13 101 9 [1,0,2,0,0,0,6,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step25086 : Forces 13 101 9 [1,8,2,0,0,0,6,5,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step25087 : Forces 13 101 9 [1,0,2,8,0,0,6,5,0,0,4,3] [] Required := by
  refine priced 10002 [(312,p 0x32c98940c49caa2414820a3162882),(782,p 0x32b92940949c89e294814a3122082),(156,p 0x32b92940949c89a294814a3122082),(156,p 0x195494a089a294814a3122082),(157,p 0x195494a0896294814a3122082)] ?_
  decide +kernel

theorem step55589 : Forces 13 101 10 [1,0,2,0,8,0,6,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55590 : Forces 13 101 10 [1,9,2,0,8,0,6,5,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step55591 : Forces 13 101 10 [1,0,2,9,8,0,6,5,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step55592 : Forces 13 101 10 [1,0,2,0,8,9,6,5,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step55593 : Forces 13 101 10 [1,0,2,0,8,0,6,5,9,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step107371 : Forces 13 101 11 [1,0,2,0,8,0,6,5,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107372 : Forces 13 101 11 [1,10,2,0,8,0,6,5,0,9,4,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step107373 : Forces 13 101 11 [1,0,2,10,8,0,6,5,0,9,4,3] [] Required := by
  refine priced 10000 [(411,p 0x64c4a0524e4c8314318818c3162882),(222,p 0x64c4a04a4e4c8314318818c3162882),(126,p 0x325a50252722418a18c4162882),(159,p 0x17292812939120c5162882),(601,p 0x992941118c50e1882),(32,p 0x264a5018c60e1882),(31,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step107374 : Forces 13 101 11 [1,0,2,0,8,10,6,5,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step107375 : Forces 13 101 11 [1,0,2,0,8,0,6,5,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step55594 : Forces 13 101 10 [1,0,2,0,8,0,6,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step107371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107372⟩, True.intro⟩, step107373⟩, True.intro⟩, step107374⟩, True.intro⟩, True.intro⟩, step107375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25088 : Forces 13 101 9 [1,0,2,0,8,0,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step55589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55590⟩, True.intro⟩, step55591⟩, True.intro⟩, step55592⟩, True.intro⟩, True.intro⟩, step55593⟩, step55594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25089 : Forces 13 101 9 [1,0,2,0,0,8,6,5,0,0,4,3] [] Required := by
  refine priced 10005 [(391,p 0x32c98940c49c624c4d120831e3882),(234,p 0x195494a04a4e3c91083122082),(78,p 0x195494a04a4e3491083122082),(313,p 0x195494a04a4e34910830e1882),(312,p 0xca64a5034910830e1882),(234,p 0x324a5234910830e1882)] ?_
  decide +kernel

theorem step25090 : Forces 13 101 9 [1,0,2,0,0,0,6,5,8,0,4,3] [] Required := by
  refine priced 10004 [(192,p 0x326292314818a3934cf1c83162882),(385,p 0x326292314814a39344d1883162882),(385,p 0x326292314814a39344b1483122082),(769,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step25091 : Forces 13 101 9 [1,0,2,0,0,0,6,5,0,8,4,3] [] Required := by
  refine priced 10000 [(588,p 0x19312818939344f1c83162882),(98,p 0x192d2814939144b1483122082),(294,p 0x992941134910830e1882),(883,p 0x12948f2c910830e1882)] ?_
  decide +kernel

theorem step11359 : Forces 13 101 8 [1,0,2,0,0,0,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step25085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25086⟩, True.intro⟩, step25087⟩, step25088⟩, step25089⟩, True.intro⟩, True.intro⟩, step25090⟩, step25091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4586 : Forces 13 101 7 [1,0,2,0,0,0,6,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11359
  decide +kernel

theorem step4587 : Forces 13 101 7 [1,0,2,0,0,0,0,5,6,0,4,3] [] Required := by
  refine priced 9999 [(714,p 0x64c52462904d344d1883162882),(397,p 0x64c52462904d33cd1483122082),(79,p 0x113cb10840e1882),(318,p 0x44f14a50e1882),(79,p 0x41ce14a50e1882)] ?_
  decide +kernel

theorem step4588 : Forces 13 101 7 [1,0,2,0,0,0,0,5,0,6,4,3] [] Required := by
  refine priced 10000 [(455,p 0x32625055144d1883162882),(454,p 0x32625055144d1883122082),(909,p 0x4a5244f34910830e1882)] ?_
  decide +kernel

theorem step1608 : Forces 13 101 6 [1,0,2,0,0,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step4581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4582⟩, True.intro⟩, step4583⟩, step4584⟩, step4585⟩, step4586⟩, True.intro⟩, step4587⟩, step4588⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
