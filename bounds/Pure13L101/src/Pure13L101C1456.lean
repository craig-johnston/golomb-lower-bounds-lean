import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40540 : Forces 13 101 9 [1,0,5,0,7,0,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step145077 : Forces 13 101 11 [1,8,5,0,7,0,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step145078 : Forces 13 101 11 [1,8,5,10,7,0,0,0,3,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step223661 : Forces 13 101 12 [1,8,5,0,7,10,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223662 : Forces 13 101 12 [1,8,5,11,7,10,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step317048 : Forces 13 101 13 [1,8,5,0,7,10,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317049 : Forces 13 101 13 [1,8,5,12,7,10,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step447993 : Forces 13 101 17 [1,8,5,0,7,10,11,12,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447994 : Forces 13 101 17 [1,8,5,16,7,10,11,12,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step447995 : Forces 13 101 17 [1,8,5,0,7,10,11,12,3,16,4,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step440793 : Forces 13 101 16 [1,8,5,0,7,10,11,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step447993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423485 : Forces 13 101 15 [1,8,5,0,7,10,11,12,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440793
  decide +kernel

theorem step386473 : Forces 13 101 14 [1,8,5,0,7,10,11,12,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step423485
  decide +kernel

theorem step317050 : Forces 13 101 13 [1,8,5,0,7,10,11,12,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step386473
  decide +kernel

theorem step317051 : Forces 13 101 13 [1,8,5,0,7,10,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step223663 : Forces 13 101 12 [1,8,5,0,7,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317050⟩, True.intro⟩, step317051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223664 : Forces 13 101 12 [1,8,5,0,7,10,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223665 : Forces 13 101 12 [1,8,5,0,7,10,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step145079 : Forces 13 101 11 [1,8,5,0,7,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223662⟩, True.intro⟩, True.intro⟩, step223663⟩, step223664⟩, True.intro⟩, step223665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223666 : Forces 13 101 12 [1,8,5,0,7,0,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223667 : Forces 13 101 12 [1,8,5,11,7,0,10,0,3,0,4,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step317052 : Forces 13 101 13 [1,8,5,0,7,11,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317053 : Forces 13 101 13 [1,8,5,12,7,11,10,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step447996 : Forces 13 101 17 [1,8,5,0,7,11,10,12,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447997 : Forces 13 101 17 [1,8,5,16,7,11,10,12,3,0,4,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step447998 : Forces 13 101 17 [1,8,5,0,7,11,10,12,3,16,4,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step440794 : Forces 13 101 16 [1,8,5,0,7,11,10,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step447996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423486 : Forces 13 101 15 [1,8,5,0,7,11,10,12,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440794
  decide +kernel

theorem step386474 : Forces 13 101 14 [1,8,5,0,7,11,10,12,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step423486
  decide +kernel

theorem step317054 : Forces 13 101 13 [1,8,5,0,7,11,10,12,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step386474
  decide +kernel

theorem step317055 : Forces 13 101 13 [1,8,5,0,7,11,10,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step223668 : Forces 13 101 12 [1,8,5,0,7,11,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317054⟩, True.intro⟩, step317055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223669 : Forces 13 101 12 [1,8,5,0,7,0,10,11,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223670 : Forces 13 101 12 [1,8,5,0,7,0,10,0,3,11,4,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step145080 : Forces 13 101 11 [1,8,5,0,7,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223667⟩, True.intro⟩, step223668⟩, True.intro⟩, step223669⟩, True.intro⟩, step223670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145081 : Forces 13 101 11 [1,8,5,0,7,0,0,10,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step145082 : Forces 13 101 11 [1,8,5,0,7,0,0,0,3,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step84124 : Forces 13 101 10 [1,8,5,0,7,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145078⟩, True.intro⟩, step145079⟩, step145080⟩, step145081⟩, True.intro⟩, step145082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40541 : Forces 13 101 9 [1,8,5,0,7,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84124
  decide +kernel

theorem step40542 : Forces 13 101 9 [1,0,5,8,7,0,0,0,3,0,4,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step84125 : Forces 13 101 10 [1,0,5,0,7,8,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step84126 : Forces 13 101 10 [1,9,5,0,7,8,0,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84127 : Forces 13 101 10 [1,0,5,9,7,8,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step145083 : Forces 13 101 11 [1,0,5,0,7,8,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145084 : Forces 13 101 11 [1,10,5,0,7,8,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step145085 : Forces 13 101 11 [1,0,5,10,7,8,9,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step145086 : Forces 13 101 11 [1,0,5,0,7,8,9,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145087 : Forces 13 101 11 [1,0,5,0,7,8,9,0,3,10,4,2] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step84128 : Forces 13 101 10 [1,0,5,0,7,8,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145084⟩, True.intro⟩, step145085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145086⟩, True.intro⟩, step145087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84129 : Forces 13 101 10 [1,0,5,0,7,8,0,9,3,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41324e612728d1883162882),(1,p 0x19314918a41324e612728d1883122082)] ?_
  decide +kernel

theorem step84130 : Forces 13 101 10 [1,0,5,0,7,8,0,0,3,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step40543 : Forces 13 101 9 [1,0,5,0,7,8,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84126⟩, True.intro⟩, step84127⟩, True.intro⟩, True.intro⟩, step84128⟩, step84129⟩, True.intro⟩, step84130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84131 : Forces 13 101 10 [1,0,5,0,7,0,8,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223671 : Forces 13 101 12 [1,9,5,0,7,0,8,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223672 : Forces 13 101 12 [1,9,5,11,7,0,8,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step317056 : Forces 13 101 13 [1,9,5,0,7,11,8,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317057 : Forces 13 101 13 [1,9,5,12,7,11,8,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step317058 : Forces 13 101 13 [1,9,5,0,7,11,8,12,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step317059 : Forces 13 101 13 [1,9,5,0,7,11,8,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step223673 : Forces 13 101 12 [1,9,5,0,7,11,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317058⟩, True.intro⟩, step317059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223674 : Forces 13 101 12 [1,9,5,0,7,0,8,11,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223675 : Forces 13 101 12 [1,9,5,0,7,0,8,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step145088 : Forces 13 101 11 [1,9,5,0,7,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223672⟩, True.intro⟩, step223673⟩, True.intro⟩, step223674⟩, True.intro⟩, step223675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84132 : Forces 13 101 10 [1,9,5,0,7,0,8,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145088
  decide +kernel

theorem step84133 : Forces 13 101 10 [1,0,5,9,7,0,8,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step145089 : Forces 13 101 11 [1,0,5,0,7,9,8,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145090 : Forces 13 101 11 [1,10,5,0,7,9,8,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step145091 : Forces 13 101 11 [1,0,5,10,7,9,8,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step145092 : Forces 13 101 11 [1,0,5,0,7,9,8,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145093 : Forces 13 101 11 [1,0,5,0,7,9,8,0,3,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step84134 : Forces 13 101 10 [1,0,5,0,7,9,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145090⟩, True.intro⟩, step145091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145092⟩, True.intro⟩, step145093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84135 : Forces 13 101 10 [1,0,5,0,7,0,8,9,3,0,4,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84136 : Forces 13 101 10 [1,0,5,0,7,0,8,0,3,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40544 : Forces 13 101 9 [1,0,5,0,7,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84132⟩, True.intro⟩, step84133⟩, True.intro⟩, step84134⟩, True.intro⟩, step84135⟩, True.intro⟩, step84136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40545 : Forces 13 101 9 [1,0,5,0,7,0,0,8,3,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step40546 : Forces 13 101 9 [1,0,5,0,7,0,0,0,3,8,4,2] [] Required := by
  refine priced 10002 [(179,p 0xcaa78e628d1883162882),(357,p 0xaa678e628d18830e1882),(893,p 0xaa678e628b14830e1882),(357,p 0x9a278e628b14830e1882),(178,p 0x2689e318a14840e1882),(357,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step18325 : Forces 13 101 8 [1,0,5,0,7,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40541⟩, True.intro⟩, step40542⟩, True.intro⟩, step40543⟩, step40544⟩, step40545⟩, True.intro⟩, step40546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40547 : Forces 13 101 9 [1,0,5,0,0,7,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step145094 : Forces 13 101 11 [1,8,5,0,0,7,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step223676 : Forces 13 101 12 [1,8,5,10,0,7,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step223677 : Forces 13 101 12 [1,8,5,10,11,7,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step317060 : Forces 13 101 13 [1,8,5,10,0,7,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317061 : Forces 13 101 13 [1,8,5,10,12,7,11,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317062 : Forces 13 101 13 [1,8,5,10,0,7,11,12,3,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step317063 : Forces 13 101 13 [1,8,5,10,0,7,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223678 : Forces 13 101 12 [1,8,5,10,0,7,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317061⟩, True.intro⟩, True.intro⟩, step317062⟩, True.intro⟩, step317063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223679 : Forces 13 101 12 [1,8,5,10,0,7,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223680 : Forces 13 101 12 [1,8,5,10,0,7,0,0,3,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step145095 : Forces 13 101 11 [1,8,5,10,0,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223677⟩, True.intro⟩, step223678⟩, step223679⟩, True.intro⟩, step223680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223681 : Forces 13 101 12 [1,8,5,0,10,7,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223682 : Forces 13 101 12 [1,8,5,11,10,7,0,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0xc98a4954c939839ca)] ?_
  decide +kernel

theorem step317064 : Forces 13 101 13 [1,8,5,0,10,7,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317065 : Forces 13 101 13 [1,8,5,12,10,7,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step447999 : Forces 13 101 17 [1,8,5,0,10,7,11,12,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448000 : Forces 13 101 17 [1,8,5,16,10,7,11,12,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step448001 : Forces 13 101 17 [1,8,5,0,10,7,11,12,3,16,4,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step440795 : Forces 13 101 16 [1,8,5,0,10,7,11,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step447999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423487 : Forces 13 101 15 [1,8,5,0,10,7,11,12,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440795
  decide +kernel

theorem step386475 : Forces 13 101 14 [1,8,5,0,10,7,11,12,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step423487
  decide +kernel

theorem step317066 : Forces 13 101 13 [1,8,5,0,10,7,11,12,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step386475
  decide +kernel

theorem step317067 : Forces 13 101 13 [1,8,5,0,10,7,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223683 : Forces 13 101 12 [1,8,5,0,10,7,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317066⟩, True.intro⟩, step317067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223684 : Forces 13 101 12 [1,8,5,0,10,7,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223685 : Forces 13 101 12 [1,8,5,0,10,7,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step145096 : Forces 13 101 11 [1,8,5,0,10,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223682⟩, True.intro⟩, True.intro⟩, step223683⟩, step223684⟩, True.intro⟩, step223685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223686 : Forces 13 101 12 [1,8,5,0,0,7,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step317068 : Forces 13 101 13 [1,8,5,11,0,7,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317069 : Forces 13 101 13 [1,8,5,11,12,7,10,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317070 : Forces 13 101 13 [1,8,5,11,0,7,10,12,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step317071 : Forces 13 101 13 [1,8,5,11,0,7,10,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step223687 : Forces 13 101 12 [1,8,5,11,0,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317069⟩, True.intro⟩, True.intro⟩, step317070⟩, True.intro⟩, step317071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317072 : Forces 13 101 13 [1,8,5,0,11,7,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317073 : Forces 13 101 13 [1,8,5,12,11,7,10,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step448002 : Forces 13 101 17 [1,8,5,0,11,7,10,12,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448003 : Forces 13 101 17 [1,8,5,16,11,7,10,12,3,0,4,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step448004 : Forces 13 101 17 [1,8,5,0,11,7,10,12,3,16,4,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step440796 : Forces 13 101 16 [1,8,5,0,11,7,10,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step448002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423488 : Forces 13 101 15 [1,8,5,0,11,7,10,12,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440796
  decide +kernel

theorem step386476 : Forces 13 101 14 [1,8,5,0,11,7,10,12,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step423488
  decide +kernel

theorem step317074 : Forces 13 101 13 [1,8,5,0,11,7,10,12,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step386476
  decide +kernel

theorem step317075 : Forces 13 101 13 [1,8,5,0,11,7,10,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step223688 : Forces 13 101 12 [1,8,5,0,11,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317074⟩, True.intro⟩, step317075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223689 : Forces 13 101 12 [1,8,5,0,0,7,10,11,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223690 : Forces 13 101 12 [1,8,5,0,0,7,10,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step145097 : Forces 13 101 11 [1,8,5,0,0,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223687⟩, step223688⟩, True.intro⟩, True.intro⟩, step223689⟩, True.intro⟩, step223690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145098 : Forces 13 101 11 [1,8,5,0,0,7,0,10,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step145099 : Forces 13 101 11 [1,8,5,0,0,7,0,0,3,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step84137 : Forces 13 101 10 [1,8,5,0,0,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145095⟩, step145096⟩, True.intro⟩, step145097⟩, step145098⟩, True.intro⟩, step145099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40548 : Forces 13 101 9 [1,8,5,0,0,7,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84137
  decide +kernel

theorem step40549 : Forces 13 101 9 [1,0,5,8,0,7,0,0,3,0,4,2] [] Required := by
  refine priced 10003 [(476,p 0x32629265324e61e314818a3162882),(953,p 0x3262924d324e61e314814a3122082)] ?_
  decide +kernel

theorem step84138 : Forces 13 101 10 [1,0,5,0,8,7,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step84139 : Forces 13 101 10 [1,9,5,0,8,7,0,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84140 : Forces 13 101 10 [1,0,5,9,8,7,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step145100 : Forces 13 101 11 [1,0,5,0,8,7,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145101 : Forces 13 101 11 [1,10,5,0,8,7,9,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step145102 : Forces 13 101 11 [1,0,5,10,8,7,9,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step145103 : Forces 13 101 11 [1,0,5,0,8,7,9,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145104 : Forces 13 101 11 [1,0,5,0,8,7,9,0,3,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step84141 : Forces 13 101 10 [1,0,5,0,8,7,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145101⟩, True.intro⟩, step145102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145103⟩, True.intro⟩, step145104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84142 : Forces 13 101 10 [1,0,5,0,8,7,0,9,3,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41324e612728d1883162882),(1,p 0x19314918a41324e612728d1883122082)] ?_
  decide +kernel

theorem step84143 : Forces 13 101 10 [1,0,5,0,8,7,0,0,3,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step40550 : Forces 13 101 9 [1,0,5,0,8,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84139⟩, True.intro⟩, step84140⟩, True.intro⟩, True.intro⟩, step84141⟩, step84142⟩, True.intro⟩, step84143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84144 : Forces 13 101 10 [1,0,5,0,0,7,8,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step84145 : Forces 13 101 10 [1,9,5,0,0,7,8,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step84146 : Forces 13 101 10 [1,0,5,9,0,7,8,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step145105 : Forces 13 101 11 [1,0,5,0,9,7,8,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145106 : Forces 13 101 11 [1,10,5,0,9,7,8,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145107 : Forces 13 101 11 [1,0,5,10,9,7,8,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step145108 : Forces 13 101 11 [1,0,5,0,9,7,8,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145109 : Forces 13 101 11 [1,0,5,0,9,7,8,0,3,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step84147 : Forces 13 101 10 [1,0,5,0,9,7,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145106⟩, True.intro⟩, step145107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145108⟩, True.intro⟩, step145109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145110 : Forces 13 101 11 [1,0,5,0,0,7,8,9,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step145111 : Forces 13 101 11 [1,10,5,0,0,7,8,9,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145112 : Forces 13 101 11 [1,0,5,10,0,7,8,9,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step145113 : Forces 13 101 11 [1,0,5,0,10,7,8,9,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145114 : Forces 13 101 11 [1,0,5,0,0,7,8,9,3,10,4,2] [] Required := by
  refine collision 6 8 8 11 17 ?_
  decide +kernel

theorem step84148 : Forces 13 101 10 [1,0,5,0,0,7,8,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step145110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145111⟩, True.intro⟩, step145112⟩, step145113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84149 : Forces 13 101 10 [1,0,5,0,0,7,8,0,3,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step40551 : Forces 13 101 9 [1,0,5,0,0,7,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84145⟩, True.intro⟩, step84146⟩, step84147⟩, True.intro⟩, True.intro⟩, step84148⟩, True.intro⟩, step84149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84150 : Forces 13 101 10 [1,0,5,0,0,7,0,8,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step317076 : Forces 13 101 13 [1,9,5,0,0,7,0,8,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step317077 : Forces 13 101 13 [1,9,5,12,0,7,0,8,3,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520992731118a40c51852882942),(741,p 0x32629231482649cc3462902946),(2593,p 0x739c294a)] ?_
  decide +kernel

theorem step386477 : Forces 13 101 14 [1,9,5,0,12,7,0,8,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386478 : Forces 13 101 14 [1,9,5,13,12,7,0,8,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step448005 : Forces 13 101 17 [1,9,5,0,12,7,13,8,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448006 : Forces 13 101 17 [1,9,5,16,12,7,13,8,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step448007 : Forces 13 101 17 [1,9,5,0,12,7,13,8,3,16,4,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step440797 : Forces 13 101 16 [1,9,5,0,12,7,13,8,3,0,4,2] [] Required := by
  refine splitGap ?_ step448005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423489 : Forces 13 101 15 [1,9,5,0,12,7,13,8,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step440797
  decide +kernel

theorem step386479 : Forces 13 101 14 [1,9,5,0,12,7,13,8,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step423489
  decide +kernel

theorem step386480 : Forces 13 101 14 [1,9,5,0,12,7,0,8,3,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step317078 : Forces 13 101 13 [1,9,5,0,12,7,0,8,3,0,4,2] [] Required := by
  refine splitGap ?_ step386477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386478⟩, True.intro⟩, True.intro⟩, step386479⟩, True.intro⟩, True.intro⟩, step386480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317079 : Forces 13 101 13 [1,9,5,0,0,7,12,8,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step317080 : Forces 13 101 13 [1,9,5,0,0,7,0,8,3,12,4,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step223691 : Forces 13 101 12 [1,9,5,0,0,7,0,8,3,0,4,2] [] Required := by
  refine splitGap ?_ step317076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317077⟩, step317078⟩, True.intro⟩, step317079⟩, True.intro⟩, True.intro⟩, step317080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145115 : Forces 13 101 11 [1,9,5,0,0,7,0,8,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step223691
  decide +kernel

theorem step84151 : Forces 13 101 10 [1,9,5,0,0,7,0,8,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145115
  decide +kernel

theorem step84152 : Forces 13 101 10 [1,0,5,9,0,7,0,8,3,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e622394818a3162882),(555,p 0x19314918a41324e61e314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step84153 : Forces 13 101 10 [1,0,5,0,9,7,0,8,3,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41324e612728d1883162882),(1,p 0x19314918a41324e612728d1883122082)] ?_
  decide +kernel

theorem step145116 : Forces 13 101 11 [1,0,5,0,0,7,9,8,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step145117 : Forces 13 101 11 [1,10,5,0,0,7,9,8,3,0,4,2] [] Required := by
  refine collision 0 2 7 9 11 ?_
  decide +kernel

theorem step145118 : Forces 13 101 11 [1,0,5,10,0,7,9,8,3,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step145119 : Forces 13 101 11 [1,0,5,0,10,7,9,8,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145120 : Forces 13 101 11 [1,0,5,0,0,7,9,8,3,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step84154 : Forces 13 101 10 [1,0,5,0,0,7,9,8,3,0,4,2] [] Required := by
  refine splitGap ?_ step145116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145117⟩, True.intro⟩, step145118⟩, step145119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84155 : Forces 13 101 10 [1,0,5,0,0,7,0,8,3,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step40552 : Forces 13 101 9 [1,0,5,0,0,7,0,8,3,0,4,2] [] Required := by
  refine splitGap ?_ step84150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84151⟩, True.intro⟩, step84152⟩, step84153⟩, True.intro⟩, step84154⟩, True.intro⟩, True.intro⟩, step84155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40553 : Forces 13 101 9 [1,0,5,0,0,7,0,0,3,8,4,2] [] Required := by
  refine priced 10003 [(455,p 0xcaa49cc3cd1883122082),(795,p 0xaa239cc3cd14830e1882),(227,p 0xa9e39cc34910830e1882),(796,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step18326 : Forces 13 101 8 [1,0,5,0,0,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40548⟩, True.intro⟩, step40549⟩, step40550⟩, True.intro⟩, step40551⟩, step40552⟩, True.intro⟩, step40553⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
