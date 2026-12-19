import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30976 : Forces 13 101 9 [1,0,0,0,6,4,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step192031 : Forces 13 101 12 [1,8,0,0,6,4,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step280110 : Forces 13 101 13 [1,8,11,0,6,4,0,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step280111 : Forces 13 101 13 [1,8,11,12,6,4,0,0,7,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step363767 : Forces 13 101 14 [1,8,11,0,6,4,12,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step363768 : Forces 13 101 14 [1,8,11,13,6,4,12,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step363769 : Forces 13 101 14 [1,8,11,0,6,4,12,13,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363770 : Forces 13 101 14 [1,8,11,0,6,4,12,0,7,13,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step280112 : Forces 13 101 13 [1,8,11,0,6,4,12,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step363767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363769⟩, True.intro⟩, step363770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280113 : Forces 13 101 13 [1,8,11,0,6,4,0,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step280114 : Forces 13 101 13 [1,8,11,0,6,4,0,0,7,12,2,3] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step192032 : Forces 13 101 12 [1,8,11,0,6,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step280110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280111⟩, True.intro⟩, True.intro⟩, step280112⟩, step280113⟩, True.intro⟩, step280114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280115 : Forces 13 101 13 [1,8,0,11,6,4,0,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step280116 : Forces 13 101 13 [1,8,12,11,6,4,0,0,7,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step363771 : Forces 13 101 14 [1,8,0,11,6,4,12,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363772 : Forces 13 101 14 [1,8,13,11,6,4,12,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step411491 : Forces 13 101 15 [1,8,0,11,6,4,12,13,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411492 : Forces 13 101 15 [1,8,14,11,6,4,12,13,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step411493 : Forces 13 101 15 [1,8,0,11,6,4,12,13,7,14,2,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step363773 : Forces 13 101 14 [1,8,0,11,6,4,12,13,7,0,2,3] [] Required := by
  refine splitGap ?_ step411491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363774 : Forces 13 101 14 [1,8,0,11,6,4,12,0,7,13,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step280117 : Forces 13 101 13 [1,8,0,11,6,4,12,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step363771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363773⟩, True.intro⟩, step363774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363775 : Forces 13 101 14 [1,8,0,11,6,4,0,12,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363776 : Forces 13 101 14 [1,8,13,11,6,4,0,12,7,0,2,3] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step363777 : Forces 13 101 14 [1,8,0,11,6,4,13,12,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step363778 : Forces 13 101 14 [1,8,0,11,6,4,0,12,7,13,2,3] [] Required := by
  refine priced 4 [(1,p 0x44739839ca24318818c2)] ?_
  decide +kernel

theorem step280118 : Forces 13 101 13 [1,8,0,11,6,4,0,12,7,0,2,3] [] Required := by
  refine splitGap ?_ step363775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363777⟩, True.intro⟩, True.intro⟩, step363778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280119 : Forces 13 101 13 [1,8,0,11,6,4,0,0,7,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192033 : Forces 13 101 12 [1,8,0,11,6,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step280115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280117⟩, step280118⟩, True.intro⟩, step280119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280120 : Forces 13 101 13 [1,8,0,0,6,4,11,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step280121 : Forces 13 101 13 [1,8,12,0,6,4,11,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step363779 : Forces 13 101 14 [1,8,0,12,6,4,11,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363780 : Forces 13 101 14 [1,8,13,12,6,4,11,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step411494 : Forces 13 101 15 [1,8,0,12,6,4,11,13,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411495 : Forces 13 101 15 [1,8,14,12,6,4,11,13,7,0,2,3] [] Required := by
  refine collision 0 4 5 9 35 ?_
  decide +kernel

theorem step411496 : Forces 13 101 15 [1,8,0,12,6,4,11,13,7,14,2,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step363781 : Forces 13 101 14 [1,8,0,12,6,4,11,13,7,0,2,3] [] Required := by
  refine splitGap ?_ step411494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363782 : Forces 13 101 14 [1,8,0,12,6,4,11,0,7,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step280122 : Forces 13 101 13 [1,8,0,12,6,4,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step363779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363781⟩, True.intro⟩, step363782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363783 : Forces 13 101 14 [1,8,0,0,6,4,11,12,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363784 : Forces 13 101 14 [1,8,13,0,6,4,11,12,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step363785 : Forces 13 101 14 [1,8,0,13,6,4,11,12,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step363786 : Forces 13 101 14 [1,8,0,0,6,4,11,12,7,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step280123 : Forces 13 101 13 [1,8,0,0,6,4,11,12,7,0,2,3] [] Required := by
  refine splitGap ?_ step363783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363784⟩, step363785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280124 : Forces 13 101 13 [1,8,0,0,6,4,11,0,7,12,2,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step192034 : Forces 13 101 12 [1,8,0,0,6,4,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step280120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280121⟩, step280122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280123⟩, True.intro⟩, step280124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280125 : Forces 13 101 13 [1,8,0,0,6,4,0,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step363787 : Forces 13 101 14 [1,8,12,0,6,4,0,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363788 : Forces 13 101 14 [1,8,12,13,6,4,0,11,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step411497 : Forces 13 101 15 [1,8,12,0,6,4,13,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411498 : Forces 13 101 15 [1,8,12,14,6,4,13,11,7,0,2,3] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step411499 : Forces 13 101 15 [1,8,12,0,6,4,13,11,7,14,2,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step363789 : Forces 13 101 14 [1,8,12,0,6,4,13,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step411497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363790 : Forces 13 101 14 [1,8,12,0,6,4,0,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280126 : Forces 13 101 13 [1,8,12,0,6,4,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step363787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363788⟩, True.intro⟩, True.intro⟩, step363789⟩, True.intro⟩, True.intro⟩, step363790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280127 : Forces 13 101 13 [1,8,0,12,6,4,0,11,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step363791 : Forces 13 101 14 [1,8,0,0,6,4,12,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363792 : Forces 13 101 14 [1,8,13,0,6,4,12,11,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step363793 : Forces 13 101 14 [1,8,0,13,6,4,12,11,7,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step363794 : Forces 13 101 14 [1,8,0,0,6,4,12,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280128 : Forces 13 101 13 [1,8,0,0,6,4,12,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step363791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363792⟩, step363793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280129 : Forces 13 101 13 [1,8,0,0,6,4,0,11,7,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x111ce60e728d24318818c2),(1,p 0x111ce60e728d1c318818c2),(1,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step192035 : Forces 13 101 12 [1,8,0,0,6,4,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step280125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280126⟩, step280127⟩, True.intro⟩, True.intro⟩, step280128⟩, True.intro⟩, True.intro⟩, step280129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192036 : Forces 13 101 12 [1,8,0,0,6,4,0,0,7,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728d24318818c2)] ?_
  decide +kernel

theorem step120597 : Forces 13 101 11 [1,8,0,0,6,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step192031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192032⟩, step192033⟩, True.intro⟩, True.intro⟩, step192034⟩, step192035⟩, True.intro⟩, step192036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65607 : Forces 13 101 10 [1,8,0,0,6,4,0,0,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120597
  decide +kernel

theorem step30977 : Forces 13 101 9 [1,8,0,0,6,4,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65607
  decide +kernel

theorem step65608 : Forces 13 101 10 [1,0,8,0,6,4,0,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step65609 : Forces 13 101 10 [1,9,8,0,6,4,0,0,7,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65610 : Forces 13 101 10 [1,0,8,9,6,4,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step192037 : Forces 13 101 12 [1,0,8,0,6,4,9,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step192038 : Forces 13 101 12 [1,11,8,0,6,4,9,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step192039 : Forces 13 101 12 [1,0,8,11,6,4,9,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step192040 : Forces 13 101 12 [1,0,8,0,6,4,9,11,7,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0xc98a48c520628e314616a29320831e3882),(689,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step192041 : Forces 13 101 12 [1,0,8,0,6,4,9,0,7,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120598 : Forces 13 101 11 [1,0,8,0,6,4,9,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step192037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step192038⟩, True.intro⟩, step192039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192040⟩, True.intro⟩, step192041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65611 : Forces 13 101 10 [1,0,8,0,6,4,9,0,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120598
  decide +kernel

theorem step65612 : Forces 13 101 10 [1,0,8,0,6,4,0,9,7,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x19314918a41324e612728f1883162882),(278,p 0x19314918a41324e612728f1883122082),(555,p 0x19314918a41324e610728d1883122082),(1389,p 0xa1082)] ?_
  decide +kernel

theorem step65613 : Forces 13 101 10 [1,0,8,0,6,4,0,0,7,9,2,3] [] Required := by
  refine priced 9998 [(135,p 0x6592ce61272911c831a3082),(1216,p 0x4d11ce60e728d14830e1882),(946,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step30978 : Forces 13 101 9 [1,0,8,0,6,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65609⟩, True.intro⟩, step65610⟩, True.intro⟩, True.intro⟩, step65611⟩, step65612⟩, True.intro⟩, step65613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30979 : Forces 13 101 9 [1,0,0,8,6,4,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(864,p 0x32629265324e61072873906962882),(124,p 0x3262924d320e60e72873905922082),(247,p 0x1931492688e730739448a1082),(370,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step65614 : Forces 13 101 10 [1,0,0,0,6,4,8,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step65615 : Forces 13 101 10 [1,9,0,0,6,4,8,0,7,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65616 : Forces 13 101 10 [1,0,9,0,6,4,8,0,7,0,2,3] [] Required := by
  refine priced 9998 [(370,p 0x193149324a0e250612828f1c83162882),(371,p 0x193149264a0e210610828d14830e1882),(740,p 0xc98a493250710830d14830e1882),(1297,p 0xa1082)] ?_
  decide +kernel

theorem step65617 : Forces 13 101 10 [1,0,0,9,6,4,8,0,7,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65618 : Forces 13 101 10 [1,0,0,0,6,4,8,9,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step65619 : Forces 13 101 10 [1,0,0,0,6,4,8,0,7,9,2,3] [] Required := by
  refine collision 4 7 8 11 18 ?_
  decide +kernel

theorem step30980 : Forces 13 101 9 [1,0,0,0,6,4,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65615⟩, step65616⟩, step65617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65618⟩, True.intro⟩, step65619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30981 : Forces 13 101 9 [1,0,0,0,6,4,0,8,7,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x32629231482649cc24e51e6962882),(370,p 0x32629231482641cc20e51a58e1882),(741,p 0x38a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step30982 : Forces 13 101 9 [1,0,0,0,6,4,0,0,7,8,2,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step14126 : Forces 13 101 8 [1,0,0,0,6,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30977⟩, step30978⟩, step30979⟩, True.intro⟩, True.intro⟩, step30980⟩, step30981⟩, True.intro⟩, step30982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14127 : Forces 13 101 8 [1,0,0,0,6,4,0,0,0,7,2,3] [] Required := by
  refine priced 40 [(1,p 0x32ca641cc20e51e6962882),(3,p 0x32ba241cc20e51a58e1882),(2,p 0x2a8a239cc1ce51a48e1882),(6,p 0x4d11ce71238a1082)] ?_
  decide +kernel

theorem step14128 : Forces 13 101 8 [1,0,0,0,0,4,6,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92838941889e5962882),(1,p 0xcb2992838841879a4922082),(1,p 0x6534c841c69638e1882)] ?_
  decide +kernel

end Pure13L101
