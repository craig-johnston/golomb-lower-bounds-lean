import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31531 : Forces 13 101 9 [1,0,6,0,0,7,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step122305 : Forces 13 101 11 [1,8,6,0,0,7,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step195518 : Forces 13 101 12 [1,8,6,10,0,7,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step195519 : Forces 13 101 12 [1,8,6,10,11,7,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0xc98a4974c939839ca),(715,p 0xc98a4934c839839ca),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step284476 : Forces 13 101 13 [1,8,6,10,0,7,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step284477 : Forces 13 101 13 [1,8,6,10,12,7,11,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step284478 : Forces 13 101 13 [1,8,6,10,0,7,11,12,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step284479 : Forces 13 101 13 [1,8,6,10,0,7,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195520 : Forces 13 101 12 [1,8,6,10,0,7,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284477⟩, True.intro⟩, True.intro⟩, step284478⟩, True.intro⟩, step284479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195521 : Forces 13 101 12 [1,8,6,10,0,7,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195522 : Forces 13 101 12 [1,8,6,10,0,7,0,0,4,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step122306 : Forces 13 101 11 [1,8,6,10,0,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195519⟩, True.intro⟩, step195520⟩, step195521⟩, True.intro⟩, step195522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195523 : Forces 13 101 12 [1,8,6,0,10,7,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step195524 : Forces 13 101 12 [1,8,6,11,10,7,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step284480 : Forces 13 101 13 [1,8,6,0,10,7,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284481 : Forces 13 101 13 [1,8,6,12,10,7,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step366371 : Forces 13 101 14 [1,8,6,0,10,7,11,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366372 : Forces 13 101 14 [1,8,6,13,10,7,11,12,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step366373 : Forces 13 101 14 [1,8,6,0,10,7,11,12,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284482 : Forces 13 101 13 [1,8,6,0,10,7,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284483 : Forces 13 101 13 [1,8,6,0,10,7,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195525 : Forces 13 101 12 [1,8,6,0,10,7,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284482⟩, True.intro⟩, step284483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195526 : Forces 13 101 12 [1,8,6,0,10,7,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195527 : Forces 13 101 12 [1,8,6,0,10,7,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step122307 : Forces 13 101 11 [1,8,6,0,10,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195524⟩, True.intro⟩, True.intro⟩, step195525⟩, step195526⟩, True.intro⟩, step195527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195528 : Forces 13 101 12 [1,8,6,0,0,7,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step195529 : Forces 13 101 12 [1,8,6,11,0,7,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step284484 : Forces 13 101 13 [1,8,6,0,11,7,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284485 : Forces 13 101 13 [1,8,6,12,11,7,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step366374 : Forces 13 101 14 [1,8,6,0,11,7,10,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366375 : Forces 13 101 14 [1,8,6,13,11,7,10,12,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step366376 : Forces 13 101 14 [1,8,6,0,11,7,10,12,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284486 : Forces 13 101 13 [1,8,6,0,11,7,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284487 : Forces 13 101 13 [1,8,6,0,11,7,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195530 : Forces 13 101 12 [1,8,6,0,11,7,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284486⟩, True.intro⟩, step284487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195531 : Forces 13 101 12 [1,8,6,0,0,7,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195532 : Forces 13 101 12 [1,8,6,0,0,7,10,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122308 : Forces 13 101 11 [1,8,6,0,0,7,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195529⟩, step195530⟩, True.intro⟩, True.intro⟩, step195531⟩, True.intro⟩, step195532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122309 : Forces 13 101 11 [1,8,6,0,0,7,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step122310 : Forces 13 101 11 [1,8,6,0,0,7,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66777 : Forces 13 101 10 [1,8,6,0,0,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122306⟩, step122307⟩, True.intro⟩, step122308⟩, step122309⟩, True.intro⟩, step122310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31532 : Forces 13 101 9 [1,8,6,0,0,7,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66777
  decide +kernel

theorem step31533 : Forces 13 101 9 [1,0,6,8,0,7,0,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925d324e61e314818a3122082),(715,p 0x3262924d324e61e314818a3122082)] ?_
  decide +kernel

theorem step66778 : Forces 13 101 10 [1,0,6,0,8,7,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step66779 : Forces 13 101 10 [1,9,6,0,8,7,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step66780 : Forces 13 101 10 [1,0,6,9,8,7,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step122311 : Forces 13 101 11 [1,0,6,0,8,7,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122312 : Forces 13 101 11 [1,10,6,0,8,7,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step122313 : Forces 13 101 11 [1,0,6,10,8,7,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step122314 : Forces 13 101 11 [1,0,6,0,8,7,9,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122315 : Forces 13 101 11 [1,0,6,0,8,7,9,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66781 : Forces 13 101 10 [1,0,6,0,8,7,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122312⟩, True.intro⟩, step122313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122314⟩, True.intro⟩, step122315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66782 : Forces 13 101 10 [1,0,6,0,8,7,0,9,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step66783 : Forces 13 101 10 [1,0,6,0,8,7,0,0,4,9,2,3] [] Required := by
  refine collision 4 6 8 11 15 ?_
  decide +kernel

theorem step31534 : Forces 13 101 9 [1,0,6,0,8,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66779⟩, True.intro⟩, step66780⟩, True.intro⟩, True.intro⟩, step66781⟩, step66782⟩, True.intro⟩, step66783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66784 : Forces 13 101 10 [1,0,6,0,0,7,8,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step66785 : Forces 13 101 10 [1,9,6,0,0,7,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step66786 : Forces 13 101 10 [1,0,6,9,0,7,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step122316 : Forces 13 101 11 [1,0,6,0,9,7,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122317 : Forces 13 101 11 [1,10,6,0,9,7,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step122318 : Forces 13 101 11 [1,0,6,10,9,7,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step122319 : Forces 13 101 11 [1,0,6,0,9,7,8,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122320 : Forces 13 101 11 [1,0,6,0,9,7,8,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66787 : Forces 13 101 10 [1,0,6,0,9,7,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122317⟩, True.intro⟩, step122318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122319⟩, True.intro⟩, step122320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122321 : Forces 13 101 11 [1,0,6,0,0,7,8,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step122322 : Forces 13 101 11 [1,10,6,0,0,7,8,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step122323 : Forces 13 101 11 [1,0,6,10,0,7,8,9,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step122324 : Forces 13 101 11 [1,0,6,0,10,7,8,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step122325 : Forces 13 101 11 [1,0,6,0,0,7,8,9,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66788 : Forces 13 101 10 [1,0,6,0,0,7,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122322⟩, True.intro⟩, step122323⟩, step122324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66789 : Forces 13 101 10 [1,0,6,0,0,7,8,0,4,9,2,3] [] Required := by
  refine collision 5 7 8 11 15 ?_
  decide +kernel

theorem step31535 : Forces 13 101 9 [1,0,6,0,0,7,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66785⟩, True.intro⟩, step66786⟩, step66787⟩, True.intro⟩, True.intro⟩, step66788⟩, True.intro⟩, step66789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66790 : Forces 13 101 10 [1,0,6,0,0,7,0,8,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step195533 : Forces 13 101 12 [1,9,6,0,0,7,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step366377 : Forces 13 101 14 [1,9,6,11,0,7,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step366378 : Forces 13 101 14 [1,9,6,11,13,7,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step412849 : Forces 13 101 15 [1,9,6,11,0,7,13,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412850 : Forces 13 101 15 [1,9,6,11,14,7,13,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step412851 : Forces 13 101 15 [1,9,6,11,0,7,13,8,4,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step366379 : Forces 13 101 14 [1,9,6,11,0,7,13,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366380 : Forces 13 101 14 [1,9,6,11,0,7,0,8,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284488 : Forces 13 101 13 [1,9,6,11,0,7,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366378⟩, True.intro⟩, step366379⟩, True.intro⟩, True.intro⟩, step366380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195534 : Forces 13 101 12 [1,9,6,11,0,7,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284488
  decide +kernel

theorem step366381 : Forces 13 101 14 [1,9,6,0,11,7,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step366382 : Forces 13 101 14 [1,9,6,13,11,7,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step412852 : Forces 13 101 15 [1,9,6,0,11,7,13,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412853 : Forces 13 101 15 [1,9,6,14,11,7,13,8,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step412854 : Forces 13 101 15 [1,9,6,0,11,7,13,8,4,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step366383 : Forces 13 101 14 [1,9,6,0,11,7,13,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366384 : Forces 13 101 14 [1,9,6,0,11,7,0,8,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284489 : Forces 13 101 13 [1,9,6,0,11,7,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366382⟩, True.intro⟩, True.intro⟩, step366383⟩, True.intro⟩, True.intro⟩, step366384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195535 : Forces 13 101 12 [1,9,6,0,11,7,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284489
  decide +kernel

theorem step366385 : Forces 13 101 14 [1,9,6,0,0,7,11,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step366386 : Forces 13 101 14 [1,9,6,13,0,7,11,8,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step412855 : Forces 13 101 15 [1,9,6,0,13,7,11,8,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412856 : Forces 13 101 15 [1,9,6,14,13,7,11,8,4,0,2,3] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step412857 : Forces 13 101 15 [1,9,6,0,13,7,11,8,4,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step366387 : Forces 13 101 14 [1,9,6,0,13,7,11,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step412855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366388 : Forces 13 101 14 [1,9,6,0,0,7,11,8,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284490 : Forces 13 101 13 [1,9,6,0,0,7,11,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366386⟩, step366387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195536 : Forces 13 101 12 [1,9,6,0,0,7,11,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step284490
  decide +kernel

theorem step195537 : Forces 13 101 12 [1,9,6,0,0,7,0,8,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122326 : Forces 13 101 11 [1,9,6,0,0,7,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195534⟩, step195535⟩, True.intro⟩, step195536⟩, True.intro⟩, True.intro⟩, step195537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66791 : Forces 13 101 10 [1,9,6,0,0,7,0,8,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122326
  decide +kernel

theorem step66792 : Forces 13 101 10 [1,0,6,9,0,7,0,8,4,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314918a41324e622314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66793 : Forces 13 101 10 [1,0,6,0,9,7,0,8,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step122327 : Forces 13 101 11 [1,0,6,0,0,7,9,8,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step122328 : Forces 13 101 11 [1,10,6,0,0,7,9,8,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step122329 : Forces 13 101 11 [1,0,6,10,0,7,9,8,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step122330 : Forces 13 101 11 [1,0,6,0,10,7,9,8,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step122331 : Forces 13 101 11 [1,0,6,0,0,7,9,8,4,10,2,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step66794 : Forces 13 101 10 [1,0,6,0,0,7,9,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step122327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122328⟩, True.intro⟩, step122329⟩, step122330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66795 : Forces 13 101 10 [1,0,6,0,0,7,0,8,4,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step31536 : Forces 13 101 9 [1,0,6,0,0,7,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step66790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66791⟩, True.intro⟩, step66792⟩, step66793⟩, True.intro⟩, step66794⟩, True.intro⟩, True.intro⟩, step66795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31537 : Forces 13 101 9 [1,0,6,0,0,7,0,0,4,8,2,3] [] Required := by
  refine priced 10000 [(102,p 0xcae49cc44f1c83122082),(306,p 0xca641cc3cd1883122082),(408,p 0x9a641cc3cd1483122082),(102,p 0x9a641cc3cd1083122082),(102,p 0x9a241cc3cd10830e1882),(307,p 0x9a241cc34d10830e1882),(714,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step14263 : Forces 13 101 8 [1,0,6,0,0,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31532⟩, True.intro⟩, step31533⟩, step31534⟩, True.intro⟩, step31535⟩, step31536⟩, True.intro⟩, step31537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31538 : Forces 13 101 9 [1,0,6,0,0,0,7,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step122332 : Forces 13 101 11 [1,8,6,0,0,0,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step195538 : Forces 13 101 12 [1,8,6,10,0,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step284491 : Forces 13 101 13 [1,8,6,10,11,0,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284492 : Forces 13 101 13 [1,8,6,10,11,12,7,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step284493 : Forces 13 101 13 [1,8,6,10,11,0,7,12,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step284494 : Forces 13 101 13 [1,8,6,10,11,0,7,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195539 : Forces 13 101 12 [1,8,6,10,11,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284492⟩, True.intro⟩, step284493⟩, True.intro⟩, step284494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284495 : Forces 13 101 13 [1,8,6,10,0,11,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step366389 : Forces 13 101 14 [1,8,6,10,12,11,7,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366390 : Forces 13 101 14 [1,8,6,10,12,11,7,13,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step366391 : Forces 13 101 14 [1,8,6,10,12,11,7,0,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284496 : Forces 13 101 13 [1,8,6,10,12,11,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366390⟩, True.intro⟩, step366391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284497 : Forces 13 101 13 [1,8,6,10,0,11,7,12,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step284498 : Forces 13 101 13 [1,8,6,10,0,11,7,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195540 : Forces 13 101 12 [1,8,6,10,0,11,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284496⟩, True.intro⟩, True.intro⟩, step284497⟩, True.intro⟩, step284498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195541 : Forces 13 101 12 [1,8,6,10,0,0,7,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195542 : Forces 13 101 12 [1,8,6,10,0,0,7,0,4,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step122333 : Forces 13 101 11 [1,8,6,10,0,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195539⟩, step195540⟩, True.intro⟩, step195541⟩, True.intro⟩, step195542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195543 : Forces 13 101 12 [1,8,6,0,10,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step284499 : Forces 13 101 13 [1,8,6,11,10,0,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step366392 : Forces 13 101 14 [1,8,6,11,10,12,7,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366393 : Forces 13 101 14 [1,8,6,11,10,12,7,13,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step366394 : Forces 13 101 14 [1,8,6,11,10,12,7,0,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step284500 : Forces 13 101 13 [1,8,6,11,10,12,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366393⟩, True.intro⟩, step366394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366395 : Forces 13 101 14 [1,8,6,11,10,0,7,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step366396 : Forces 13 101 14 [1,8,6,11,10,13,7,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step366397 : Forces 13 101 14 [1,8,6,11,10,0,7,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step284501 : Forces 13 101 13 [1,8,6,11,10,0,7,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284502 : Forces 13 101 13 [1,8,6,11,10,0,7,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195544 : Forces 13 101 12 [1,8,6,11,10,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284500⟩, True.intro⟩, step284501⟩, True.intro⟩, step284502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284503 : Forces 13 101 13 [1,8,6,0,10,11,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284504 : Forces 13 101 13 [1,8,6,12,10,11,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step366398 : Forces 13 101 14 [1,8,6,0,10,11,7,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366399 : Forces 13 101 14 [1,8,6,13,10,11,7,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step366400 : Forces 13 101 14 [1,8,6,0,10,11,7,12,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284505 : Forces 13 101 13 [1,8,6,0,10,11,7,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284506 : Forces 13 101 13 [1,8,6,0,10,11,7,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195545 : Forces 13 101 12 [1,8,6,0,10,11,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284505⟩, True.intro⟩, step284506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195546 : Forces 13 101 12 [1,8,6,0,10,0,7,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195547 : Forces 13 101 12 [1,8,6,0,10,0,7,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122334 : Forces 13 101 11 [1,8,6,0,10,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195544⟩, True.intro⟩, step195545⟩, True.intro⟩, step195546⟩, True.intro⟩, step195547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195548 : Forces 13 101 12 [1,8,6,0,0,10,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step195549 : Forces 13 101 12 [1,8,6,11,0,10,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step284507 : Forces 13 101 13 [1,8,6,0,11,10,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step366401 : Forces 13 101 14 [1,8,6,12,11,10,7,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366402 : Forces 13 101 14 [1,8,6,12,11,10,7,13,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step366403 : Forces 13 101 14 [1,8,6,12,11,10,7,0,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step284508 : Forces 13 101 13 [1,8,6,12,11,10,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366402⟩, True.intro⟩, step366403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366404 : Forces 13 101 14 [1,8,6,0,11,10,7,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366405 : Forces 13 101 14 [1,8,6,13,11,10,7,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step366406 : Forces 13 101 14 [1,8,6,0,11,10,7,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step284509 : Forces 13 101 13 [1,8,6,0,11,10,7,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284510 : Forces 13 101 13 [1,8,6,0,11,10,7,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195550 : Forces 13 101 12 [1,8,6,0,11,10,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284509⟩, True.intro⟩, step284510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195551 : Forces 13 101 12 [1,8,6,0,0,10,7,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195552 : Forces 13 101 12 [1,8,6,0,0,10,7,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122335 : Forces 13 101 11 [1,8,6,0,0,10,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195549⟩, step195550⟩, True.intro⟩, True.intro⟩, step195551⟩, True.intro⟩, step195552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122336 : Forces 13 101 11 [1,8,6,0,0,0,7,10,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step122337 : Forces 13 101 11 [1,8,6,0,0,0,7,0,4,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66796 : Forces 13 101 10 [1,8,6,0,0,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122333⟩, step122334⟩, step122335⟩, True.intro⟩, step122336⟩, True.intro⟩, step122337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31539 : Forces 13 101 9 [1,8,6,0,0,0,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66796
  decide +kernel

theorem step66797 : Forces 13 101 10 [1,0,6,8,0,0,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step66798 : Forces 13 101 10 [1,9,6,8,0,0,7,0,4,0,2,3] [] Required := by
  refine priced 10000 [(339,p 0x1931492a4a0e4cf18a40a51852882942),(847,p 0x64c52499283933c62902946),(509,p 0x64b524992838f3452902946),(169,p 0x1321071a294a)] ?_
  decide +kernel

theorem step66799 : Forces 13 101 10 [1,0,6,8,9,0,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66800 : Forces 13 101 10 [1,0,6,8,0,9,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step66801 : Forces 13 101 10 [1,0,6,8,0,0,7,9,4,0,2,3] [] Required := by
  refine priced 10002 [(556,p 0x19314918a40b51c9a2394818a3162882),(555,p 0xc98a48a52099e314814a3122082),(556,p 0xd14a50e1882)] ?_
  decide +kernel

theorem step66802 : Forces 13 101 10 [1,0,6,8,0,0,7,0,4,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31540 : Forces 13 101 9 [1,0,6,8,0,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66798⟩, True.intro⟩, True.intro⟩, step66799⟩, step66800⟩, True.intro⟩, step66801⟩, True.intro⟩, step66802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66803 : Forces 13 101 10 [1,0,6,0,8,0,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step195553 : Forces 13 101 12 [1,9,6,0,8,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step284511 : Forces 13 101 13 [1,9,6,11,8,0,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284512 : Forces 13 101 13 [1,9,6,11,8,12,7,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step284513 : Forces 13 101 13 [1,9,6,11,8,0,7,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284514 : Forces 13 101 13 [1,9,6,11,8,0,7,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195554 : Forces 13 101 12 [1,9,6,11,8,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284512⟩, True.intro⟩, step284513⟩, True.intro⟩, step284514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284515 : Forces 13 101 13 [1,9,6,0,8,11,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284516 : Forces 13 101 13 [1,9,6,12,8,11,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step284517 : Forces 13 101 13 [1,9,6,0,8,11,7,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284518 : Forces 13 101 13 [1,9,6,0,8,11,7,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step195555 : Forces 13 101 12 [1,9,6,0,8,11,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284517⟩, True.intro⟩, step284518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195556 : Forces 13 101 12 [1,9,6,0,8,0,7,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195557 : Forces 13 101 12 [1,9,6,0,8,0,7,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122338 : Forces 13 101 11 [1,9,6,0,8,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195554⟩, True.intro⟩, step195555⟩, True.intro⟩, step195556⟩, True.intro⟩, step195557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66804 : Forces 13 101 10 [1,9,6,0,8,0,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122338
  decide +kernel

theorem step66805 : Forces 13 101 10 [1,0,6,9,8,0,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step122339 : Forces 13 101 11 [1,0,6,0,8,9,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122340 : Forces 13 101 11 [1,10,6,0,8,9,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step122341 : Forces 13 101 11 [1,0,6,10,8,9,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step122342 : Forces 13 101 11 [1,0,6,0,8,9,7,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step122343 : Forces 13 101 11 [1,0,6,0,8,9,7,0,4,10,2,3] [] Required := by
  refine collision 5 7 8 11 16 ?_
  decide +kernel

theorem step66806 : Forces 13 101 10 [1,0,6,0,8,9,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122340⟩, True.intro⟩, step122341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122342⟩, True.intro⟩, step122343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66807 : Forces 13 101 10 [1,0,6,0,8,0,7,9,4,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66808 : Forces 13 101 10 [1,0,6,0,8,0,7,0,4,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31541 : Forces 13 101 9 [1,0,6,0,8,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66804⟩, True.intro⟩, step66805⟩, True.intro⟩, step66806⟩, True.intro⟩, step66807⟩, True.intro⟩, step66808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66809 : Forces 13 101 10 [1,0,6,0,0,8,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step66810 : Forces 13 101 10 [1,9,6,0,0,8,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step66811 : Forces 13 101 10 [1,0,6,9,0,8,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step122344 : Forces 13 101 11 [1,0,6,0,9,8,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122345 : Forces 13 101 11 [1,10,6,0,9,8,7,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step122346 : Forces 13 101 11 [1,0,6,10,9,8,7,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122347 : Forces 13 101 11 [1,0,6,0,9,8,7,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step122348 : Forces 13 101 11 [1,0,6,0,9,8,7,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66812 : Forces 13 101 10 [1,0,6,0,9,8,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122345⟩, True.intro⟩, step122346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122347⟩, True.intro⟩, step122348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122349 : Forces 13 101 11 [1,0,6,0,0,8,7,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step122350 : Forces 13 101 11 [1,10,6,0,0,8,7,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122351 : Forces 13 101 11 [1,0,6,10,0,8,7,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step122352 : Forces 13 101 11 [1,0,6,0,10,8,7,9,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122353 : Forces 13 101 11 [1,0,6,0,0,8,7,9,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66813 : Forces 13 101 10 [1,0,6,0,0,8,7,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122350⟩, True.intro⟩, step122351⟩, step122352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66814 : Forces 13 101 10 [1,0,6,0,0,8,7,0,4,9,2,3] [] Required := by
  refine collision 5 7 8 11 15 ?_
  decide +kernel

theorem step31542 : Forces 13 101 9 [1,0,6,0,0,8,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66810⟩, True.intro⟩, step66811⟩, step66812⟩, True.intro⟩, True.intro⟩, step66813⟩, True.intro⟩, step66814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31543 : Forces 13 101 9 [1,0,6,0,0,0,7,8,4,0,2,3] [] Required := by
  refine priced 10002 [(658,p 0x326292314818a3934cf1883162882),(263,p 0x19314916a4133cb1483122082),(395,p 0xf2c910830e1882),(395,p 0x34b10840e1882)] ?_
  decide +kernel

theorem step31544 : Forces 13 101 9 [1,0,6,0,0,0,7,0,4,8,2,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step14264 : Forces 13 101 8 [1,0,6,0,0,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31539⟩, True.intro⟩, step31540⟩, step31541⟩, step31542⟩, True.intro⟩, step31543⟩, True.intro⟩, step31544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31545 : Forces 13 101 9 [1,0,6,0,0,0,0,7,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step31546 : Forces 13 101 9 [1,8,6,0,0,0,0,7,4,0,2,3] [] Required := by
  refine priced 10001 [(270,p 0x32629231482a9a268c41852082902),(271,p 0x3262923148269a268a41852082902),(540,p 0x32629231482699e58a41842082102),(1622,p 0x1e6962108),(540,p 0x1a294a)] ?_
  decide +kernel

theorem step31547 : Forces 13 101 9 [1,0,6,8,0,0,0,7,4,0,2,3] [] Required := by
  refine priced 10000 [(83,p 0x32629231482e9a2394818a3162882),(750,p 0x3262923148269a2314818a3162882),(292,p 0x3262922d482699a314814a3122082),(125,p 0x44d14a50e1882),(542,p 0x1118c60a1082)] ?_
  decide +kernel

theorem step31548 : Forces 13 101 9 [1,0,6,0,8,0,0,7,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826990628d1883162882),(1,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step31549 : Forces 13 101 9 [1,0,6,0,0,8,0,7,4,0,2,3] [] Required := by
  refine priced 10000 [(185,p 0x32629231482649cc44d1883162882),(556,p 0x32629231482649cc44d1883122082),(370,p 0x32629231482649cc3cd1483122082),(1111,p 0xe738b10840a1082),(371,p 0x39ce14a50a1082)] ?_
  decide +kernel

theorem step31550 : Forces 13 101 9 [1,0,6,0,0,0,8,7,4,0,2,3] [] Required := by
  refine priced 10002 [(658,p 0x326292314818a3934cf1883162882),(263,p 0x19314916a4133cb1483122082),(395,p 0xf2c910830e1882),(395,p 0x34b10840e1882)] ?_
  decide +kernel

theorem step31551 : Forces 13 101 9 [1,0,6,0,0,0,0,7,4,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step14265 : Forces 13 101 8 [1,0,6,0,0,0,0,7,4,0,2,3] [] Required := by
  refine splitGap ?_ step31545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31546⟩, True.intro⟩, step31547⟩, step31548⟩, step31549⟩, step31550⟩, True.intro⟩, True.intro⟩, step31551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14266 : Forces 13 101 8 [1,0,6,0,0,0,0,0,4,7,2,3] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step14267 : Forces 13 101 8 [1,0,0,6,0,0,0,0,4,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

end Pure13L101
