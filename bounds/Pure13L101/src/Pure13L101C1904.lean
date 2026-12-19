import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46130 : Forces 13 101 9 [3,1,0,0,5,0,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step46131 : Forces 13 101 9 [3,1,8,0,5,0,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step158873 : Forces 13 101 11 [3,1,0,8,5,0,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step158874 : Forces 13 101 11 [3,1,10,8,5,0,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step242653 : Forces 13 101 12 [3,1,0,8,5,10,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step242654 : Forces 13 101 12 [3,1,11,8,5,10,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step338407 : Forces 13 101 13 [3,1,0,8,5,10,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338408 : Forces 13 101 13 [3,1,12,8,5,10,11,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step338409 : Forces 13 101 13 [3,1,0,8,5,10,11,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step338410 : Forces 13 101 13 [3,1,0,8,5,10,11,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step242655 : Forces 13 101 12 [3,1,0,8,5,10,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step338407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338409⟩, True.intro⟩, step338410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242656 : Forces 13 101 12 [3,1,0,8,5,10,0,11,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step338411 : Forces 13 101 13 [3,1,0,8,5,10,0,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step338412 : Forces 13 101 13 [3,1,12,8,5,10,0,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step429850 : Forces 13 101 15 [3,1,0,8,5,10,12,0,6,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429851 : Forces 13 101 15 [3,1,14,8,5,10,12,0,6,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step429852 : Forces 13 101 15 [3,1,0,8,5,10,12,14,6,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step398021 : Forces 13 101 14 [3,1,0,8,5,10,12,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step429850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338413 : Forces 13 101 13 [3,1,0,8,5,10,12,0,6,11,7,2] [] Required := by
  refine advance 3 5 ?_ step398021
  decide +kernel

theorem step338414 : Forces 13 101 13 [3,1,0,8,5,10,0,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242657 : Forces 13 101 12 [3,1,0,8,5,10,0,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step338411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338413⟩, step338414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158875 : Forces 13 101 11 [3,1,0,8,5,10,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step242653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242655⟩, step242656⟩, True.intro⟩, step242657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242658 : Forces 13 101 12 [3,1,0,8,5,0,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242659 : Forces 13 101 12 [3,1,11,8,5,0,10,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step338415 : Forces 13 101 13 [3,1,0,8,5,11,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338416 : Forces 13 101 13 [3,1,12,8,5,11,10,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step338417 : Forces 13 101 13 [3,1,0,8,5,11,10,12,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step338418 : Forces 13 101 13 [3,1,0,8,5,11,10,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step242660 : Forces 13 101 12 [3,1,0,8,5,11,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step338415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338417⟩, True.intro⟩, step338418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242661 : Forces 13 101 12 [3,1,0,8,5,0,10,11,6,0,7,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step338419 : Forces 13 101 13 [3,1,0,8,5,0,10,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338420 : Forces 13 101 13 [3,1,12,8,5,0,10,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step338421 : Forces 13 101 13 [3,1,0,8,5,12,10,0,6,11,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step338422 : Forces 13 101 13 [3,1,0,8,5,0,10,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242662 : Forces 13 101 12 [3,1,0,8,5,0,10,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step338419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338420⟩, True.intro⟩, True.intro⟩, step338421⟩, True.intro⟩, step338422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158876 : Forces 13 101 11 [3,1,0,8,5,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step242658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242659⟩, True.intro⟩, True.intro⟩, step242660⟩, True.intro⟩, step242661⟩, True.intro⟩, step242662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158877 : Forces 13 101 11 [3,1,0,8,5,0,0,10,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step242663 : Forces 13 101 12 [3,1,0,8,5,0,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step242664 : Forces 13 101 12 [3,1,11,8,5,0,0,0,6,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step242665 : Forces 13 101 12 [3,1,0,8,5,11,0,0,6,10,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step338423 : Forces 13 101 13 [3,1,0,8,5,0,11,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338424 : Forces 13 101 13 [3,1,12,8,5,0,11,0,6,10,7,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step338425 : Forces 13 101 13 [3,1,0,8,5,12,11,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338426 : Forces 13 101 13 [3,1,0,8,5,0,11,12,6,10,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step242666 : Forces 13 101 12 [3,1,0,8,5,0,11,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step338423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338424⟩, True.intro⟩, True.intro⟩, step338425⟩, True.intro⟩, step338426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242667 : Forces 13 101 12 [3,1,0,8,5,0,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158878 : Forces 13 101 11 [3,1,0,8,5,0,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step242663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242664⟩, True.intro⟩, True.intro⟩, step242665⟩, step242666⟩, step242667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94610 : Forces 13 101 10 [3,1,0,8,5,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step158873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158874⟩, True.intro⟩, True.intro⟩, step158875⟩, step158876⟩, step158877⟩, True.intro⟩, step158878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46132 : Forces 13 101 9 [3,1,0,8,5,0,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94610
  decide +kernel

theorem step158879 : Forces 13 101 11 [3,1,0,0,5,8,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step158880 : Forces 13 101 11 [3,1,10,0,5,8,0,0,6,0,7,2] [] Required := by
  refine priced 9998 [(714,p 0x19314932992730839478c41862083102),(715,p 0x529444739c2108),(2142,p 0x294a2239ce),(715,p 0xa52839ce)] ?_
  decide +kernel

theorem step242668 : Forces 13 101 12 [3,1,0,10,5,8,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step242669 : Forces 13 101 12 [3,1,11,10,5,8,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step338427 : Forces 13 101 13 [3,1,0,10,5,8,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338428 : Forces 13 101 13 [3,1,12,10,5,8,11,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step338429 : Forces 13 101 13 [3,1,0,10,5,8,11,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step338430 : Forces 13 101 13 [3,1,0,10,5,8,11,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step242670 : Forces 13 101 12 [3,1,0,10,5,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step338427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338429⟩, True.intro⟩, step338430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242671 : Forces 13 101 12 [3,1,0,10,5,8,0,11,6,0,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2)] ?_
  decide +kernel

theorem step338431 : Forces 13 101 13 [3,1,0,10,5,8,0,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step338432 : Forces 13 101 13 [3,1,12,10,5,8,0,0,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step338433 : Forces 13 101 13 [3,1,0,10,5,8,12,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step338434 : Forces 13 101 13 [3,1,0,10,5,8,0,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242672 : Forces 13 101 12 [3,1,0,10,5,8,0,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step338431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338433⟩, step338434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158881 : Forces 13 101 11 [3,1,0,10,5,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step242668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242670⟩, step242671⟩, True.intro⟩, step242672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242673 : Forces 13 101 12 [3,1,0,0,5,8,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step429853 : Forces 13 101 15 [3,1,11,0,5,8,10,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step429854 : Forces 13 101 15 [3,1,11,14,5,8,10,0,6,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step448972 : Forces 13 101 17 [3,1,11,0,5,8,10,14,6,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448973 : Forces 13 101 17 [3,1,11,16,5,8,10,14,6,0,7,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step448974 : Forces 13 101 17 [3,1,11,0,5,8,10,14,6,16,7,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step443504 : Forces 13 101 16 [3,1,11,0,5,8,10,14,6,0,7,2] [] Required := by
  refine splitGap ?_ step448972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429855 : Forces 13 101 15 [3,1,11,0,5,8,10,14,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step443504
  decide +kernel

theorem step429856 : Forces 13 101 15 [3,1,11,0,5,8,10,0,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step398022 : Forces 13 101 14 [3,1,11,0,5,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step429853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429855⟩, True.intro⟩, step429856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338435 : Forces 13 101 13 [3,1,11,0,5,8,10,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step398022
  decide +kernel

theorem step242674 : Forces 13 101 12 [3,1,11,0,5,8,10,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step338435
  decide +kernel

theorem step338436 : Forces 13 101 13 [3,1,0,11,5,8,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338437 : Forces 13 101 13 [3,1,12,11,5,8,10,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step338438 : Forces 13 101 13 [3,1,0,11,5,8,10,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step338439 : Forces 13 101 13 [3,1,0,11,5,8,10,0,6,12,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step242675 : Forces 13 101 12 [3,1,0,11,5,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step338436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338438⟩, True.intro⟩, step338439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338440 : Forces 13 101 13 [3,1,0,0,5,8,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338441 : Forces 13 101 13 [3,1,12,0,5,8,10,11,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step338442 : Forces 13 101 13 [3,1,0,12,5,8,10,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step338443 : Forces 13 101 13 [3,1,0,0,5,8,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step242676 : Forces 13 101 12 [3,1,0,0,5,8,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step338440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338441⟩, step338442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242677 : Forces 13 101 12 [3,1,0,0,5,8,10,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step158882 : Forces 13 101 11 [3,1,0,0,5,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step242673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242674⟩, step242675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242676⟩, True.intro⟩, step242677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242678 : Forces 13 101 12 [3,1,0,0,5,8,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step242679 : Forces 13 101 12 [3,1,11,0,5,8,0,10,6,0,7,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step242680 : Forces 13 101 12 [3,1,0,11,5,8,0,10,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step338444 : Forces 13 101 13 [3,1,0,0,5,8,11,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338445 : Forces 13 101 13 [3,1,12,0,5,8,11,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338446 : Forces 13 101 13 [3,1,0,12,5,8,11,10,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step338447 : Forces 13 101 13 [3,1,0,0,5,8,11,10,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step242681 : Forces 13 101 12 [3,1,0,0,5,8,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step338444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338445⟩, step338446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338448 : Forces 13 101 13 [3,1,0,0,5,8,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step338449 : Forces 13 101 13 [3,1,12,0,5,8,0,10,6,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338450 : Forces 13 101 13 [3,1,0,12,5,8,0,10,6,11,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step338451 : Forces 13 101 13 [3,1,0,0,5,8,12,10,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242682 : Forces 13 101 12 [3,1,0,0,5,8,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step338448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338449⟩, step338450⟩, True.intro⟩, True.intro⟩, step338451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158883 : Forces 13 101 11 [3,1,0,0,5,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step242678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242679⟩, step242680⟩, True.intro⟩, True.intro⟩, step242681⟩, True.intro⟩, True.intro⟩, step242682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242683 : Forces 13 101 12 [3,1,0,0,5,8,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step242684 : Forces 13 101 12 [3,1,11,0,5,8,0,0,6,10,7,2] [] Required := by
  refine priced 5000 [(263,p 0x2a88e730739468a41852082902),(1316,p 0x134473982908)] ?_
  decide +kernel

theorem step242685 : Forces 13 101 12 [3,1,0,11,5,8,0,0,6,10,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step242686 : Forces 13 101 12 [3,1,0,0,5,8,11,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step242687 : Forces 13 101 12 [3,1,0,0,5,8,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158884 : Forces 13 101 11 [3,1,0,0,5,8,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step242683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242684⟩, step242685⟩, True.intro⟩, True.intro⟩, step242686⟩, step242687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94611 : Forces 13 101 10 [3,1,0,0,5,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step158879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158880⟩, step158881⟩, True.intro⟩, True.intro⟩, step158882⟩, step158883⟩, True.intro⟩, step158884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46133 : Forces 13 101 9 [3,1,0,0,5,8,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94611
  decide +kernel

theorem step158885 : Forces 13 101 11 [3,1,0,0,5,0,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step338452 : Forces 13 101 13 [3,1,10,0,5,0,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step338453 : Forces 13 101 13 [3,1,10,12,5,0,8,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step398023 : Forces 13 101 14 [3,1,10,0,5,12,8,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step398024 : Forces 13 101 14 [3,1,10,13,5,12,8,0,6,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e),(2857,p 0x4210)] ?_
  decide +kernel

theorem step443505 : Forces 13 101 16 [3,1,10,0,5,12,8,13,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443506 : Forces 13 101 16 [3,1,10,15,5,12,8,13,6,0,7,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step443507 : Forces 13 101 16 [3,1,10,0,5,12,8,13,6,15,7,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step429857 : Forces 13 101 15 [3,1,10,0,5,12,8,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step443505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398025 : Forces 13 101 14 [3,1,10,0,5,12,8,13,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step429857
  decide +kernel

theorem step398026 : Forces 13 101 14 [3,1,10,0,5,12,8,0,6,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step338454 : Forces 13 101 13 [3,1,10,0,5,12,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step398023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398025⟩, True.intro⟩, step398026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398027 : Forces 13 101 14 [3,1,10,0,5,0,8,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step398028 : Forces 13 101 14 [3,1,10,13,5,0,8,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step398029 : Forces 13 101 14 [3,1,10,0,5,13,8,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step398030 : Forces 13 101 14 [3,1,10,0,5,0,8,12,6,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step338455 : Forces 13 101 13 [3,1,10,0,5,0,8,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step398027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398028⟩, True.intro⟩, step398029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398031 : Forces 13 101 14 [3,1,10,0,5,0,8,0,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step398032 : Forces 13 101 14 [3,1,10,13,5,0,8,0,6,12,7,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step398033 : Forces 13 101 14 [3,1,10,0,5,13,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step398034 : Forces 13 101 14 [3,1,10,0,5,0,8,13,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338456 : Forces 13 101 13 [3,1,10,0,5,0,8,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step398031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398032⟩, True.intro⟩, step398033⟩, True.intro⟩, step398034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242688 : Forces 13 101 12 [3,1,10,0,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step338452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step338453⟩, True.intro⟩, step338454⟩, True.intro⟩, step338455⟩, True.intro⟩, step338456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158886 : Forces 13 101 11 [3,1,10,0,5,0,8,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step242688
  decide +kernel

theorem step242689 : Forces 13 101 12 [3,1,0,10,5,0,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242690 : Forces 13 101 12 [3,1,11,10,5,0,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step338457 : Forces 13 101 13 [3,1,0,10,5,11,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338458 : Forces 13 101 13 [3,1,12,10,5,11,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338459 : Forces 13 101 13 [3,1,0,10,5,11,8,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step338460 : Forces 13 101 13 [3,1,0,10,5,11,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step242691 : Forces 13 101 12 [3,1,0,10,5,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step338457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338459⟩, True.intro⟩, step338460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338461 : Forces 13 101 13 [3,1,0,10,5,0,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338462 : Forces 13 101 13 [3,1,12,10,5,0,8,11,6,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143988)] ?_
  decide +kernel

theorem step338463 : Forces 13 101 13 [3,1,0,10,5,12,8,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step338464 : Forces 13 101 13 [3,1,0,10,5,0,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step242692 : Forces 13 101 12 [3,1,0,10,5,0,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step338461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338462⟩, True.intro⟩, True.intro⟩, step338463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338465 : Forces 13 101 13 [3,1,0,10,5,0,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338466 : Forces 13 101 13 [3,1,12,10,5,0,8,0,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step338467 : Forces 13 101 13 [3,1,0,10,5,12,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step338468 : Forces 13 101 13 [3,1,0,10,5,0,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step242693 : Forces 13 101 12 [3,1,0,10,5,0,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step338465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338466⟩, True.intro⟩, True.intro⟩, step338467⟩, True.intro⟩, step338468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158887 : Forces 13 101 11 [3,1,0,10,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step242689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242690⟩, True.intro⟩, True.intro⟩, step242691⟩, True.intro⟩, step242692⟩, True.intro⟩, step242693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242694 : Forces 13 101 12 [3,1,0,0,5,10,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242695 : Forces 13 101 12 [3,1,11,0,5,10,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step338469 : Forces 13 101 13 [3,1,0,11,5,10,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338470 : Forces 13 101 13 [3,1,12,11,5,10,8,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step338471 : Forces 13 101 13 [3,1,0,11,5,10,8,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step338472 : Forces 13 101 13 [3,1,0,11,5,10,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step242696 : Forces 13 101 12 [3,1,0,11,5,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step338469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338471⟩, True.intro⟩, step338472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338473 : Forces 13 101 13 [3,1,0,0,5,10,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429858 : Forces 13 101 15 [3,1,12,0,5,10,8,11,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429859 : Forces 13 101 15 [3,1,12,14,5,10,8,11,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step429860 : Forces 13 101 15 [3,1,12,0,5,10,8,11,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step398035 : Forces 13 101 14 [3,1,12,0,5,10,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step429858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338474 : Forces 13 101 13 [3,1,12,0,5,10,8,11,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step398035
  decide +kernel

theorem step338475 : Forces 13 101 13 [3,1,0,12,5,10,8,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step338476 : Forces 13 101 13 [3,1,0,0,5,10,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step242697 : Forces 13 101 12 [3,1,0,0,5,10,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step338473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338474⟩, step338475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242698 : Forces 13 101 12 [3,1,0,0,5,10,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step158888 : Forces 13 101 11 [3,1,0,0,5,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step242694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242695⟩, step242696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242697⟩, True.intro⟩, step242698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242699 : Forces 13 101 12 [3,1,0,0,5,0,8,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step398036 : Forces 13 101 14 [3,1,11,0,5,0,8,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step398037 : Forces 13 101 14 [3,1,11,13,5,0,8,10,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step398038 : Forces 13 101 14 [3,1,11,0,5,13,8,10,6,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step429861 : Forces 13 101 15 [3,1,11,0,5,0,8,10,6,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step429862 : Forces 13 101 15 [3,1,11,14,5,0,8,10,6,13,7,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step429863 : Forces 13 101 15 [3,1,11,0,5,14,8,10,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step398039 : Forces 13 101 14 [3,1,11,0,5,0,8,10,6,13,7,2] [] Required := by
  refine splitGap ?_ step429861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429862⟩, True.intro⟩, step429863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338477 : Forces 13 101 13 [3,1,11,0,5,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step398036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398037⟩, True.intro⟩, step398038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242700 : Forces 13 101 12 [3,1,11,0,5,0,8,10,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step338477
  decide +kernel

theorem step242701 : Forces 13 101 12 [3,1,0,11,5,0,8,10,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step242702 : Forces 13 101 12 [3,1,0,0,5,11,8,10,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step242703 : Forces 13 101 12 [3,1,0,0,5,0,8,10,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step158889 : Forces 13 101 11 [3,1,0,0,5,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step242699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242700⟩, step242701⟩, True.intro⟩, step242702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242704 : Forces 13 101 12 [3,1,0,0,5,0,8,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step242705 : Forces 13 101 12 [3,1,11,0,5,0,8,0,6,10,7,2] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step242706 : Forces 13 101 12 [3,1,0,11,5,0,8,0,6,10,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step242707 : Forces 13 101 12 [3,1,0,0,5,11,8,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step242708 : Forces 13 101 12 [3,1,0,0,5,0,8,11,6,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158890 : Forces 13 101 11 [3,1,0,0,5,0,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step242704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242705⟩, step242706⟩, True.intro⟩, step242707⟩, True.intro⟩, step242708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94612 : Forces 13 101 10 [3,1,0,0,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step158885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158886⟩, step158887⟩, True.intro⟩, step158888⟩, True.intro⟩, step158889⟩, True.intro⟩, step158890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46134 : Forces 13 101 9 [3,1,0,0,5,0,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94612
  decide +kernel

theorem step158891 : Forces 13 101 11 [3,1,0,0,5,0,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step158892 : Forces 13 101 11 [3,1,10,0,5,0,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step158893 : Forces 13 101 11 [3,1,0,10,5,0,0,8,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step242709 : Forces 13 101 12 [3,1,0,0,5,10,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step242710 : Forces 13 101 12 [3,1,11,0,5,10,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step242711 : Forces 13 101 12 [3,1,0,11,5,10,0,8,6,0,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2)] ?_
  decide +kernel

theorem step338478 : Forces 13 101 13 [3,1,0,0,5,10,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step450456 : Forces 13 101 18 [3,1,12,0,5,10,11,8,6,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450457 : Forces 13 101 18 [3,1,12,17,5,10,11,8,6,0,7,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step450458 : Forces 13 101 18 [3,1,12,0,5,10,11,8,6,17,7,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step448975 : Forces 13 101 17 [3,1,12,0,5,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step450456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443508 : Forces 13 101 16 [3,1,12,0,5,10,11,8,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step448975
  decide +kernel

theorem step429864 : Forces 13 101 15 [3,1,12,0,5,10,11,8,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step443508
  decide +kernel

theorem step398040 : Forces 13 101 14 [3,1,12,0,5,10,11,8,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step429864
  decide +kernel

theorem step338479 : Forces 13 101 13 [3,1,12,0,5,10,11,8,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step398040
  decide +kernel

theorem step338480 : Forces 13 101 13 [3,1,0,12,5,10,11,8,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step338481 : Forces 13 101 13 [3,1,0,0,5,10,11,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step242712 : Forces 13 101 12 [3,1,0,0,5,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step338478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338479⟩, step338480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242713 : Forces 13 101 12 [3,1,0,0,5,10,0,8,6,11,7,2] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step158894 : Forces 13 101 11 [3,1,0,0,5,10,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step242709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242710⟩, step242711⟩, True.intro⟩, True.intro⟩, step242712⟩, True.intro⟩, True.intro⟩, step242713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242714 : Forces 13 101 12 [3,1,0,0,5,0,10,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step398041 : Forces 13 101 14 [3,1,11,0,5,0,10,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step398042 : Forces 13 101 14 [3,1,11,13,5,0,10,8,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step398043 : Forces 13 101 14 [3,1,11,0,5,13,10,8,6,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step398044 : Forces 13 101 14 [3,1,11,0,5,0,10,8,6,13,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step338482 : Forces 13 101 13 [3,1,11,0,5,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step398041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398042⟩, True.intro⟩, step398043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242715 : Forces 13 101 12 [3,1,11,0,5,0,10,8,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step338482
  decide +kernel

theorem step242716 : Forces 13 101 12 [3,1,0,11,5,0,10,8,6,0,7,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step338483 : Forces 13 101 13 [3,1,0,0,5,11,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338484 : Forces 13 101 13 [3,1,12,0,5,11,10,8,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338485 : Forces 13 101 13 [3,1,0,12,5,11,10,8,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step338486 : Forces 13 101 13 [3,1,0,0,5,11,10,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step242717 : Forces 13 101 12 [3,1,0,0,5,11,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step338483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338484⟩, step338485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242718 : Forces 13 101 12 [3,1,0,0,5,0,10,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step158895 : Forces 13 101 11 [3,1,0,0,5,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step242714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242715⟩, step242716⟩, True.intro⟩, step242717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158896 : Forces 13 101 11 [3,1,0,0,5,0,0,8,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step94613 : Forces 13 101 10 [3,1,0,0,5,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step158891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158892⟩, step158893⟩, True.intro⟩, step158894⟩, step158895⟩, True.intro⟩, True.intro⟩, step158896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46135 : Forces 13 101 9 [3,1,0,0,5,0,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94613
  decide +kernel

theorem step46136 : Forces 13 101 9 [3,1,0,0,5,0,0,0,6,8,7,2] [] Required := by
  refine priced 5 [(1,p 0xaa678e628d24418818c2)] ?_
  decide +kernel

theorem step20274 : Forces 13 101 8 [3,1,0,0,5,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step46130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46131⟩, step46132⟩, True.intro⟩, step46133⟩, step46134⟩, step46135⟩, True.intro⟩, step46136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20275 : Forces 13 101 8 [3,1,0,0,5,0,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20276 : Forces 13 101 8 [3,1,7,0,5,0,0,0,0,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0xc98b51955544831468a41852082902),(526,p 0xc98b51544f3463142108),(526,p 0xc5ac9a279a318a),(527,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step20277 : Forces 13 101 8 [3,1,0,7,5,0,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(556,p 0xc98b51965544831439882c518828c2),(555,p 0xc98b51955344831439882c518828c2),(556,p 0x64c5a89a279a318a)] ?_
  decide +kernel

end Pure13L101
