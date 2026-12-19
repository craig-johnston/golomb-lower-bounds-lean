import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45424 : Forces 13 101 9 [2,1,0,0,6,0,0,0,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45425 : Forces 13 101 9 [2,1,8,0,6,0,0,0,7,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156781 : Forces 13 101 11 [2,1,0,8,6,0,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step156782 : Forces 13 101 11 [2,1,10,8,6,0,0,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step238683 : Forces 13 101 12 [2,1,0,8,6,10,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238684 : Forces 13 101 12 [2,1,11,8,6,10,0,0,7,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step334058 : Forces 13 101 13 [2,1,0,8,6,10,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334059 : Forces 13 101 13 [2,1,12,8,6,10,11,0,7,0,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step396481 : Forces 13 101 14 [2,1,0,8,6,10,11,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396482 : Forces 13 101 14 [2,1,13,8,6,10,11,12,7,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step443307 : Forces 13 101 16 [2,1,0,8,6,10,11,12,7,13,5,4] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step443308 : Forces 13 101 16 [2,1,15,8,6,10,11,12,7,13,5,4] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step429262 : Forces 13 101 15 [2,1,0,8,6,10,11,12,7,13,5,4] [] Required := by
  refine splitGap ?_ step443307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396483 : Forces 13 101 14 [2,1,0,8,6,10,11,12,7,13,5,4] [] Required := by
  refine advance 3 5 ?_ step429262
  decide +kernel

theorem step334060 : Forces 13 101 13 [2,1,0,8,6,10,11,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step396481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334061 : Forces 13 101 13 [2,1,0,8,6,10,11,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238685 : Forces 13 101 12 [2,1,0,8,6,10,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334060⟩, True.intro⟩, step334061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238686 : Forces 13 101 12 [2,1,0,8,6,10,0,11,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step238687 : Forces 13 101 12 [2,1,0,8,6,10,0,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156783 : Forces 13 101 11 [2,1,0,8,6,10,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238685⟩, step238686⟩, True.intro⟩, step238687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238688 : Forces 13 101 12 [2,1,0,8,6,0,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238689 : Forces 13 101 12 [2,1,11,8,6,0,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step334062 : Forces 13 101 13 [2,1,0,8,6,11,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334063 : Forces 13 101 13 [2,1,12,8,6,11,10,0,7,0,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step396484 : Forces 13 101 14 [2,1,0,8,6,11,10,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396485 : Forces 13 101 14 [2,1,13,8,6,11,10,12,7,0,5,4] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step396486 : Forces 13 101 14 [2,1,0,8,6,11,10,12,7,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step334064 : Forces 13 101 13 [2,1,0,8,6,11,10,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step396484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334065 : Forces 13 101 13 [2,1,0,8,6,11,10,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238690 : Forces 13 101 12 [2,1,0,8,6,11,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334064⟩, True.intro⟩, step334065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238691 : Forces 13 101 12 [2,1,0,8,6,0,10,11,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step334066 : Forces 13 101 13 [2,1,0,8,6,0,10,0,7,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step334067 : Forces 13 101 13 [2,1,12,8,6,0,10,0,7,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step334068 : Forces 13 101 13 [2,1,0,8,6,12,10,0,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step334069 : Forces 13 101 13 [2,1,0,8,6,0,10,12,7,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step238692 : Forces 13 101 12 [2,1,0,8,6,0,10,0,7,11,5,4] [] Required := by
  refine splitGap ?_ step334066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334067⟩, True.intro⟩, True.intro⟩, step334068⟩, True.intro⟩, step334069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156784 : Forces 13 101 11 [2,1,0,8,6,0,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238689⟩, True.intro⟩, True.intro⟩, step238690⟩, True.intro⟩, step238691⟩, True.intro⟩, step238692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156785 : Forces 13 101 11 [2,1,0,8,6,0,0,10,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step156786 : Forces 13 101 11 [2,1,0,8,6,0,0,0,7,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step93646 : Forces 13 101 10 [2,1,0,8,6,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step156781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156782⟩, True.intro⟩, True.intro⟩, step156783⟩, step156784⟩, step156785⟩, True.intro⟩, step156786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45426 : Forces 13 101 9 [2,1,0,8,6,0,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93646
  decide +kernel

theorem step156787 : Forces 13 101 11 [2,1,0,0,6,8,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step156788 : Forces 13 101 11 [2,1,10,0,6,8,0,0,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step238693 : Forces 13 101 12 [2,1,0,10,6,8,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238694 : Forces 13 101 12 [2,1,11,10,6,8,0,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334070 : Forces 13 101 13 [2,1,0,10,6,8,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334071 : Forces 13 101 13 [2,1,12,10,6,8,11,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step334072 : Forces 13 101 13 [2,1,0,10,6,8,11,12,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step334073 : Forces 13 101 13 [2,1,0,10,6,8,11,0,7,12,5,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step238695 : Forces 13 101 12 [2,1,0,10,6,8,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334072⟩, True.intro⟩, step334073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334074 : Forces 13 101 13 [2,1,0,10,6,8,0,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334075 : Forces 13 101 13 [2,1,12,10,6,8,0,11,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step396487 : Forces 13 101 14 [2,1,0,10,6,8,12,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396488 : Forces 13 101 14 [2,1,13,10,6,8,12,11,7,0,5,4] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step396489 : Forces 13 101 14 [2,1,0,10,6,8,12,11,7,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step334076 : Forces 13 101 13 [2,1,0,10,6,8,12,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step396487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334077 : Forces 13 101 13 [2,1,0,10,6,8,0,11,7,12,5,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step238696 : Forces 13 101 12 [2,1,0,10,6,8,0,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step334074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334076⟩, True.intro⟩, True.intro⟩, step334077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238697 : Forces 13 101 12 [2,1,0,10,6,8,0,0,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156789 : Forces 13 101 11 [2,1,0,10,6,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238695⟩, step238696⟩, True.intro⟩, step238697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238698 : Forces 13 101 12 [2,1,0,0,6,8,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step238699 : Forces 13 101 12 [2,1,11,0,6,8,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334078 : Forces 13 101 13 [2,1,0,11,6,8,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334079 : Forces 13 101 13 [2,1,12,11,6,8,10,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step396490 : Forces 13 101 14 [2,1,0,11,6,8,10,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396491 : Forces 13 101 14 [2,1,13,11,6,8,10,12,7,0,5,4] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step396492 : Forces 13 101 14 [2,1,0,11,6,8,10,12,7,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step334080 : Forces 13 101 13 [2,1,0,11,6,8,10,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step396490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334081 : Forces 13 101 13 [2,1,0,11,6,8,10,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238700 : Forces 13 101 12 [2,1,0,11,6,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334080⟩, True.intro⟩, step334081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238701 : Forces 13 101 12 [2,1,0,0,6,8,10,11,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238702 : Forces 13 101 12 [2,1,0,0,6,8,10,0,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step156790 : Forces 13 101 11 [2,1,0,0,6,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238699⟩, step238700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238701⟩, True.intro⟩, step238702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238703 : Forces 13 101 12 [2,1,0,0,6,8,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step238704 : Forces 13 101 12 [2,1,11,0,6,8,0,10,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step238705 : Forces 13 101 12 [2,1,0,11,6,8,0,10,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step334082 : Forces 13 101 13 [2,1,0,0,6,8,11,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step448927 : Forces 13 101 17 [2,1,12,0,6,8,11,10,7,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448928 : Forces 13 101 17 [2,1,12,16,6,8,11,10,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step448929 : Forces 13 101 17 [2,1,12,0,6,8,11,10,7,16,5,4] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step443309 : Forces 13 101 16 [2,1,12,0,6,8,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step448927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429263 : Forces 13 101 15 [2,1,12,0,6,8,11,10,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step443309
  decide +kernel

theorem step396493 : Forces 13 101 14 [2,1,12,0,6,8,11,10,7,0,5,4] [] Required := by
  refine advance 4 6 ?_ step429263
  decide +kernel

theorem step334083 : Forces 13 101 13 [2,1,12,0,6,8,11,10,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step396493
  decide +kernel

theorem step334084 : Forces 13 101 13 [2,1,0,12,6,8,11,10,7,0,5,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step334085 : Forces 13 101 13 [2,1,0,0,6,8,11,10,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step238706 : Forces 13 101 12 [2,1,0,0,6,8,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step334082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334083⟩, step334084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334086 : Forces 13 101 13 [2,1,0,0,6,8,0,10,7,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334087 : Forces 13 101 13 [2,1,12,0,6,8,0,10,7,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x990730839468a41842082102),(2,p 0x739c2108)] ?_
  decide +kernel

theorem step334088 : Forces 13 101 13 [2,1,0,12,6,8,0,10,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step334089 : Forces 13 101 13 [2,1,0,0,6,8,12,10,7,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step238707 : Forces 13 101 12 [2,1,0,0,6,8,0,10,7,11,5,4] [] Required := by
  refine splitGap ?_ step334086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334087⟩, step334088⟩, True.intro⟩, True.intro⟩, step334089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156791 : Forces 13 101 11 [2,1,0,0,6,8,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step238703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238704⟩, step238705⟩, True.intro⟩, True.intro⟩, step238706⟩, True.intro⟩, True.intro⟩, step238707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238708 : Forces 13 101 12 [2,1,0,0,6,8,0,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step238709 : Forces 13 101 12 [2,1,11,0,6,8,0,0,7,10,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step238710 : Forces 13 101 12 [2,1,0,11,6,8,0,0,7,10,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step238711 : Forces 13 101 12 [2,1,0,0,6,8,11,0,7,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step334090 : Forces 13 101 13 [2,1,0,0,6,8,0,11,7,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334091 : Forces 13 101 13 [2,1,12,0,6,8,0,11,7,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334092 : Forces 13 101 13 [2,1,0,12,6,8,0,11,7,10,5,4] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step334093 : Forces 13 101 13 [2,1,0,0,6,8,12,11,7,10,5,4] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step238712 : Forces 13 101 12 [2,1,0,0,6,8,0,11,7,10,5,4] [] Required := by
  refine splitGap ?_ step334090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334091⟩, step334092⟩, True.intro⟩, True.intro⟩, step334093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156792 : Forces 13 101 11 [2,1,0,0,6,8,0,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step238708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238709⟩, step238710⟩, True.intro⟩, True.intro⟩, step238711⟩, step238712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93647 : Forces 13 101 10 [2,1,0,0,6,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step156787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156788⟩, step156789⟩, True.intro⟩, True.intro⟩, step156790⟩, step156791⟩, True.intro⟩, step156792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45427 : Forces 13 101 9 [2,1,0,0,6,8,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93647
  decide +kernel

theorem step156793 : Forces 13 101 11 [2,1,0,0,6,0,8,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step334094 : Forces 13 101 13 [2,1,10,0,6,0,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step334095 : Forces 13 101 13 [2,1,10,12,6,0,8,0,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step429264 : Forces 13 101 15 [2,1,10,0,6,12,8,0,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step429265 : Forces 13 101 15 [2,1,10,14,6,12,8,0,7,0,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step443310 : Forces 13 101 16 [2,1,10,0,6,12,8,14,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443311 : Forces 13 101 16 [2,1,10,15,6,12,8,14,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step443312 : Forces 13 101 16 [2,1,10,0,6,12,8,14,7,15,5,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step429266 : Forces 13 101 15 [2,1,10,0,6,12,8,14,7,0,5,4] [] Required := by
  refine splitGap ?_ step443310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429267 : Forces 13 101 15 [2,1,10,0,6,12,8,0,7,14,5,4] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step396494 : Forces 13 101 14 [2,1,10,0,6,12,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step429264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429266⟩, True.intro⟩, step429267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334096 : Forces 13 101 13 [2,1,10,0,6,12,8,0,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396494
  decide +kernel

theorem step429268 : Forces 13 101 15 [2,1,10,0,6,0,8,12,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429269 : Forces 13 101 15 [2,1,10,14,6,0,8,12,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step429270 : Forces 13 101 15 [2,1,10,0,6,14,8,12,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step429271 : Forces 13 101 15 [2,1,10,0,6,0,8,12,7,14,5,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step396495 : Forces 13 101 14 [2,1,10,0,6,0,8,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step429268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429269⟩, True.intro⟩, step429270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334097 : Forces 13 101 13 [2,1,10,0,6,0,8,12,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396495
  decide +kernel

theorem step334098 : Forces 13 101 13 [2,1,10,0,6,0,8,0,7,12,5,4] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step238713 : Forces 13 101 12 [2,1,10,0,6,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step334095⟩, True.intro⟩, step334096⟩, True.intro⟩, step334097⟩, True.intro⟩, step334098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156794 : Forces 13 101 11 [2,1,10,0,6,0,8,0,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step238713
  decide +kernel

theorem step238714 : Forces 13 101 12 [2,1,0,10,6,0,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238715 : Forces 13 101 12 [2,1,11,10,6,0,8,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step334099 : Forces 13 101 13 [2,1,0,10,6,11,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334100 : Forces 13 101 13 [2,1,12,10,6,11,8,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step334101 : Forces 13 101 13 [2,1,0,10,6,11,8,12,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step334102 : Forces 13 101 13 [2,1,0,10,6,11,8,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238716 : Forces 13 101 12 [2,1,0,10,6,11,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334101⟩, True.intro⟩, step334102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334103 : Forces 13 101 13 [2,1,0,10,6,0,8,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334104 : Forces 13 101 13 [2,1,12,10,6,0,8,11,7,0,5,4] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143988)] ?_
  decide +kernel

theorem step334105 : Forces 13 101 13 [2,1,0,10,6,12,8,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334106 : Forces 13 101 13 [2,1,0,10,6,0,8,11,7,12,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step238717 : Forces 13 101 12 [2,1,0,10,6,0,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step334103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334104⟩, True.intro⟩, True.intro⟩, step334105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238718 : Forces 13 101 12 [2,1,0,10,6,0,8,0,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156795 : Forces 13 101 11 [2,1,0,10,6,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238715⟩, True.intro⟩, True.intro⟩, step238716⟩, True.intro⟩, step238717⟩, True.intro⟩, step238718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238719 : Forces 13 101 12 [2,1,0,0,6,10,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step396496 : Forces 13 101 14 [2,1,11,0,6,10,8,0,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step396497 : Forces 13 101 14 [2,1,11,13,6,10,8,0,7,0,5,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step443313 : Forces 13 101 16 [2,1,11,0,6,10,8,13,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443314 : Forces 13 101 16 [2,1,11,15,6,10,8,13,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step443315 : Forces 13 101 16 [2,1,11,0,6,10,8,13,7,15,5,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step429272 : Forces 13 101 15 [2,1,11,0,6,10,8,13,7,0,5,4] [] Required := by
  refine splitGap ?_ step443313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396498 : Forces 13 101 14 [2,1,11,0,6,10,8,13,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429272
  decide +kernel

theorem step396499 : Forces 13 101 14 [2,1,11,0,6,10,8,0,7,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step334107 : Forces 13 101 13 [2,1,11,0,6,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step396496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396498⟩, True.intro⟩, step396499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238720 : Forces 13 101 12 [2,1,11,0,6,10,8,0,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step334107
  decide +kernel

theorem step334108 : Forces 13 101 13 [2,1,0,11,6,10,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334109 : Forces 13 101 13 [2,1,12,11,6,10,8,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step334110 : Forces 13 101 13 [2,1,0,11,6,10,8,12,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334111 : Forces 13 101 13 [2,1,0,11,6,10,8,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238721 : Forces 13 101 12 [2,1,0,11,6,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334110⟩, True.intro⟩, step334111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238722 : Forces 13 101 12 [2,1,0,0,6,10,8,11,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238723 : Forces 13 101 12 [2,1,0,0,6,10,8,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156796 : Forces 13 101 11 [2,1,0,0,6,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238720⟩, step238721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238722⟩, True.intro⟩, step238723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238724 : Forces 13 101 12 [2,1,0,0,6,0,8,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step396500 : Forces 13 101 14 [2,1,11,0,6,0,8,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step396501 : Forces 13 101 14 [2,1,11,13,6,0,8,10,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443316 : Forces 13 101 16 [2,1,11,0,6,13,8,10,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443317 : Forces 13 101 16 [2,1,11,15,6,13,8,10,7,0,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step443318 : Forces 13 101 16 [2,1,11,0,6,13,8,10,7,15,5,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step429273 : Forces 13 101 15 [2,1,11,0,6,13,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step443316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396502 : Forces 13 101 14 [2,1,11,0,6,13,8,10,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429273
  decide +kernel

theorem step396503 : Forces 13 101 14 [2,1,11,0,6,0,8,10,7,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step334112 : Forces 13 101 13 [2,1,11,0,6,0,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step396500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396501⟩, True.intro⟩, step396502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238725 : Forces 13 101 12 [2,1,11,0,6,0,8,10,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step334112
  decide +kernel

theorem step238726 : Forces 13 101 12 [2,1,0,11,6,0,8,10,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step238727 : Forces 13 101 12 [2,1,0,0,6,11,8,10,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step238728 : Forces 13 101 12 [2,1,0,0,6,0,8,10,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156797 : Forces 13 101 11 [2,1,0,0,6,0,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step238724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238725⟩, step238726⟩, True.intro⟩, step238727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238729 : Forces 13 101 12 [2,1,0,0,6,0,8,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step238730 : Forces 13 101 12 [2,1,11,0,6,0,8,0,7,10,5,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step238731 : Forces 13 101 12 [2,1,0,11,6,0,8,0,7,10,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step238732 : Forces 13 101 12 [2,1,0,0,6,11,8,0,7,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step238733 : Forces 13 101 12 [2,1,0,0,6,0,8,11,7,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step156798 : Forces 13 101 11 [2,1,0,0,6,0,8,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step238729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238730⟩, step238731⟩, True.intro⟩, step238732⟩, True.intro⟩, step238733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93648 : Forces 13 101 10 [2,1,0,0,6,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step156793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156794⟩, step156795⟩, True.intro⟩, step156796⟩, True.intro⟩, step156797⟩, True.intro⟩, step156798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45428 : Forces 13 101 9 [2,1,0,0,6,0,8,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93648
  decide +kernel

theorem step156799 : Forces 13 101 11 [2,1,0,0,6,0,0,8,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step156800 : Forces 13 101 11 [2,1,10,0,6,0,0,8,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step156801 : Forces 13 101 11 [2,1,0,10,6,0,0,8,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step238734 : Forces 13 101 12 [2,1,0,0,6,10,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step238735 : Forces 13 101 12 [2,1,11,0,6,10,0,8,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step238736 : Forces 13 101 12 [2,1,0,11,6,10,0,8,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step334113 : Forces 13 101 13 [2,1,0,0,6,10,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334114 : Forces 13 101 13 [2,1,12,0,6,10,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334115 : Forces 13 101 13 [2,1,0,12,6,10,11,8,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step334116 : Forces 13 101 13 [2,1,0,0,6,10,11,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238737 : Forces 13 101 12 [2,1,0,0,6,10,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334114⟩, step334115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238738 : Forces 13 101 12 [2,1,0,0,6,10,0,8,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156802 : Forces 13 101 11 [2,1,0,0,6,10,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step238734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238735⟩, step238736⟩, True.intro⟩, True.intro⟩, step238737⟩, True.intro⟩, True.intro⟩, step238738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238739 : Forces 13 101 12 [2,1,0,0,6,0,10,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step396504 : Forces 13 101 14 [2,1,11,0,6,0,10,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step396505 : Forces 13 101 14 [2,1,11,13,6,0,10,8,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step448930 : Forces 13 101 17 [2,1,11,0,6,13,10,8,7,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450444 : Forces 13 101 18 [2,1,11,16,6,13,10,8,7,0,5,4] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450445 : Forces 13 101 18 [2,1,11,16,6,13,10,8,7,17,5,4] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step448931 : Forces 13 101 17 [2,1,11,16,6,13,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step450444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448932 : Forces 13 101 17 [2,1,11,0,6,13,10,8,7,16,5,4] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step443319 : Forces 13 101 16 [2,1,11,0,6,13,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step448930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429274 : Forces 13 101 15 [2,1,11,0,6,13,10,8,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step443319
  decide +kernel

theorem step396506 : Forces 13 101 14 [2,1,11,0,6,13,10,8,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429274
  decide +kernel

theorem step396507 : Forces 13 101 14 [2,1,11,0,6,0,10,8,7,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step334117 : Forces 13 101 13 [2,1,11,0,6,0,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step396504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396505⟩, True.intro⟩, step396506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238740 : Forces 13 101 12 [2,1,11,0,6,0,10,8,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step334117
  decide +kernel

theorem step238741 : Forces 13 101 12 [2,1,0,11,6,0,10,8,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step334118 : Forces 13 101 13 [2,1,0,0,6,11,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334119 : Forces 13 101 13 [2,1,12,0,6,11,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334120 : Forces 13 101 13 [2,1,0,12,6,11,10,8,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334121 : Forces 13 101 13 [2,1,0,0,6,11,10,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238742 : Forces 13 101 12 [2,1,0,0,6,11,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334119⟩, step334120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238743 : Forces 13 101 12 [2,1,0,0,6,0,10,8,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156803 : Forces 13 101 11 [2,1,0,0,6,0,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step238739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238740⟩, step238741⟩, True.intro⟩, step238742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156804 : Forces 13 101 11 [2,1,0,0,6,0,0,8,7,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step93649 : Forces 13 101 10 [2,1,0,0,6,0,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step156799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156800⟩, step156801⟩, True.intro⟩, step156802⟩, step156803⟩, True.intro⟩, True.intro⟩, step156804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45429 : Forces 13 101 9 [2,1,0,0,6,0,0,8,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93649
  decide +kernel

theorem step45430 : Forces 13 101 9 [2,1,0,0,6,0,0,0,7,8,5,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20046 : Forces 13 101 8 [2,1,0,0,6,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step45424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45425⟩, step45426⟩, True.intro⟩, step45427⟩, step45428⟩, step45429⟩, True.intro⟩, step45430⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
