import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94724 : Forces 13 101 10 [3,1,0,0,5,0,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step94725 : Forces 13 101 10 [3,1,9,0,5,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step159086 : Forces 13 101 11 [3,1,0,9,5,0,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step159087 : Forces 13 101 11 [3,1,10,9,5,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step159088 : Forces 13 101 11 [3,1,0,9,5,10,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step243095 : Forces 13 101 12 [3,1,0,9,5,0,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step243096 : Forces 13 101 12 [3,1,11,9,5,0,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step243097 : Forces 13 101 12 [3,1,0,9,5,11,10,0,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x1321080e18c4),(1,p 0x264210)] ?_
  decide +kernel

theorem step338845 : Forces 13 101 13 [3,1,0,9,5,0,10,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338846 : Forces 13 101 13 [3,1,12,9,5,0,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step448982 : Forces 13 101 17 [3,1,0,9,5,12,10,11,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448983 : Forces 13 101 17 [3,1,16,9,5,12,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step448984 : Forces 13 101 17 [3,1,0,9,5,12,10,11,16,7,6,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step443554 : Forces 13 101 16 [3,1,0,9,5,12,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step448982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429977 : Forces 13 101 15 [3,1,0,9,5,12,10,11,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443554
  decide +kernel

theorem step398361 : Forces 13 101 14 [3,1,0,9,5,12,10,11,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step429977
  decide +kernel

theorem step338847 : Forces 13 101 13 [3,1,0,9,5,12,10,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398361
  decide +kernel

theorem step338848 : Forces 13 101 13 [3,1,0,9,5,0,10,11,12,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step243098 : Forces 13 101 12 [3,1,0,9,5,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step338845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338846⟩, True.intro⟩, True.intro⟩, step338847⟩, True.intro⟩, True.intro⟩, step338848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338849 : Forces 13 101 13 [3,1,0,9,5,0,10,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338850 : Forces 13 101 13 [3,1,12,9,5,0,10,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338851 : Forces 13 101 13 [3,1,0,9,5,12,10,0,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step338852 : Forces 13 101 13 [3,1,0,9,5,0,10,12,11,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step243099 : Forces 13 101 12 [3,1,0,9,5,0,10,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step338849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338850⟩, True.intro⟩, True.intro⟩, step338851⟩, True.intro⟩, step338852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159089 : Forces 13 101 11 [3,1,0,9,5,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step243095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243096⟩, True.intro⟩, True.intro⟩, step243097⟩, True.intro⟩, step243098⟩, step243099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243100 : Forces 13 101 12 [3,1,0,9,5,0,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step243101 : Forces 13 101 12 [3,1,11,9,5,0,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step243102 : Forces 13 101 12 [3,1,0,9,5,11,0,10,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x94a439ce1c318818c2),(6667,p 0x94a439ce)] ?_
  decide +kernel

theorem step338853 : Forces 13 101 13 [3,1,0,9,5,0,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338854 : Forces 13 101 13 [3,1,12,9,5,0,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step448985 : Forces 13 101 17 [3,1,0,9,5,12,11,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448986 : Forces 13 101 17 [3,1,16,9,5,12,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step448987 : Forces 13 101 17 [3,1,0,9,5,12,11,10,16,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step443555 : Forces 13 101 16 [3,1,0,9,5,12,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step448985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429978 : Forces 13 101 15 [3,1,0,9,5,12,11,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443555
  decide +kernel

theorem step398362 : Forces 13 101 14 [3,1,0,9,5,12,11,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step429978
  decide +kernel

theorem step338855 : Forces 13 101 13 [3,1,0,9,5,12,11,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398362
  decide +kernel

theorem step338856 : Forces 13 101 13 [3,1,0,9,5,0,11,10,12,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step243103 : Forces 13 101 12 [3,1,0,9,5,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338854⟩, True.intro⟩, True.intro⟩, step338855⟩, True.intro⟩, True.intro⟩, step338856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243104 : Forces 13 101 12 [3,1,0,9,5,0,0,10,11,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step159090 : Forces 13 101 11 [3,1,0,9,5,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step243100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243101⟩, True.intro⟩, True.intro⟩, step243102⟩, step243103⟩, True.intro⟩, step243104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159091 : Forces 13 101 11 [3,1,0,9,5,0,0,0,10,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x65344731439882c518828c2),(1,p 0x113cd18c50e18c4),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step94726 : Forces 13 101 10 [3,1,0,9,5,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step159086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159087⟩, True.intro⟩, True.intro⟩, step159088⟩, step159089⟩, step159090⟩, step159091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159092 : Forces 13 101 11 [3,1,0,0,5,9,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step159093 : Forces 13 101 11 [3,1,10,0,5,9,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step159094 : Forces 13 101 11 [3,1,0,10,5,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step159095 : Forces 13 101 11 [3,1,0,0,5,9,10,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step243105 : Forces 13 101 12 [3,1,0,0,5,9,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step243106 : Forces 13 101 12 [3,1,11,0,5,9,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step243107 : Forces 13 101 12 [3,1,0,11,5,9,0,10,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x94a439ce1c318818c2),(6667,p 0x94a439ce)] ?_
  decide +kernel

theorem step338857 : Forces 13 101 13 [3,1,0,0,5,9,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step338858 : Forces 13 101 13 [3,1,12,0,5,9,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step448988 : Forces 13 101 17 [3,1,0,12,5,9,11,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448989 : Forces 13 101 17 [3,1,16,12,5,9,11,10,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step448990 : Forces 13 101 17 [3,1,0,12,5,9,11,10,16,7,6,2] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step443556 : Forces 13 101 16 [3,1,0,12,5,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step448988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429979 : Forces 13 101 15 [3,1,0,12,5,9,11,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443556
  decide +kernel

theorem step398363 : Forces 13 101 14 [3,1,0,12,5,9,11,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step429979
  decide +kernel

theorem step338859 : Forces 13 101 13 [3,1,0,12,5,9,11,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398363
  decide +kernel

theorem step338860 : Forces 13 101 13 [3,1,0,0,5,9,11,10,12,7,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step243108 : Forces 13 101 12 [3,1,0,0,5,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338858⟩, step338859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243109 : Forces 13 101 12 [3,1,0,0,5,9,0,10,11,7,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x88e730b1c318818c2),(1666,p 0xe738b1c318818c2),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step159096 : Forces 13 101 11 [3,1,0,0,5,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step243105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243106⟩, step243107⟩, True.intro⟩, True.intro⟩, step243108⟩, True.intro⟩, step243109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159097 : Forces 13 101 11 [3,1,0,0,5,9,0,0,10,7,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step94727 : Forces 13 101 10 [3,1,0,0,5,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step159092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159093⟩, step159094⟩, True.intro⟩, True.intro⟩, step159095⟩, step159096⟩, step159097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159098 : Forces 13 101 11 [3,1,0,0,5,0,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step159099 : Forces 13 101 11 [3,1,10,0,5,0,9,0,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a42103463142908)] ?_
  decide +kernel

theorem step159100 : Forces 13 101 11 [3,1,0,10,5,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step159101 : Forces 13 101 11 [3,1,0,0,5,10,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step243110 : Forces 13 101 12 [3,1,0,0,5,0,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step243111 : Forces 13 101 12 [3,1,11,0,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338861 : Forces 13 101 13 [3,1,0,11,5,0,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338862 : Forces 13 101 13 [3,1,12,11,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429980 : Forces 13 101 15 [3,1,0,11,5,12,9,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429981 : Forces 13 101 15 [3,1,14,11,5,12,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429982 : Forces 13 101 15 [3,1,0,11,5,12,9,10,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step398364 : Forces 13 101 14 [3,1,0,11,5,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step429980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338863 : Forces 13 101 13 [3,1,0,11,5,12,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398364
  decide +kernel

theorem step338864 : Forces 13 101 13 [3,1,0,11,5,0,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step243112 : Forces 13 101 12 [3,1,0,11,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338862⟩, True.intro⟩, True.intro⟩, step338863⟩, True.intro⟩, True.intro⟩, step338864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338865 : Forces 13 101 13 [3,1,0,0,5,11,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step338866 : Forces 13 101 13 [3,1,12,0,5,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429983 : Forces 13 101 15 [3,1,0,12,5,11,9,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429984 : Forces 13 101 15 [3,1,14,12,5,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429985 : Forces 13 101 15 [3,1,0,12,5,11,9,10,14,7,6,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step398365 : Forces 13 101 14 [3,1,0,12,5,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step429983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338867 : Forces 13 101 13 [3,1,0,12,5,11,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398365
  decide +kernel

theorem step338868 : Forces 13 101 13 [3,1,0,0,5,11,9,10,12,7,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step243113 : Forces 13 101 12 [3,1,0,0,5,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338866⟩, step338867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338869 : Forces 13 101 13 [3,1,0,0,5,0,9,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step338870 : Forces 13 101 13 [3,1,12,0,5,0,9,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429986 : Forces 13 101 15 [3,1,0,12,5,0,9,10,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429987 : Forces 13 101 15 [3,1,14,12,5,0,9,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429988 : Forces 13 101 15 [3,1,0,12,5,14,9,10,11,7,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step398366 : Forces 13 101 14 [3,1,0,12,5,0,9,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step429986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429987⟩, True.intro⟩, True.intro⟩, step429988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338871 : Forces 13 101 13 [3,1,0,12,5,0,9,10,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398366
  decide +kernel

theorem step338872 : Forces 13 101 13 [3,1,0,0,5,12,9,10,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step243114 : Forces 13 101 12 [3,1,0,0,5,0,9,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step338869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338870⟩, step338871⟩, True.intro⟩, step338872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159102 : Forces 13 101 11 [3,1,0,0,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step243110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243111⟩, step243112⟩, True.intro⟩, step243113⟩, True.intro⟩, True.intro⟩, step243114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243115 : Forces 13 101 12 [3,1,0,0,5,0,9,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step243116 : Forces 13 101 12 [3,1,11,0,5,0,9,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338873 : Forces 13 101 13 [3,1,0,11,5,0,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338874 : Forces 13 101 13 [3,1,12,11,5,0,9,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338875 : Forces 13 101 13 [3,1,0,11,5,12,9,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step429989 : Forces 13 101 15 [3,1,0,11,5,0,9,12,10,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429990 : Forces 13 101 15 [3,1,14,11,5,0,9,12,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429991 : Forces 13 101 15 [3,1,0,11,5,14,9,12,10,7,6,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step398367 : Forces 13 101 14 [3,1,0,11,5,0,9,12,10,7,6,2] [] Required := by
  refine splitGap ?_ step429989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429990⟩, True.intro⟩, True.intro⟩, step429991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338876 : Forces 13 101 13 [3,1,0,11,5,0,9,12,10,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398367
  decide +kernel

theorem step243117 : Forces 13 101 12 [3,1,0,11,5,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step338873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338874⟩, True.intro⟩, True.intro⟩, step338875⟩, True.intro⟩, step338876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243118 : Forces 13 101 12 [3,1,0,0,5,11,9,0,10,7,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step243119 : Forces 13 101 12 [3,1,0,0,5,0,9,11,10,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step159103 : Forces 13 101 11 [3,1,0,0,5,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step243115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243116⟩, step243117⟩, True.intro⟩, step243118⟩, True.intro⟩, step243119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94728 : Forces 13 101 10 [3,1,0,0,5,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step159098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159099⟩, step159100⟩, True.intro⟩, step159101⟩, True.intro⟩, step159102⟩, step159103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159104 : Forces 13 101 11 [3,1,0,0,5,0,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step159105 : Forces 13 101 11 [3,1,10,0,5,0,0,9,0,7,6,2] [] Required := by
  refine priced 10003 [(417,p 0xc98941344731468a41852082902),(1250,p 0xa92940f3463142908),(1250,p 0x12948f3463142908),(1250,p 0x12948f3463142108)] ?_
  decide +kernel

theorem step159106 : Forces 13 101 11 [3,1,0,10,5,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step159107 : Forces 13 101 11 [3,1,0,0,5,10,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step243120 : Forces 13 101 12 [3,1,0,0,5,0,10,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step243121 : Forces 13 101 12 [3,1,11,0,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338877 : Forces 13 101 13 [3,1,0,11,5,0,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338878 : Forces 13 101 13 [3,1,12,11,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429992 : Forces 13 101 15 [3,1,0,11,5,12,10,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429993 : Forces 13 101 15 [3,1,14,11,5,12,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429994 : Forces 13 101 15 [3,1,0,11,5,12,10,9,14,7,6,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step398368 : Forces 13 101 14 [3,1,0,11,5,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step429992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338879 : Forces 13 101 13 [3,1,0,11,5,12,10,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398368
  decide +kernel

theorem step338880 : Forces 13 101 13 [3,1,0,11,5,0,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step243122 : Forces 13 101 12 [3,1,0,11,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step338877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338878⟩, True.intro⟩, True.intro⟩, step338879⟩, True.intro⟩, True.intro⟩, step338880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338881 : Forces 13 101 13 [3,1,0,0,5,11,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step338882 : Forces 13 101 13 [3,1,12,0,5,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429995 : Forces 13 101 15 [3,1,0,12,5,11,10,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429996 : Forces 13 101 15 [3,1,14,12,5,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429997 : Forces 13 101 15 [3,1,0,12,5,11,10,9,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step398369 : Forces 13 101 14 [3,1,0,12,5,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step429995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338883 : Forces 13 101 13 [3,1,0,12,5,11,10,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398369
  decide +kernel

theorem step338884 : Forces 13 101 13 [3,1,0,0,5,11,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step243123 : Forces 13 101 12 [3,1,0,0,5,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step338881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338882⟩, step338883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338885 : Forces 13 101 13 [3,1,0,0,5,0,10,9,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step338886 : Forces 13 101 13 [3,1,12,0,5,0,10,9,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429998 : Forces 13 101 15 [3,1,0,12,5,0,10,9,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429999 : Forces 13 101 15 [3,1,14,12,5,0,10,9,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430000 : Forces 13 101 15 [3,1,0,12,5,14,10,9,11,7,6,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step398370 : Forces 13 101 14 [3,1,0,12,5,0,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step429998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429999⟩, True.intro⟩, True.intro⟩, step430000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338887 : Forces 13 101 13 [3,1,0,12,5,0,10,9,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step398370
  decide +kernel

theorem step338888 : Forces 13 101 13 [3,1,0,0,5,12,10,9,11,7,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step243124 : Forces 13 101 12 [3,1,0,0,5,0,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step338885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338886⟩, step338887⟩, True.intro⟩, step338888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159108 : Forces 13 101 11 [3,1,0,0,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step243120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243121⟩, step243122⟩, True.intro⟩, step243123⟩, True.intro⟩, True.intro⟩, step243124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159109 : Forces 13 101 11 [3,1,0,0,5,0,0,9,10,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step94729 : Forces 13 101 10 [3,1,0,0,5,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step159104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159105⟩, step159106⟩, True.intro⟩, step159107⟩, step159108⟩, True.intro⟩, step159109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94730 : Forces 13 101 10 [3,1,0,0,5,0,0,0,9,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step46177 : Forces 13 101 9 [3,1,0,0,5,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94725⟩, step94726⟩, True.intro⟩, step94727⟩, step94728⟩, step94729⟩, step94730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20290 : Forces 13 101 8 [3,1,0,0,5,0,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step46177
  decide +kernel

theorem step9166 : Forces 13 101 7 [3,1,0,0,0,5,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step9167 : Forces 13 101 7 [3,1,6,0,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(349,p 0x1965965528e62278c41862083102),(116,p 0x1965965324e62268c41862083102),(465,p 0xcb2aa688e730d24420c2104),(698,p 0xcaeaa688e730d24420c2104),(581,p 0x1955344f1ce61a2108),(582,p 0x1955344739c294a)] ?_
  decide +kernel

theorem step20291 : Forces 13 101 8 [3,1,0,6,0,5,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step20292 : Forces 13 101 8 [3,1,7,6,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step20293 : Forces 13 101 8 [3,1,0,6,7,5,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(41,p 0xcb2cb2a94730939441c834618830c2),(203,p 0xcb2cb2a92730839441c834618830c2),(203,p 0xcb2cb2a92730839439c834618830c2),(203,p 0xcb2caa990730839439c834618830c2),(244,p 0xcb2caa990730739439c82c518828c2),(1870,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step46178 : Forces 13 101 9 [3,1,0,6,0,5,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step46179 : Forces 13 101 9 [3,1,8,6,0,5,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step46180 : Forces 13 101 9 [3,1,0,6,8,5,7,0,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0x659659290714830941442083c718838c2),(834,p 0x196594c941c420c24418820c2),(1166,p 0x64a5284210)] ?_
  decide +kernel

theorem step94731 : Forces 13 101 10 [3,1,0,6,0,5,7,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step94732 : Forces 13 101 10 [3,1,9,6,0,5,7,8,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step94733 : Forces 13 101 10 [3,1,0,6,9,5,7,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step94734 : Forces 13 101 10 [3,1,0,6,0,5,7,8,9,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step159110 : Forces 13 101 11 [3,1,0,6,0,5,7,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159111 : Forces 13 101 11 [3,1,10,6,0,5,7,8,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step159112 : Forces 13 101 11 [3,1,0,6,10,5,7,8,0,9,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159113 : Forces 13 101 11 [3,1,0,6,0,5,7,8,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159114 : Forces 13 101 11 [3,1,0,6,0,5,7,8,0,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step94735 : Forces 13 101 10 [3,1,0,6,0,5,7,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step159110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159111⟩, True.intro⟩, step159112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159113⟩, True.intro⟩, step159114⟩, True.intro⟩
  decide +kernel

theorem step159115 : Forces 13 101 11 [3,1,0,6,0,5,7,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step159116 : Forces 13 101 11 [3,1,10,6,0,5,7,8,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159117 : Forces 13 101 11 [3,1,0,6,10,5,7,8,0,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159118 : Forces 13 101 11 [3,1,0,6,0,5,7,8,10,0,9,2] [] Required := by
  refine priced 10004 [(263,p 0xc98a48c520628e294626414834618830c2),(176,p 0x64c5246290294722394824418820c2),(965,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step398371 : Forces 13 101 14 [3,1,0,6,0,5,7,8,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398372 : Forces 13 101 14 [3,1,13,6,0,5,7,8,0,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step398373 : Forces 13 101 14 [3,1,0,6,13,5,7,8,0,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step398374 : Forces 13 101 14 [3,1,0,6,0,5,7,8,13,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338889 : Forces 13 101 13 [3,1,0,6,0,5,7,8,0,10,9,2] [] Required := by
  refine splitGap ?_ step398371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398372⟩, True.intro⟩, step398373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243125 : Forces 13 101 12 [3,1,0,6,0,5,7,8,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step338889
  decide +kernel

theorem step159119 : Forces 13 101 11 [3,1,0,6,0,5,7,8,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step243125
  decide +kernel

theorem step94736 : Forces 13 101 10 [3,1,0,6,0,5,7,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step159115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159116⟩, True.intro⟩, step159117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159118⟩, step159119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46181 : Forces 13 101 9 [3,1,0,6,0,5,7,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step94731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94732⟩, True.intro⟩, step94733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94734⟩, step94735⟩, step94736⟩, True.intro⟩
  decide +kernel

theorem step46182 : Forces 13 101 9 [3,1,0,6,0,5,7,0,8,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step94737 : Forces 13 101 10 [3,1,0,6,0,5,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94738 : Forces 13 101 10 [3,1,9,6,0,5,7,0,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step94739 : Forces 13 101 10 [3,1,0,6,9,5,7,0,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d46592907148308414420834618828c2),(2,p 0x19316a32a928388418420a2c518820c2),(1,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step159120 : Forces 13 101 11 [3,1,0,6,0,5,7,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159121 : Forces 13 101 11 [3,1,10,6,0,5,7,9,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step159122 : Forces 13 101 11 [3,1,0,6,10,5,7,9,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step159123 : Forces 13 101 11 [3,1,0,6,0,5,7,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159124 : Forces 13 101 11 [3,1,0,6,0,5,7,9,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step94740 : Forces 13 101 10 [3,1,0,6,0,5,7,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step159120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159121⟩, True.intro⟩, step159122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159123⟩, True.intro⟩, step159124⟩, True.intro⟩
  decide +kernel

theorem step94741 : Forces 13 101 10 [3,1,0,6,0,5,7,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159125 : Forces 13 101 11 [3,1,0,6,0,5,7,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159126 : Forces 13 101 11 [3,1,10,6,0,5,7,0,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159127 : Forces 13 101 11 [3,1,0,6,10,5,7,0,0,8,9,2] [] Required := by
  refine priced 10000 [(870,p 0x32a928388418420a24418820c2),(434,p 0x194c941c420c24418820c2),(435,p 0x154c841c420c24418818c2)] ?_
  decide +kernel

theorem step159128 : Forces 13 101 11 [3,1,0,6,0,5,7,10,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159129 : Forces 13 101 11 [3,1,0,6,0,5,7,0,10,8,9,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step94742 : Forces 13 101 10 [3,1,0,6,0,5,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step159125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159126⟩, True.intro⟩, step159127⟩, True.intro⟩, True.intro⟩, step159128⟩, step159129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46183 : Forces 13 101 9 [3,1,0,6,0,5,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step94737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94738⟩, True.intro⟩, step94739⟩, True.intro⟩, True.intro⟩, step94740⟩, step94741⟩, True.intro⟩, step94742⟩, True.intro⟩
  decide +kernel

theorem step94743 : Forces 13 101 10 [3,1,0,6,0,5,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94744 : Forces 13 101 10 [3,1,9,6,0,5,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94745 : Forces 13 101 10 [3,1,0,6,9,5,7,0,0,0,8,2] [] Required := by
  refine priced 10002 [(556,p 0x196552507128308414420834618830c2),(555,p 0x6594c941c420c24418820c2),(2222,p 0xaa64210)] ?_
  decide +kernel

theorem step243126 : Forces 13 101 12 [3,1,0,6,0,5,7,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243127 : Forces 13 101 12 [3,1,11,6,0,5,7,9,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step243128 : Forces 13 101 12 [3,1,0,6,11,5,7,9,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step243129 : Forces 13 101 12 [3,1,0,6,0,5,7,9,11,0,8,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x32629229481e394824418820c2),(556,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step243130 : Forces 13 101 12 [3,1,0,6,0,5,7,9,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step159130 : Forces 13 101 11 [3,1,0,6,0,5,7,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step243126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243127⟩, True.intro⟩, step243128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243129⟩, step243130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94746 : Forces 13 101 10 [3,1,0,6,0,5,7,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159130
  decide +kernel

theorem step94747 : Forces 13 101 10 [3,1,0,6,0,5,7,0,9,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step243131 : Forces 13 101 12 [3,1,0,6,0,5,7,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step243132 : Forces 13 101 12 [3,1,11,6,0,5,7,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step243133 : Forces 13 101 12 [3,1,0,6,11,5,7,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step398375 : Forces 13 101 14 [3,1,0,6,0,5,7,11,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398376 : Forces 13 101 14 [3,1,13,6,0,5,7,11,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step398377 : Forces 13 101 14 [3,1,0,6,13,5,7,11,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step430001 : Forces 13 101 15 [3,1,0,6,0,5,7,11,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430002 : Forces 13 101 15 [3,1,14,6,0,5,7,11,13,9,8,2] [] Required := by
  refine collision 0 4 7 9 24 ?_
  decide +kernel

theorem step430003 : Forces 13 101 15 [3,1,0,6,14,5,7,11,13,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step398378 : Forces 13 101 14 [3,1,0,6,0,5,7,11,13,9,8,2] [] Required := by
  refine splitGap ?_ step430001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430002⟩, True.intro⟩, step430003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338890 : Forces 13 101 13 [3,1,0,6,0,5,7,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step398375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398376⟩, True.intro⟩, step398377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243134 : Forces 13 101 12 [3,1,0,6,0,5,7,11,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step338890
  decide +kernel

theorem step243135 : Forces 13 101 12 [3,1,0,6,0,5,7,0,11,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159131 : Forces 13 101 11 [3,1,0,6,0,5,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step243131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243132⟩, True.intro⟩, step243133⟩, True.intro⟩, True.intro⟩, step243134⟩, step243135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94748 : Forces 13 101 10 [3,1,0,6,0,5,7,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159131
  decide +kernel

theorem step46184 : Forces 13 101 9 [3,1,0,6,0,5,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step94743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94744⟩, True.intro⟩, step94745⟩, True.intro⟩, True.intro⟩, step94746⟩, step94747⟩, step94748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20294 : Forces 13 101 8 [3,1,0,6,0,5,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46179⟩, True.intro⟩, step46180⟩, True.intro⟩, True.intro⟩, step46181⟩, step46182⟩, step46183⟩, step46184⟩, True.intro⟩
  decide +kernel

end Pure13L101
