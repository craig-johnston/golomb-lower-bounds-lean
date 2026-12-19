import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step125064 : Forces 13 101 11 [1,3,0,7,5,9,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step125065 : Forces 13 101 11 [1,3,10,7,5,9,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step125066 : Forces 13 101 11 [1,3,0,7,5,9,10,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb2a928388418420a34518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step198850 : Forces 13 101 12 [1,3,0,7,5,9,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step198851 : Forces 13 101 12 [1,3,11,7,5,9,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step198852 : Forces 13 101 12 [1,3,0,7,5,9,11,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step198853 : Forces 13 101 12 [1,3,0,7,5,9,0,10,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step368367 : Forces 13 101 14 [1,3,0,7,5,9,0,10,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368368 : Forces 13 101 14 [1,3,13,7,5,9,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step436294 : Forces 13 101 16 [1,3,0,7,5,9,13,10,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436295 : Forces 13 101 16 [1,3,15,7,5,9,13,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436296 : Forces 13 101 16 [1,3,0,7,5,9,13,10,15,11,6,2] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step413847 : Forces 13 101 15 [1,3,0,7,5,9,13,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step436294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368369 : Forces 13 101 14 [1,3,0,7,5,9,13,10,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step413847
  decide +kernel

theorem step436297 : Forces 13 101 16 [1,3,0,7,5,9,0,10,13,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436298 : Forces 13 101 16 [1,3,15,7,5,9,0,10,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436299 : Forces 13 101 16 [1,3,0,7,5,9,15,10,13,11,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step413848 : Forces 13 101 15 [1,3,0,7,5,9,0,10,13,11,6,2] [] Required := by
  refine splitGap ?_ step436297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368370 : Forces 13 101 14 [1,3,0,7,5,9,0,10,13,11,6,2] [] Required := by
  refine advance 4 6 ?_ step413848
  decide +kernel

theorem step288692 : Forces 13 101 13 [1,3,0,7,5,9,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step368367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368369⟩, True.intro⟩, step368370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198854 : Forces 13 101 12 [1,3,0,7,5,9,0,10,0,11,6,2] [] Required := by
  refine advance 3 5 ?_ step288692
  decide +kernel

theorem step125067 : Forces 13 101 11 [1,3,0,7,5,9,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step198850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198852⟩, True.intro⟩, step198853⟩, step198854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198855 : Forces 13 101 12 [1,3,0,7,5,9,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step198856 : Forces 13 101 12 [1,3,11,7,5,9,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step368371 : Forces 13 101 14 [1,3,0,7,5,9,11,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368372 : Forces 13 101 14 [1,3,13,7,5,9,11,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step436300 : Forces 13 101 16 [1,3,0,7,5,9,11,13,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436301 : Forces 13 101 16 [1,3,15,7,5,9,11,13,10,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step436302 : Forces 13 101 16 [1,3,0,7,5,9,11,13,10,15,6,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step413849 : Forces 13 101 15 [1,3,0,7,5,9,11,13,10,0,6,2] [] Required := by
  refine splitGap ?_ step436300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368373 : Forces 13 101 14 [1,3,0,7,5,9,11,13,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step413849
  decide +kernel

theorem step368374 : Forces 13 101 14 [1,3,0,7,5,9,11,0,10,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step288693 : Forces 13 101 13 [1,3,0,7,5,9,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step368371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368373⟩, True.intro⟩, step368374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198857 : Forces 13 101 12 [1,3,0,7,5,9,11,0,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288693
  decide +kernel

theorem step198858 : Forces 13 101 12 [1,3,0,7,5,9,0,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step198859 : Forces 13 101 12 [1,3,0,7,5,9,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step125068 : Forces 13 101 11 [1,3,0,7,5,9,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step198855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198857⟩, step198858⟩, True.intro⟩, step198859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198860 : Forces 13 101 12 [1,3,0,7,5,9,0,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step198861 : Forces 13 101 12 [1,3,11,7,5,9,0,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step368375 : Forces 13 101 14 [1,3,0,7,5,9,11,0,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step368376 : Forces 13 101 14 [1,3,13,7,5,9,11,0,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step436303 : Forces 13 101 16 [1,3,0,7,5,9,11,13,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436304 : Forces 13 101 16 [1,3,15,7,5,9,11,13,0,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436305 : Forces 13 101 16 [1,3,0,7,5,9,11,13,15,10,6,2] [] Required := by
  refine collision 5 8 8 12 33 ?_
  decide +kernel

theorem step413850 : Forces 13 101 15 [1,3,0,7,5,9,11,13,0,10,6,2] [] Required := by
  refine splitGap ?_ step436303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368377 : Forces 13 101 14 [1,3,0,7,5,9,11,13,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step413850
  decide +kernel

theorem step368378 : Forces 13 101 14 [1,3,0,7,5,9,11,0,13,10,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x4c841c420c2c518828c2),(5556,p 0x4210)] ?_
  decide +kernel

theorem step288694 : Forces 13 101 13 [1,3,0,7,5,9,11,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step368375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368377⟩, step368378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198862 : Forces 13 101 12 [1,3,0,7,5,9,11,0,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step288694
  decide +kernel

theorem step368379 : Forces 13 101 14 [1,3,0,7,5,9,0,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368380 : Forces 13 101 14 [1,3,13,7,5,9,0,11,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step436306 : Forces 13 101 16 [1,3,0,7,5,9,13,11,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436307 : Forces 13 101 16 [1,3,15,7,5,9,13,11,0,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436308 : Forces 13 101 16 [1,3,0,7,5,9,13,11,15,10,6,2] [] Required := by
  refine collision 5 8 8 12 33 ?_
  decide +kernel

theorem step413851 : Forces 13 101 15 [1,3,0,7,5,9,13,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step436306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368381 : Forces 13 101 14 [1,3,0,7,5,9,13,11,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step413851
  decide +kernel

theorem step436309 : Forces 13 101 16 [1,3,0,7,5,9,0,11,13,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436310 : Forces 13 101 16 [1,3,15,7,5,9,0,11,13,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436311 : Forces 13 101 16 [1,3,0,7,5,9,15,11,13,10,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step413852 : Forces 13 101 15 [1,3,0,7,5,9,0,11,13,10,6,2] [] Required := by
  refine splitGap ?_ step436309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368382 : Forces 13 101 14 [1,3,0,7,5,9,0,11,13,10,6,2] [] Required := by
  refine advance 4 6 ?_ step413852
  decide +kernel

theorem step288695 : Forces 13 101 13 [1,3,0,7,5,9,0,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step368379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368381⟩, True.intro⟩, step368382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198863 : Forces 13 101 12 [1,3,0,7,5,9,0,11,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step288695
  decide +kernel

theorem step198864 : Forces 13 101 12 [1,3,0,7,5,9,0,0,11,10,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step125069 : Forces 13 101 11 [1,3,0,7,5,9,0,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step198860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198862⟩, step198863⟩, step198864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68517 : Forces 13 101 10 [1,3,0,7,5,9,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step125064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125066⟩, step125067⟩, step125068⟩, step125069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125070 : Forces 13 101 11 [1,3,0,7,5,0,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125071 : Forces 13 101 11 [1,3,10,7,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step198865 : Forces 13 101 12 [1,3,0,7,5,10,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step198866 : Forces 13 101 12 [1,3,11,7,5,10,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step368383 : Forces 13 101 14 [1,3,0,7,5,10,9,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step368384 : Forces 13 101 14 [1,3,13,7,5,10,9,11,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step368385 : Forces 13 101 14 [1,3,0,7,5,10,9,11,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step368386 : Forces 13 101 14 [1,3,0,7,5,10,9,11,0,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step288696 : Forces 13 101 13 [1,3,0,7,5,10,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step368383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368385⟩, step368386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198867 : Forces 13 101 12 [1,3,0,7,5,10,9,11,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288696
  decide +kernel

theorem step368387 : Forces 13 101 14 [1,3,0,7,5,10,9,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368388 : Forces 13 101 14 [1,3,13,7,5,10,9,0,11,0,6,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step368389 : Forces 13 101 14 [1,3,0,7,5,10,9,13,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step368390 : Forces 13 101 14 [1,3,0,7,5,10,9,0,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step288697 : Forces 13 101 13 [1,3,0,7,5,10,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step368387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368389⟩, True.intro⟩, step368390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198868 : Forces 13 101 12 [1,3,0,7,5,10,9,0,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288697
  decide +kernel

theorem step198869 : Forces 13 101 12 [1,3,0,7,5,10,9,0,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step125072 : Forces 13 101 11 [1,3,0,7,5,10,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step198865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198867⟩, step198868⟩, step198869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198870 : Forces 13 101 12 [1,3,0,7,5,0,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198871 : Forces 13 101 12 [1,3,11,7,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step368391 : Forces 13 101 14 [1,3,0,7,5,11,9,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step368392 : Forces 13 101 14 [1,3,13,7,5,11,9,10,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step368393 : Forces 13 101 14 [1,3,0,7,5,11,9,10,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step368394 : Forces 13 101 14 [1,3,0,7,5,11,9,10,0,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288698 : Forces 13 101 13 [1,3,0,7,5,11,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step368391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368393⟩, step368394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198872 : Forces 13 101 12 [1,3,0,7,5,11,9,10,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288698
  decide +kernel

theorem step368395 : Forces 13 101 14 [1,3,0,7,5,0,9,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368396 : Forces 13 101 14 [1,3,13,7,5,0,9,10,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step413853 : Forces 13 101 15 [1,3,0,7,5,13,9,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413854 : Forces 13 101 15 [1,3,14,7,5,13,9,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step413855 : Forces 13 101 15 [1,3,0,7,5,13,9,10,11,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step368397 : Forces 13 101 14 [1,3,0,7,5,13,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step413853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368398 : Forces 13 101 14 [1,3,0,7,5,0,9,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step288699 : Forces 13 101 13 [1,3,0,7,5,0,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step368395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368396⟩, True.intro⟩, True.intro⟩, step368397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198873 : Forces 13 101 12 [1,3,0,7,5,0,9,10,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288699
  decide +kernel

theorem step198874 : Forces 13 101 12 [1,3,0,7,5,0,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step125073 : Forces 13 101 11 [1,3,0,7,5,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step198870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198871⟩, True.intro⟩, True.intro⟩, step198872⟩, True.intro⟩, True.intro⟩, step198873⟩, step198874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198875 : Forces 13 101 12 [1,3,0,7,5,0,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198876 : Forces 13 101 12 [1,3,11,7,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step368399 : Forces 13 101 14 [1,3,0,7,5,11,9,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368400 : Forces 13 101 14 [1,3,13,7,5,11,9,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step368401 : Forces 13 101 14 [1,3,0,7,5,11,9,13,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step368402 : Forces 13 101 14 [1,3,0,7,5,11,9,0,10,13,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step288700 : Forces 13 101 13 [1,3,0,7,5,11,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step368399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368401⟩, True.intro⟩, step368402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198877 : Forces 13 101 12 [1,3,0,7,5,11,9,0,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288700
  decide +kernel

theorem step368403 : Forces 13 101 14 [1,3,0,7,5,0,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368404 : Forces 13 101 14 [1,3,13,7,5,0,9,11,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step413856 : Forces 13 101 15 [1,3,0,7,5,13,9,11,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413857 : Forces 13 101 15 [1,3,14,7,5,13,9,11,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step413858 : Forces 13 101 15 [1,3,0,7,5,13,9,11,10,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step368405 : Forces 13 101 14 [1,3,0,7,5,13,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step413856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368406 : Forces 13 101 14 [1,3,0,7,5,0,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step288701 : Forces 13 101 13 [1,3,0,7,5,0,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step368403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368404⟩, True.intro⟩, True.intro⟩, step368405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198878 : Forces 13 101 12 [1,3,0,7,5,0,9,11,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288701
  decide +kernel

theorem step368407 : Forces 13 101 14 [1,3,0,7,5,0,9,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368408 : Forces 13 101 14 [1,3,13,7,5,0,9,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368409 : Forces 13 101 14 [1,3,0,7,5,13,9,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step413859 : Forces 13 101 15 [1,3,0,7,5,0,9,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413860 : Forces 13 101 15 [1,3,14,7,5,0,9,13,10,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413861 : Forces 13 101 15 [1,3,0,7,5,14,9,13,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step368410 : Forces 13 101 14 [1,3,0,7,5,0,9,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step413859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413860⟩, True.intro⟩, True.intro⟩, step413861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288702 : Forces 13 101 13 [1,3,0,7,5,0,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step368407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368408⟩, True.intro⟩, True.intro⟩, step368409⟩, True.intro⟩, step368410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198879 : Forces 13 101 12 [1,3,0,7,5,0,9,0,10,11,6,2] [] Required := by
  refine advance 3 5 ?_ step288702
  decide +kernel

theorem step125074 : Forces 13 101 11 [1,3,0,7,5,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step198875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198876⟩, True.intro⟩, True.intro⟩, step198877⟩, True.intro⟩, step198878⟩, True.intro⟩, step198879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198880 : Forces 13 101 12 [1,3,0,7,5,0,9,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198881 : Forces 13 101 12 [1,3,11,7,5,0,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step198882 : Forces 13 101 12 [1,3,0,7,5,11,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step368411 : Forces 13 101 14 [1,3,0,7,5,0,9,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368412 : Forces 13 101 14 [1,3,13,7,5,0,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368413 : Forces 13 101 14 [1,3,0,7,5,13,9,11,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step413862 : Forces 13 101 15 [1,3,0,7,5,0,9,11,13,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413863 : Forces 13 101 15 [1,3,14,7,5,0,9,11,13,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413864 : Forces 13 101 15 [1,3,0,7,5,14,9,11,13,10,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step368414 : Forces 13 101 14 [1,3,0,7,5,0,9,11,13,10,6,2] [] Required := by
  refine splitGap ?_ step413862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413863⟩, True.intro⟩, True.intro⟩, step413864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288703 : Forces 13 101 13 [1,3,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step368411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368412⟩, True.intro⟩, True.intro⟩, step368413⟩, True.intro⟩, True.intro⟩, step368414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198883 : Forces 13 101 12 [1,3,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step288703
  decide +kernel

theorem step368415 : Forces 13 101 14 [1,3,0,7,5,0,9,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368416 : Forces 13 101 14 [1,3,13,7,5,0,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368417 : Forces 13 101 14 [1,3,0,7,5,13,9,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step413865 : Forces 13 101 15 [1,3,0,7,5,0,9,13,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413866 : Forces 13 101 15 [1,3,14,7,5,0,9,13,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step436312 : Forces 13 101 16 [1,3,0,7,5,14,9,13,11,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step436313 : Forces 13 101 16 [1,3,15,7,5,14,9,13,11,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step413867 : Forces 13 101 15 [1,3,0,7,5,14,9,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step436312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368418 : Forces 13 101 14 [1,3,0,7,5,0,9,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step413865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413866⟩, True.intro⟩, True.intro⟩, step413867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288704 : Forces 13 101 13 [1,3,0,7,5,0,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step368415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368416⟩, True.intro⟩, True.intro⟩, step368417⟩, True.intro⟩, step368418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198884 : Forces 13 101 12 [1,3,0,7,5,0,9,0,11,10,6,2] [] Required := by
  refine advance 3 5 ?_ step288704
  decide +kernel

theorem step125075 : Forces 13 101 11 [1,3,0,7,5,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step198880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198881⟩, True.intro⟩, True.intro⟩, step198882⟩, True.intro⟩, step198883⟩, step198884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68518 : Forces 13 101 10 [1,3,0,7,5,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step125070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125071⟩, True.intro⟩, True.intro⟩, step125072⟩, True.intro⟩, step125073⟩, step125074⟩, step125075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125076 : Forces 13 101 11 [1,3,0,7,5,0,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step125077 : Forces 13 101 11 [1,3,10,7,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step198885 : Forces 13 101 12 [1,3,0,7,5,10,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step198886 : Forces 13 101 12 [1,3,11,7,5,10,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step368419 : Forces 13 101 14 [1,3,0,7,5,10,11,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step368420 : Forces 13 101 14 [1,3,13,7,5,10,11,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step368421 : Forces 13 101 14 [1,3,0,7,5,10,11,9,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step368422 : Forces 13 101 14 [1,3,0,7,5,10,11,9,0,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288705 : Forces 13 101 13 [1,3,0,7,5,10,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step368419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368421⟩, step368422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198887 : Forces 13 101 12 [1,3,0,7,5,10,11,9,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288705
  decide +kernel

theorem step368423 : Forces 13 101 14 [1,3,0,7,5,10,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368424 : Forces 13 101 14 [1,3,13,7,5,10,0,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step368425 : Forces 13 101 14 [1,3,0,7,5,10,13,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step413868 : Forces 13 101 15 [1,3,0,7,5,10,0,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413869 : Forces 13 101 15 [1,3,14,7,5,10,0,9,11,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step413870 : Forces 13 101 15 [1,3,0,7,5,10,14,9,11,13,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step368426 : Forces 13 101 14 [1,3,0,7,5,10,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step413868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288706 : Forces 13 101 13 [1,3,0,7,5,10,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step368423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368425⟩, True.intro⟩, True.intro⟩, step368426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198888 : Forces 13 101 12 [1,3,0,7,5,10,0,9,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288706
  decide +kernel

theorem step368427 : Forces 13 101 14 [1,3,0,7,5,10,0,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368428 : Forces 13 101 14 [1,3,13,7,5,10,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368429 : Forces 13 101 14 [1,3,0,7,5,10,13,9,0,11,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step368430 : Forces 13 101 14 [1,3,0,7,5,10,0,9,13,11,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step288707 : Forces 13 101 13 [1,3,0,7,5,10,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step368427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368429⟩, True.intro⟩, step368430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198889 : Forces 13 101 12 [1,3,0,7,5,10,0,9,0,11,6,2] [] Required := by
  refine advance 3 5 ?_ step288707
  decide +kernel

theorem step125078 : Forces 13 101 11 [1,3,0,7,5,10,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step198885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198887⟩, True.intro⟩, step198888⟩, step198889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198890 : Forces 13 101 12 [1,3,0,7,5,0,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198891 : Forces 13 101 12 [1,3,11,7,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step368431 : Forces 13 101 14 [1,3,0,7,5,11,10,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step368432 : Forces 13 101 14 [1,3,13,7,5,11,10,9,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step413871 : Forces 13 101 15 [1,3,0,7,5,11,10,9,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413872 : Forces 13 101 15 [1,3,14,7,5,11,10,9,13,0,6,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step413873 : Forces 13 101 15 [1,3,0,7,5,11,10,9,13,14,6,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step368433 : Forces 13 101 14 [1,3,0,7,5,11,10,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step413871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368434 : Forces 13 101 14 [1,3,0,7,5,11,10,9,0,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288708 : Forces 13 101 13 [1,3,0,7,5,11,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step368431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368433⟩, step368434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198892 : Forces 13 101 12 [1,3,0,7,5,11,10,9,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288708
  decide +kernel

theorem step368435 : Forces 13 101 14 [1,3,0,7,5,0,10,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368436 : Forces 13 101 14 [1,3,13,7,5,0,10,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step413874 : Forces 13 101 15 [1,3,0,7,5,13,10,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413875 : Forces 13 101 15 [1,3,14,7,5,13,10,9,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step413876 : Forces 13 101 15 [1,3,0,7,5,13,10,9,11,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step368437 : Forces 13 101 14 [1,3,0,7,5,13,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step413874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368438 : Forces 13 101 14 [1,3,0,7,5,0,10,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288709 : Forces 13 101 13 [1,3,0,7,5,0,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step368435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368436⟩, True.intro⟩, True.intro⟩, step368437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198893 : Forces 13 101 12 [1,3,0,7,5,0,10,9,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288709
  decide +kernel

theorem step198894 : Forces 13 101 12 [1,3,0,7,5,0,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step125079 : Forces 13 101 11 [1,3,0,7,5,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step198890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198891⟩, True.intro⟩, True.intro⟩, step198892⟩, True.intro⟩, True.intro⟩, step198893⟩, step198894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198895 : Forces 13 101 12 [1,3,0,7,5,0,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198896 : Forces 13 101 12 [1,3,11,7,5,0,0,9,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step368439 : Forces 13 101 14 [1,3,0,7,5,11,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368440 : Forces 13 101 14 [1,3,13,7,5,11,0,9,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step413877 : Forces 13 101 15 [1,3,0,7,5,11,13,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413878 : Forces 13 101 15 [1,3,14,7,5,11,13,9,10,0,6,2] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step413879 : Forces 13 101 15 [1,3,0,7,5,11,13,9,10,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step368441 : Forces 13 101 14 [1,3,0,7,5,11,13,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step413877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368442 : Forces 13 101 14 [1,3,0,7,5,11,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288710 : Forces 13 101 13 [1,3,0,7,5,11,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step368439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368441⟩, True.intro⟩, True.intro⟩, step368442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198897 : Forces 13 101 12 [1,3,0,7,5,11,0,9,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288710
  decide +kernel

theorem step368443 : Forces 13 101 14 [1,3,0,7,5,0,11,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368444 : Forces 13 101 14 [1,3,13,7,5,0,11,9,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step413880 : Forces 13 101 15 [1,3,0,7,5,13,11,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413881 : Forces 13 101 15 [1,3,14,7,5,13,11,9,10,0,6,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step413882 : Forces 13 101 15 [1,3,0,7,5,13,11,9,10,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step368445 : Forces 13 101 14 [1,3,0,7,5,13,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step413880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368446 : Forces 13 101 14 [1,3,0,7,5,0,11,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288711 : Forces 13 101 13 [1,3,0,7,5,0,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step368443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368444⟩, True.intro⟩, True.intro⟩, step368445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198898 : Forces 13 101 12 [1,3,0,7,5,0,11,9,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288711
  decide +kernel

theorem step198899 : Forces 13 101 12 [1,3,0,7,5,0,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step125080 : Forces 13 101 11 [1,3,0,7,5,0,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step198895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198896⟩, True.intro⟩, True.intro⟩, step198897⟩, step198898⟩, True.intro⟩, True.intro⟩, step198899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198900 : Forces 13 101 12 [1,3,0,7,5,0,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step198901 : Forces 13 101 12 [1,3,11,7,5,0,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step198902 : Forces 13 101 12 [1,3,0,7,5,11,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step368447 : Forces 13 101 14 [1,3,0,7,5,0,11,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368448 : Forces 13 101 14 [1,3,13,7,5,0,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368449 : Forces 13 101 14 [1,3,0,7,5,13,11,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step413883 : Forces 13 101 15 [1,3,0,7,5,0,11,9,13,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413884 : Forces 13 101 15 [1,3,14,7,5,0,11,9,13,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step436314 : Forces 13 101 16 [1,3,0,7,5,14,11,9,13,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step436315 : Forces 13 101 16 [1,3,15,7,5,14,11,9,13,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step413885 : Forces 13 101 15 [1,3,0,7,5,14,11,9,13,10,6,2] [] Required := by
  refine splitGap ?_ step436314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368450 : Forces 13 101 14 [1,3,0,7,5,0,11,9,13,10,6,2] [] Required := by
  refine splitGap ?_ step413883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413884⟩, True.intro⟩, True.intro⟩, step413885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288712 : Forces 13 101 13 [1,3,0,7,5,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step368447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368448⟩, True.intro⟩, True.intro⟩, step368449⟩, True.intro⟩, True.intro⟩, step368450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198903 : Forces 13 101 12 [1,3,0,7,5,0,11,9,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step288712
  decide +kernel

theorem step368451 : Forces 13 101 14 [1,3,0,7,5,0,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step368452 : Forces 13 101 14 [1,3,13,7,5,0,0,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368453 : Forces 13 101 14 [1,3,0,7,5,13,0,9,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step413886 : Forces 13 101 15 [1,3,0,7,5,0,13,9,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413887 : Forces 13 101 15 [1,3,14,7,5,0,13,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413888 : Forces 13 101 15 [1,3,0,7,5,14,13,9,11,10,6,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step368454 : Forces 13 101 14 [1,3,0,7,5,0,13,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step413886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413887⟩, True.intro⟩, True.intro⟩, step413888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288713 : Forces 13 101 13 [1,3,0,7,5,0,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step368451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368452⟩, True.intro⟩, True.intro⟩, step368453⟩, step368454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198904 : Forces 13 101 12 [1,3,0,7,5,0,0,9,11,10,6,2] [] Required := by
  refine advance 3 5 ?_ step288713
  decide +kernel

theorem step125081 : Forces 13 101 11 [1,3,0,7,5,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step198900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198901⟩, True.intro⟩, True.intro⟩, step198902⟩, step198903⟩, True.intro⟩, step198904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68519 : Forces 13 101 10 [1,3,0,7,5,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step125076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125077⟩, True.intro⟩, True.intro⟩, step125078⟩, step125079⟩, True.intro⟩, step125080⟩, step125081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125082 : Forces 13 101 11 [1,3,0,7,5,0,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step125083 : Forces 13 101 11 [1,3,10,7,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step198905 : Forces 13 101 12 [1,3,0,7,5,10,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step198906 : Forces 13 101 12 [1,3,11,7,5,10,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step368455 : Forces 13 101 14 [1,3,0,7,5,10,11,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368456 : Forces 13 101 14 [1,3,13,7,5,10,11,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step368457 : Forces 13 101 14 [1,3,0,7,5,10,11,13,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step368458 : Forces 13 101 14 [1,3,0,7,5,10,11,0,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288714 : Forces 13 101 13 [1,3,0,7,5,10,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step368455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368457⟩, True.intro⟩, step368458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198907 : Forces 13 101 12 [1,3,0,7,5,10,11,0,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288714
  decide +kernel

theorem step368459 : Forces 13 101 14 [1,3,0,7,5,10,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368460 : Forces 13 101 14 [1,3,13,7,5,10,0,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step413889 : Forces 13 101 15 [1,3,0,7,5,10,13,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413890 : Forces 13 101 15 [1,3,14,7,5,10,13,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step413891 : Forces 13 101 15 [1,3,0,7,5,10,13,11,9,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step368461 : Forces 13 101 14 [1,3,0,7,5,10,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step413889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368462 : Forces 13 101 14 [1,3,0,7,5,10,0,11,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step288715 : Forces 13 101 13 [1,3,0,7,5,10,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step368459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368461⟩, True.intro⟩, True.intro⟩, step368462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198908 : Forces 13 101 12 [1,3,0,7,5,10,0,11,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288715
  decide +kernel

theorem step368463 : Forces 13 101 14 [1,3,0,7,5,10,0,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step368464 : Forces 13 101 14 [1,3,13,7,5,10,0,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368465 : Forces 13 101 14 [1,3,0,7,5,10,13,0,9,11,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step368466 : Forces 13 101 14 [1,3,0,7,5,10,0,13,9,11,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step288716 : Forces 13 101 13 [1,3,0,7,5,10,0,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step368463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368465⟩, step368466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198909 : Forces 13 101 12 [1,3,0,7,5,10,0,0,9,11,6,2] [] Required := by
  refine advance 3 5 ?_ step288716
  decide +kernel

theorem step125084 : Forces 13 101 11 [1,3,0,7,5,10,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step198905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198907⟩, step198908⟩, True.intro⟩, step198909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198910 : Forces 13 101 12 [1,3,0,7,5,0,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198911 : Forces 13 101 12 [1,3,11,7,5,0,10,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step368467 : Forces 13 101 14 [1,3,0,7,5,11,10,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368468 : Forces 13 101 14 [1,3,13,7,5,11,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step368469 : Forces 13 101 14 [1,3,0,7,5,11,10,13,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step368470 : Forces 13 101 14 [1,3,0,7,5,11,10,0,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288717 : Forces 13 101 13 [1,3,0,7,5,11,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step368467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368469⟩, True.intro⟩, step368470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198912 : Forces 13 101 12 [1,3,0,7,5,11,10,0,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288717
  decide +kernel

theorem step368471 : Forces 13 101 14 [1,3,0,7,5,0,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368472 : Forces 13 101 14 [1,3,13,7,5,0,10,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step413892 : Forces 13 101 15 [1,3,0,7,5,13,10,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413893 : Forces 13 101 15 [1,3,14,7,5,13,10,11,9,0,6,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step413894 : Forces 13 101 15 [1,3,0,7,5,13,10,11,9,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step368473 : Forces 13 101 14 [1,3,0,7,5,13,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step413892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368474 : Forces 13 101 14 [1,3,0,7,5,0,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step288718 : Forces 13 101 13 [1,3,0,7,5,0,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step368471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368472⟩, True.intro⟩, True.intro⟩, step368473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198913 : Forces 13 101 12 [1,3,0,7,5,0,10,11,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288718
  decide +kernel

theorem step368475 : Forces 13 101 14 [1,3,0,7,5,0,10,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368476 : Forces 13 101 14 [1,3,13,7,5,0,10,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368477 : Forces 13 101 14 [1,3,0,7,5,13,10,0,9,11,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step413895 : Forces 13 101 15 [1,3,0,7,5,0,10,13,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413896 : Forces 13 101 15 [1,3,14,7,5,0,10,13,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413897 : Forces 13 101 15 [1,3,0,7,5,14,10,13,9,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step368478 : Forces 13 101 14 [1,3,0,7,5,0,10,13,9,11,6,2] [] Required := by
  refine splitGap ?_ step413895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413896⟩, True.intro⟩, True.intro⟩, step413897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288719 : Forces 13 101 13 [1,3,0,7,5,0,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step368475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368476⟩, True.intro⟩, True.intro⟩, step368477⟩, True.intro⟩, step368478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198914 : Forces 13 101 12 [1,3,0,7,5,0,10,0,9,11,6,2] [] Required := by
  refine advance 3 5 ?_ step288719
  decide +kernel

theorem step125085 : Forces 13 101 11 [1,3,0,7,5,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step198910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198911⟩, True.intro⟩, True.intro⟩, step198912⟩, True.intro⟩, step198913⟩, True.intro⟩, step198914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198915 : Forces 13 101 12 [1,3,0,7,5,0,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198916 : Forces 13 101 12 [1,3,11,7,5,0,0,10,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step368479 : Forces 13 101 14 [1,3,0,7,5,11,0,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368480 : Forces 13 101 14 [1,3,13,7,5,11,0,10,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step368481 : Forces 13 101 14 [1,3,0,7,5,11,13,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step368482 : Forces 13 101 14 [1,3,0,7,5,11,0,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288720 : Forces 13 101 13 [1,3,0,7,5,11,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step368479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368481⟩, True.intro⟩, True.intro⟩, step368482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198917 : Forces 13 101 12 [1,3,0,7,5,11,0,10,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288720
  decide +kernel

theorem step368483 : Forces 13 101 14 [1,3,0,7,5,0,11,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368484 : Forces 13 101 14 [1,3,13,7,5,0,11,10,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step413898 : Forces 13 101 15 [1,3,0,7,5,13,11,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413899 : Forces 13 101 15 [1,3,14,7,5,13,11,10,9,0,6,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step413900 : Forces 13 101 15 [1,3,0,7,5,13,11,10,9,14,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step368485 : Forces 13 101 14 [1,3,0,7,5,13,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step413898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368486 : Forces 13 101 14 [1,3,0,7,5,0,11,10,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step288721 : Forces 13 101 13 [1,3,0,7,5,0,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step368483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368484⟩, True.intro⟩, True.intro⟩, step368485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198918 : Forces 13 101 12 [1,3,0,7,5,0,11,10,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step288721
  decide +kernel

theorem step198919 : Forces 13 101 12 [1,3,0,7,5,0,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step125086 : Forces 13 101 11 [1,3,0,7,5,0,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step198915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198916⟩, True.intro⟩, True.intro⟩, step198917⟩, step198918⟩, True.intro⟩, True.intro⟩, step198919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198920 : Forces 13 101 12 [1,3,0,7,5,0,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step198921 : Forces 13 101 12 [1,3,11,7,5,0,0,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step198922 : Forces 13 101 12 [1,3,0,7,5,11,0,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step368487 : Forces 13 101 14 [1,3,0,7,5,0,11,0,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368488 : Forces 13 101 14 [1,3,13,7,5,0,11,0,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368489 : Forces 13 101 14 [1,3,0,7,5,13,11,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step413901 : Forces 13 101 15 [1,3,0,7,5,0,11,13,9,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413902 : Forces 13 101 15 [1,3,14,7,5,0,11,13,9,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413903 : Forces 13 101 15 [1,3,0,7,5,14,11,13,9,10,6,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step368490 : Forces 13 101 14 [1,3,0,7,5,0,11,13,9,10,6,2] [] Required := by
  refine splitGap ?_ step413901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413902⟩, True.intro⟩, True.intro⟩, step413903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288722 : Forces 13 101 13 [1,3,0,7,5,0,11,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step368487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368488⟩, True.intro⟩, True.intro⟩, step368489⟩, True.intro⟩, step368490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198923 : Forces 13 101 12 [1,3,0,7,5,0,11,0,9,10,6,2] [] Required := by
  refine advance 3 5 ?_ step288722
  decide +kernel

theorem step368491 : Forces 13 101 14 [1,3,0,7,5,0,0,11,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step368492 : Forces 13 101 14 [1,3,13,7,5,0,0,11,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368493 : Forces 13 101 14 [1,3,0,7,5,13,0,11,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step413904 : Forces 13 101 15 [1,3,0,7,5,0,13,11,9,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413905 : Forces 13 101 15 [1,3,14,7,5,0,13,11,9,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413906 : Forces 13 101 15 [1,3,0,7,5,14,13,11,9,10,6,2] [] Required := by
  refine collision 5 7 8 12 27 ?_
  decide +kernel

theorem step368494 : Forces 13 101 14 [1,3,0,7,5,0,13,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step413904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413905⟩, True.intro⟩, True.intro⟩, step413906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288723 : Forces 13 101 13 [1,3,0,7,5,0,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step368491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368492⟩, True.intro⟩, True.intro⟩, step368493⟩, step368494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198924 : Forces 13 101 12 [1,3,0,7,5,0,0,11,9,10,6,2] [] Required := by
  refine advance 3 5 ?_ step288723
  decide +kernel

theorem step125087 : Forces 13 101 11 [1,3,0,7,5,0,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step198920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198921⟩, True.intro⟩, True.intro⟩, step198922⟩, step198923⟩, step198924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68520 : Forces 13 101 10 [1,3,0,7,5,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step125082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125083⟩, True.intro⟩, True.intro⟩, step125084⟩, step125085⟩, step125086⟩, True.intro⟩, step125087⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
