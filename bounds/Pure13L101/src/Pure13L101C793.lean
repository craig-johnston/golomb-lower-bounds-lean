import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31814 : Forces 13 101 9 [1,3,0,5,0,0,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step31815 : Forces 13 101 9 [1,3,8,5,0,0,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325282279a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step123405 : Forces 13 101 11 [1,3,0,5,8,0,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123406 : Forces 13 101 11 [1,3,10,5,8,0,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step197022 : Forces 13 101 12 [1,3,0,5,8,10,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197023 : Forces 13 101 12 [1,3,11,5,8,10,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step286424 : Forces 13 101 13 [1,3,0,5,8,10,11,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286425 : Forces 13 101 13 [1,3,12,5,8,10,11,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286426 : Forces 13 101 13 [1,3,0,5,8,10,11,6,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step286427 : Forces 13 101 13 [1,3,0,5,8,10,11,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step197024 : Forces 13 101 12 [1,3,0,5,8,10,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step286424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286426⟩, step286427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286428 : Forces 13 101 13 [1,3,0,5,8,10,0,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286429 : Forces 13 101 13 [1,3,12,5,8,10,0,6,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286430 : Forces 13 101 13 [1,3,0,5,8,10,12,6,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step286431 : Forces 13 101 13 [1,3,0,5,8,10,0,6,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step197025 : Forces 13 101 12 [1,3,0,5,8,10,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step286428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286430⟩, True.intro⟩, True.intro⟩, step286431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197026 : Forces 13 101 12 [1,3,0,5,8,10,0,6,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step123407 : Forces 13 101 11 [1,3,0,5,8,10,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step197022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197024⟩, True.intro⟩, step197025⟩, step197026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197027 : Forces 13 101 12 [1,3,0,5,8,0,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197028 : Forces 13 101 12 [1,3,11,5,8,0,10,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step286432 : Forces 13 101 13 [1,3,0,5,8,11,10,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286433 : Forces 13 101 13 [1,3,12,5,8,11,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step413118 : Forces 13 101 15 [1,3,0,5,8,11,10,6,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413119 : Forces 13 101 15 [1,3,14,5,8,11,10,6,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step413120 : Forces 13 101 15 [1,3,0,5,8,11,10,6,12,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step366982 : Forces 13 101 14 [1,3,0,5,8,11,10,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step413118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286434 : Forces 13 101 13 [1,3,0,5,8,11,10,6,12,0,7,2] [] Required := by
  refine advance 3 5 ?_ step366982
  decide +kernel

theorem step286435 : Forces 13 101 13 [1,3,0,5,8,11,10,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step197029 : Forces 13 101 12 [1,3,0,5,8,11,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step286432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286434⟩, step286435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286436 : Forces 13 101 13 [1,3,0,5,8,0,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286437 : Forces 13 101 13 [1,3,12,5,8,0,10,6,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step413121 : Forces 13 101 15 [1,3,0,5,8,12,10,6,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413122 : Forces 13 101 15 [1,3,14,5,8,12,10,6,11,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step413123 : Forces 13 101 15 [1,3,0,5,8,12,10,6,11,14,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step366983 : Forces 13 101 14 [1,3,0,5,8,12,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step413121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286438 : Forces 13 101 13 [1,3,0,5,8,12,10,6,11,0,7,2] [] Required := by
  refine advance 3 5 ?_ step366983
  decide +kernel

theorem step413124 : Forces 13 101 15 [1,3,0,5,8,0,10,6,11,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413125 : Forces 13 101 15 [1,3,14,5,8,0,10,6,11,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413126 : Forces 13 101 15 [1,3,0,5,8,14,10,6,11,12,7,2] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step366984 : Forces 13 101 14 [1,3,0,5,8,0,10,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step413124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413125⟩, True.intro⟩, True.intro⟩, step413126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286439 : Forces 13 101 13 [1,3,0,5,8,0,10,6,11,12,7,2] [] Required := by
  refine advance 3 5 ?_ step366984
  decide +kernel

theorem step197030 : Forces 13 101 12 [1,3,0,5,8,0,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step286436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286437⟩, True.intro⟩, True.intro⟩, step286438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286440 : Forces 13 101 13 [1,3,0,5,8,0,10,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286441 : Forces 13 101 13 [1,3,12,5,8,0,10,6,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286442 : Forces 13 101 13 [1,3,0,5,8,12,10,6,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step286443 : Forces 13 101 13 [1,3,0,5,8,0,10,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197031 : Forces 13 101 12 [1,3,0,5,8,0,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step286440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286441⟩, True.intro⟩, True.intro⟩, step286442⟩, True.intro⟩, True.intro⟩, step286443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123408 : Forces 13 101 11 [1,3,0,5,8,0,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step197027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197028⟩, True.intro⟩, True.intro⟩, step197029⟩, True.intro⟩, True.intro⟩, step197030⟩, step197031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197032 : Forces 13 101 12 [1,3,0,5,8,0,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197033 : Forces 13 101 12 [1,3,11,5,8,0,0,6,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step286444 : Forces 13 101 13 [1,3,0,5,8,11,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286445 : Forces 13 101 13 [1,3,12,5,8,11,0,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step413127 : Forces 13 101 15 [1,3,0,5,8,11,12,6,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413128 : Forces 13 101 15 [1,3,14,5,8,11,12,6,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413129 : Forces 13 101 15 [1,3,0,5,8,11,12,6,10,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step366985 : Forces 13 101 14 [1,3,0,5,8,11,12,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step413127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286446 : Forces 13 101 13 [1,3,0,5,8,11,12,6,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step366985
  decide +kernel

theorem step286447 : Forces 13 101 13 [1,3,0,5,8,11,0,6,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step197034 : Forces 13 101 12 [1,3,0,5,8,11,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step286444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286446⟩, True.intro⟩, True.intro⟩, step286447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286448 : Forces 13 101 13 [1,3,0,5,8,0,11,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286449 : Forces 13 101 13 [1,3,12,5,8,0,11,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step413130 : Forces 13 101 15 [1,3,0,5,8,12,11,6,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413131 : Forces 13 101 15 [1,3,14,5,8,12,11,6,10,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step413132 : Forces 13 101 15 [1,3,0,5,8,12,11,6,10,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step366986 : Forces 13 101 14 [1,3,0,5,8,12,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step413130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286450 : Forces 13 101 13 [1,3,0,5,8,12,11,6,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step366986
  decide +kernel

theorem step413133 : Forces 13 101 15 [1,3,0,5,8,0,11,6,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413134 : Forces 13 101 15 [1,3,14,5,8,0,11,6,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413135 : Forces 13 101 15 [1,3,0,5,8,14,11,6,10,12,7,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step366987 : Forces 13 101 14 [1,3,0,5,8,0,11,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step413133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413134⟩, True.intro⟩, True.intro⟩, step413135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286451 : Forces 13 101 13 [1,3,0,5,8,0,11,6,10,12,7,2] [] Required := by
  refine advance 3 5 ?_ step366987
  decide +kernel

theorem step197035 : Forces 13 101 12 [1,3,0,5,8,0,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step286448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286449⟩, True.intro⟩, True.intro⟩, step286450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286452 : Forces 13 101 13 [1,3,0,5,8,0,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step286453 : Forces 13 101 13 [1,3,12,5,8,0,0,6,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286454 : Forces 13 101 13 [1,3,0,5,8,12,0,6,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step286455 : Forces 13 101 13 [1,3,0,5,8,0,12,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197036 : Forces 13 101 12 [1,3,0,5,8,0,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step286452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286453⟩, True.intro⟩, True.intro⟩, step286454⟩, step286455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123409 : Forces 13 101 11 [1,3,0,5,8,0,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step197032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197033⟩, True.intro⟩, True.intro⟩, step197034⟩, step197035⟩, True.intro⟩, True.intro⟩, step197036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197037 : Forces 13 101 12 [1,3,0,5,8,0,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step197038 : Forces 13 101 12 [1,3,11,5,8,0,0,6,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step197039 : Forces 13 101 12 [1,3,0,5,8,11,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step197040 : Forces 13 101 12 [1,3,0,5,8,0,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step197041 : Forces 13 101 12 [1,3,0,5,8,0,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123410 : Forces 13 101 11 [1,3,0,5,8,0,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step197037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197038⟩, True.intro⟩, True.intro⟩, step197039⟩, step197040⟩, True.intro⟩, step197041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67484 : Forces 13 101 10 [1,3,0,5,8,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step123405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123406⟩, True.intro⟩, True.intro⟩, step123407⟩, step123408⟩, True.intro⟩, step123409⟩, step123410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31816 : Forces 13 101 9 [1,3,0,5,8,0,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67484
  decide +kernel

theorem step123411 : Forces 13 101 11 [1,3,0,5,0,8,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123412 : Forces 13 101 11 [1,3,10,5,0,8,0,6,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step197042 : Forces 13 101 12 [1,3,0,5,10,8,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197043 : Forces 13 101 12 [1,3,11,5,10,8,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step286456 : Forces 13 101 13 [1,3,0,5,10,8,11,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286457 : Forces 13 101 13 [1,3,12,5,10,8,11,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286458 : Forces 13 101 13 [1,3,0,5,10,8,11,6,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step286459 : Forces 13 101 13 [1,3,0,5,10,8,11,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step197044 : Forces 13 101 12 [1,3,0,5,10,8,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step286456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286458⟩, step286459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286460 : Forces 13 101 13 [1,3,0,5,10,8,0,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286461 : Forces 13 101 13 [1,3,12,5,10,8,0,6,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286462 : Forces 13 101 13 [1,3,0,5,10,8,12,6,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step286463 : Forces 13 101 13 [1,3,0,5,10,8,0,6,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step197045 : Forces 13 101 12 [1,3,0,5,10,8,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step286460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286462⟩, True.intro⟩, True.intro⟩, step286463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197046 : Forces 13 101 12 [1,3,0,5,10,8,0,6,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step123413 : Forces 13 101 11 [1,3,0,5,10,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step197042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197044⟩, True.intro⟩, step197045⟩, step197046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197047 : Forces 13 101 12 [1,3,0,5,0,8,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step197048 : Forces 13 101 12 [1,3,11,5,0,8,10,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step197049 : Forces 13 101 12 [1,3,0,5,11,8,10,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step286464 : Forces 13 101 13 [1,3,0,5,0,8,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286465 : Forces 13 101 13 [1,3,12,5,0,8,10,6,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286466 : Forces 13 101 13 [1,3,0,5,12,8,10,6,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step366988 : Forces 13 101 14 [1,3,0,5,0,8,10,6,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366989 : Forces 13 101 14 [1,3,13,5,0,8,10,6,11,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366990 : Forces 13 101 14 [1,3,0,5,13,8,10,6,11,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step286467 : Forces 13 101 13 [1,3,0,5,0,8,10,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step366988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366989⟩, True.intro⟩, step366990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197050 : Forces 13 101 12 [1,3,0,5,0,8,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step286464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286465⟩, True.intro⟩, step286466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197051 : Forces 13 101 12 [1,3,0,5,0,8,10,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step123414 : Forces 13 101 11 [1,3,0,5,0,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step197047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197048⟩, True.intro⟩, step197049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197050⟩, step197051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197052 : Forces 13 101 12 [1,3,0,5,0,8,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197053 : Forces 13 101 12 [1,3,11,5,0,8,0,6,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step197054 : Forces 13 101 12 [1,3,0,5,11,8,0,6,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step286468 : Forces 13 101 13 [1,3,0,5,0,8,11,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286469 : Forces 13 101 13 [1,3,12,5,0,8,11,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step286470 : Forces 13 101 13 [1,3,0,5,12,8,11,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step286471 : Forces 13 101 13 [1,3,0,5,0,8,11,6,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step197055 : Forces 13 101 12 [1,3,0,5,0,8,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step286468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286469⟩, True.intro⟩, step286470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286472 : Forces 13 101 13 [1,3,0,5,0,8,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286473 : Forces 13 101 13 [1,3,12,5,0,8,0,6,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286474 : Forces 13 101 13 [1,3,0,5,12,8,0,6,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step286475 : Forces 13 101 13 [1,3,0,5,0,8,12,6,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197056 : Forces 13 101 12 [1,3,0,5,0,8,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step286472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286473⟩, True.intro⟩, step286474⟩, True.intro⟩, step286475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123415 : Forces 13 101 11 [1,3,0,5,0,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step197052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197053⟩, True.intro⟩, step197054⟩, True.intro⟩, step197055⟩, True.intro⟩, True.intro⟩, step197056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197057 : Forces 13 101 12 [1,3,0,5,0,8,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197058 : Forces 13 101 12 [1,3,11,5,0,8,0,6,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step197059 : Forces 13 101 12 [1,3,0,5,11,8,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step197060 : Forces 13 101 12 [1,3,0,5,0,8,11,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step197061 : Forces 13 101 12 [1,3,0,5,0,8,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123416 : Forces 13 101 11 [1,3,0,5,0,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step197057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197058⟩, True.intro⟩, step197059⟩, True.intro⟩, step197060⟩, True.intro⟩, step197061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67485 : Forces 13 101 10 [1,3,0,5,0,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step123411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123412⟩, True.intro⟩, step123413⟩, True.intro⟩, step123414⟩, True.intro⟩, step123415⟩, step123416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31817 : Forces 13 101 9 [1,3,0,5,0,8,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67485
  decide +kernel

theorem step123417 : Forces 13 101 11 [1,3,0,5,0,0,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step123418 : Forces 13 101 11 [1,3,10,5,0,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step197062 : Forces 13 101 12 [1,3,0,5,10,0,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197063 : Forces 13 101 12 [1,3,11,5,10,0,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step286476 : Forces 13 101 13 [1,3,0,5,10,11,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286477 : Forces 13 101 13 [1,3,12,5,10,11,8,6,0,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step286478 : Forces 13 101 13 [1,3,0,5,10,11,8,6,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step286479 : Forces 13 101 13 [1,3,0,5,10,11,8,6,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step197064 : Forces 13 101 12 [1,3,0,5,10,11,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step286476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286478⟩, step286479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286480 : Forces 13 101 13 [1,3,0,5,10,0,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286481 : Forces 13 101 13 [1,3,12,5,10,0,8,6,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step366991 : Forces 13 101 14 [1,3,0,5,10,12,8,6,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366992 : Forces 13 101 14 [1,3,13,5,10,12,8,6,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step366993 : Forces 13 101 14 [1,3,0,5,10,12,8,6,11,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step286482 : Forces 13 101 13 [1,3,0,5,10,12,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step366991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366994 : Forces 13 101 14 [1,3,0,5,10,0,8,6,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step366995 : Forces 13 101 14 [1,3,13,5,10,0,8,6,11,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366996 : Forces 13 101 14 [1,3,0,5,10,13,8,6,11,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step286483 : Forces 13 101 13 [1,3,0,5,10,0,8,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step366994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366995⟩, True.intro⟩, True.intro⟩, step366996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197065 : Forces 13 101 12 [1,3,0,5,10,0,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step286480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286481⟩, True.intro⟩, True.intro⟩, step286482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286484 : Forces 13 101 13 [1,3,0,5,10,0,8,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286485 : Forces 13 101 13 [1,3,12,5,10,0,8,6,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286486 : Forces 13 101 13 [1,3,0,5,10,12,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step286487 : Forces 13 101 13 [1,3,0,5,10,0,8,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197066 : Forces 13 101 12 [1,3,0,5,10,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step286484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286485⟩, True.intro⟩, True.intro⟩, step286486⟩, True.intro⟩, True.intro⟩, step286487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123419 : Forces 13 101 11 [1,3,0,5,10,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step197062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197063⟩, True.intro⟩, True.intro⟩, step197064⟩, True.intro⟩, True.intro⟩, step197065⟩, step197066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197067 : Forces 13 101 12 [1,3,0,5,0,10,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step197068 : Forces 13 101 12 [1,3,11,5,0,10,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step286488 : Forces 13 101 13 [1,3,0,5,11,10,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286489 : Forces 13 101 13 [1,3,12,5,11,10,8,6,0,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step286490 : Forces 13 101 13 [1,3,0,5,11,10,8,6,12,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step286491 : Forces 13 101 13 [1,3,0,5,11,10,8,6,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step197069 : Forces 13 101 12 [1,3,0,5,11,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step286488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286490⟩, step286491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286492 : Forces 13 101 13 [1,3,0,5,0,10,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286493 : Forces 13 101 13 [1,3,12,5,0,10,8,6,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286494 : Forces 13 101 13 [1,3,0,5,12,10,8,6,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step366997 : Forces 13 101 14 [1,3,0,5,0,10,8,6,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366998 : Forces 13 101 14 [1,3,13,5,0,10,8,6,11,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366999 : Forces 13 101 14 [1,3,0,5,13,10,8,6,11,12,7,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step286495 : Forces 13 101 13 [1,3,0,5,0,10,8,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step366997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366998⟩, True.intro⟩, step366999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197070 : Forces 13 101 12 [1,3,0,5,0,10,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step286492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286493⟩, True.intro⟩, step286494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197071 : Forces 13 101 12 [1,3,0,5,0,10,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step123420 : Forces 13 101 11 [1,3,0,5,0,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step197067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197068⟩, True.intro⟩, step197069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197070⟩, step197071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197072 : Forces 13 101 12 [1,3,0,5,0,0,8,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197073 : Forces 13 101 12 [1,3,11,5,0,0,8,6,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step197074 : Forces 13 101 12 [1,3,0,5,11,0,8,6,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step286496 : Forces 13 101 13 [1,3,0,5,0,11,8,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286497 : Forces 13 101 13 [1,3,12,5,0,11,8,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step367000 : Forces 13 101 14 [1,3,0,5,12,11,8,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367001 : Forces 13 101 14 [1,3,13,5,12,11,8,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367002 : Forces 13 101 14 [1,3,0,5,12,11,8,6,10,13,7,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step286498 : Forces 13 101 13 [1,3,0,5,12,11,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step367000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286499 : Forces 13 101 13 [1,3,0,5,0,11,8,6,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step197075 : Forces 13 101 12 [1,3,0,5,0,11,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step286496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286497⟩, True.intro⟩, step286498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286500 : Forces 13 101 13 [1,3,0,5,0,0,8,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step286501 : Forces 13 101 13 [1,3,12,5,0,0,8,6,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286502 : Forces 13 101 13 [1,3,0,5,12,0,8,6,10,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step286503 : Forces 13 101 13 [1,3,0,5,0,12,8,6,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197076 : Forces 13 101 12 [1,3,0,5,0,0,8,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step286500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286501⟩, True.intro⟩, step286502⟩, step286503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123421 : Forces 13 101 11 [1,3,0,5,0,0,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step197072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197073⟩, True.intro⟩, step197074⟩, step197075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197077 : Forces 13 101 12 [1,3,0,5,0,0,8,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step197078 : Forces 13 101 12 [1,3,11,5,0,0,8,6,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step286504 : Forces 13 101 13 [1,3,0,5,11,0,8,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286505 : Forces 13 101 13 [1,3,12,5,11,0,8,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step367003 : Forces 13 101 14 [1,3,0,5,11,12,8,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367004 : Forces 13 101 14 [1,3,13,5,11,12,8,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367005 : Forces 13 101 14 [1,3,0,5,11,12,8,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step286506 : Forces 13 101 13 [1,3,0,5,11,12,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step367003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367006 : Forces 13 101 14 [1,3,0,5,11,0,8,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step367007 : Forces 13 101 14 [1,3,13,5,11,0,8,6,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367008 : Forces 13 101 14 [1,3,0,5,11,13,8,6,12,10,7,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step286507 : Forces 13 101 13 [1,3,0,5,11,0,8,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step367006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367007⟩, True.intro⟩, True.intro⟩, step367008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197079 : Forces 13 101 12 [1,3,0,5,11,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step286504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286505⟩, True.intro⟩, True.intro⟩, step286506⟩, True.intro⟩, True.intro⟩, step286507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197080 : Forces 13 101 12 [1,3,0,5,0,11,8,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step197081 : Forces 13 101 12 [1,3,0,5,0,0,8,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123422 : Forces 13 101 11 [1,3,0,5,0,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step197077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197078⟩, True.intro⟩, step197079⟩, step197080⟩, True.intro⟩, True.intro⟩, step197081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67486 : Forces 13 101 10 [1,3,0,5,0,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step123417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123418⟩, True.intro⟩, step123419⟩, step123420⟩, True.intro⟩, True.intro⟩, step123421⟩, step123422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31818 : Forces 13 101 9 [1,3,0,5,0,0,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67486
  decide +kernel

theorem step123423 : Forces 13 101 11 [1,3,0,5,0,0,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step123424 : Forces 13 101 11 [1,3,10,5,0,0,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step197082 : Forces 13 101 12 [1,3,0,5,10,0,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197083 : Forces 13 101 12 [1,3,11,5,10,0,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step286508 : Forces 13 101 13 [1,3,0,5,10,11,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286509 : Forces 13 101 13 [1,3,12,5,10,11,0,6,8,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step286510 : Forces 13 101 13 [1,3,0,5,10,11,12,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step286511 : Forces 13 101 13 [1,3,0,5,10,11,0,6,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step197084 : Forces 13 101 12 [1,3,0,5,10,11,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step286508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286510⟩, True.intro⟩, True.intro⟩, step286511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286512 : Forces 13 101 13 [1,3,0,5,10,0,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286513 : Forces 13 101 13 [1,3,12,5,10,0,11,6,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step367009 : Forces 13 101 14 [1,3,0,5,10,12,11,6,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367010 : Forces 13 101 14 [1,3,13,5,10,12,11,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step367011 : Forces 13 101 14 [1,3,0,5,10,12,11,6,8,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step286514 : Forces 13 101 13 [1,3,0,5,10,12,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step367009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286515 : Forces 13 101 13 [1,3,0,5,10,0,11,6,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step197085 : Forces 13 101 12 [1,3,0,5,10,0,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step286512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286513⟩, True.intro⟩, True.intro⟩, step286514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286516 : Forces 13 101 13 [1,3,0,5,10,0,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step286517 : Forces 13 101 13 [1,3,12,5,10,0,0,6,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step367012 : Forces 13 101 14 [1,3,0,5,10,12,0,6,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367013 : Forces 13 101 14 [1,3,13,5,10,12,0,6,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step367014 : Forces 13 101 14 [1,3,0,5,10,12,13,6,8,11,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step286518 : Forces 13 101 13 [1,3,0,5,10,12,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step367012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286519 : Forces 13 101 13 [1,3,0,5,10,0,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197086 : Forces 13 101 12 [1,3,0,5,10,0,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step286516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286517⟩, True.intro⟩, True.intro⟩, step286518⟩, step286519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123425 : Forces 13 101 11 [1,3,0,5,10,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step197082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197083⟩, True.intro⟩, True.intro⟩, step197084⟩, step197085⟩, True.intro⟩, True.intro⟩, step197086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197087 : Forces 13 101 12 [1,3,0,5,0,10,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197088 : Forces 13 101 12 [1,3,11,5,0,10,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step286520 : Forces 13 101 13 [1,3,0,5,11,10,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286521 : Forces 13 101 13 [1,3,12,5,11,10,0,6,8,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step286522 : Forces 13 101 13 [1,3,0,5,11,10,12,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step286523 : Forces 13 101 13 [1,3,0,5,11,10,0,6,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step197089 : Forces 13 101 12 [1,3,0,5,11,10,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step286520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286522⟩, True.intro⟩, True.intro⟩, step286523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286524 : Forces 13 101 13 [1,3,0,5,0,10,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286525 : Forces 13 101 13 [1,3,12,5,0,10,11,6,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286526 : Forces 13 101 13 [1,3,0,5,12,10,11,6,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step286527 : Forces 13 101 13 [1,3,0,5,0,10,11,6,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step197090 : Forces 13 101 12 [1,3,0,5,0,10,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step286524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286525⟩, True.intro⟩, step286526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286528 : Forces 13 101 13 [1,3,0,5,0,10,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286529 : Forces 13 101 13 [1,3,12,5,0,10,0,6,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step367015 : Forces 13 101 14 [1,3,0,5,12,10,0,6,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367016 : Forces 13 101 14 [1,3,13,5,12,10,0,6,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step367017 : Forces 13 101 14 [1,3,0,5,12,10,13,6,8,11,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step286530 : Forces 13 101 13 [1,3,0,5,12,10,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step367015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286531 : Forces 13 101 13 [1,3,0,5,0,10,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197091 : Forces 13 101 12 [1,3,0,5,0,10,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step286528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286529⟩, True.intro⟩, step286530⟩, True.intro⟩, step286531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123426 : Forces 13 101 11 [1,3,0,5,0,10,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step197087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197088⟩, True.intro⟩, step197089⟩, True.intro⟩, step197090⟩, True.intro⟩, True.intro⟩, step197091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197092 : Forces 13 101 12 [1,3,0,5,0,0,10,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197093 : Forces 13 101 12 [1,3,11,5,0,0,10,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step197094 : Forces 13 101 12 [1,3,0,5,11,0,10,6,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step286532 : Forces 13 101 13 [1,3,0,5,0,11,10,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286533 : Forces 13 101 13 [1,3,12,5,0,11,10,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step367018 : Forces 13 101 14 [1,3,0,5,12,11,10,6,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367019 : Forces 13 101 14 [1,3,13,5,12,11,10,6,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step367020 : Forces 13 101 14 [1,3,0,5,12,11,10,6,8,13,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step286534 : Forces 13 101 13 [1,3,0,5,12,11,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step367018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286535 : Forces 13 101 13 [1,3,0,5,0,11,10,6,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step197095 : Forces 13 101 12 [1,3,0,5,0,11,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step286532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286533⟩, True.intro⟩, step286534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197096 : Forces 13 101 12 [1,3,0,5,0,0,10,6,8,11,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step123427 : Forces 13 101 11 [1,3,0,5,0,0,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step197092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197093⟩, True.intro⟩, step197094⟩, step197095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123428 : Forces 13 101 11 [1,3,0,5,0,0,0,6,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step67487 : Forces 13 101 10 [1,3,0,5,0,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step123423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123424⟩, True.intro⟩, step123425⟩, step123426⟩, step123427⟩, True.intro⟩, True.intro⟩, step123428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31819 : Forces 13 101 9 [1,3,0,5,0,0,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67487
  decide +kernel

theorem step123429 : Forces 13 101 11 [1,3,0,5,0,0,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step123430 : Forces 13 101 11 [1,3,10,5,0,0,0,6,0,8,7,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123431 : Forces 13 101 11 [1,3,0,5,10,0,0,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step197097 : Forces 13 101 12 [1,3,0,5,0,10,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197098 : Forces 13 101 12 [1,3,11,5,0,10,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step286536 : Forces 13 101 13 [1,3,0,5,11,10,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step286537 : Forces 13 101 13 [1,3,12,5,11,10,0,6,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step367021 : Forces 13 101 14 [1,3,0,5,11,10,12,6,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367022 : Forces 13 101 14 [1,3,13,5,11,10,12,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367023 : Forces 13 101 14 [1,3,0,5,11,10,12,6,13,8,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step286538 : Forces 13 101 13 [1,3,0,5,11,10,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step367021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286539 : Forces 13 101 13 [1,3,0,5,11,10,0,6,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step197099 : Forces 13 101 12 [1,3,0,5,11,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step286536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286538⟩, True.intro⟩, step286539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197100 : Forces 13 101 12 [1,3,0,5,0,10,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step197101 : Forces 13 101 12 [1,3,0,5,0,10,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step123432 : Forces 13 101 11 [1,3,0,5,0,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step197097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197098⟩, True.intro⟩, step197099⟩, True.intro⟩, step197100⟩, True.intro⟩, step197101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197102 : Forces 13 101 12 [1,3,0,5,0,0,10,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step197103 : Forces 13 101 12 [1,3,11,5,0,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step197104 : Forces 13 101 12 [1,3,0,5,11,0,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step286540 : Forces 13 101 13 [1,3,0,5,0,11,10,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286541 : Forces 13 101 13 [1,3,12,5,0,11,10,6,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286542 : Forces 13 101 13 [1,3,0,5,12,11,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step286543 : Forces 13 101 13 [1,3,0,5,0,11,10,6,12,8,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step197105 : Forces 13 101 12 [1,3,0,5,0,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step286540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286541⟩, True.intro⟩, step286542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197106 : Forces 13 101 12 [1,3,0,5,0,0,10,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step123433 : Forces 13 101 11 [1,3,0,5,0,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step197102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197103⟩, True.intro⟩, step197104⟩, step197105⟩, True.intro⟩, True.intro⟩, step197106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123434 : Forces 13 101 11 [1,3,0,5,0,0,0,6,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step67488 : Forces 13 101 10 [1,3,0,5,0,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step123429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123430⟩, True.intro⟩, step123431⟩, step123432⟩, step123433⟩, True.intro⟩, step123434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31820 : Forces 13 101 9 [1,3,0,5,0,0,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step67488
  decide +kernel

theorem step14362 : Forces 13 101 8 [1,3,0,5,0,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step31814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31815⟩, True.intro⟩, step31816⟩, step31817⟩, step31818⟩, True.intro⟩, step31819⟩, step31820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14363 : Forces 13 101 8 [1,3,0,5,0,0,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step14364 : Forces 13 101 8 [1,3,7,5,0,0,0,0,6,0,0,2] [] Required := by
  refine priced 10000 [(238,p 0xcb2629255344f1ca40e51862883142),(476,p 0xcb2629255344d18a40a51852882942),(715,p 0x1964a5249a279a2948),(714,p 0x65529492679e294a),(714,p 0x19294a2679e294a)] ?_
  decide +kernel

end Pure13L101
