import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32832 : Forces 13 101 9 [1,3,0,6,0,0,0,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step32833 : Forces 13 101 9 [1,3,8,6,0,0,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325282279a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step128022 : Forces 13 101 11 [1,3,0,6,8,0,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step128023 : Forces 13 101 11 [1,3,10,6,8,0,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step202458 : Forces 13 101 12 [1,3,0,6,8,10,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202459 : Forces 13 101 12 [1,3,11,6,8,10,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step292958 : Forces 13 101 13 [1,3,0,6,8,10,11,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292959 : Forces 13 101 13 [1,3,12,6,8,10,11,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371522 : Forces 13 101 14 [1,3,0,6,8,10,11,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371523 : Forces 13 101 14 [1,3,13,6,8,10,11,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371524 : Forces 13 101 14 [1,3,0,6,8,10,11,5,12,13,7,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step292960 : Forces 13 101 13 [1,3,0,6,8,10,11,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step371522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292961 : Forces 13 101 13 [1,3,0,6,8,10,11,5,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step202460 : Forces 13 101 12 [1,3,0,6,8,10,11,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step292958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292960⟩, step292961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292962 : Forces 13 101 13 [1,3,0,6,8,10,0,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step292963 : Forces 13 101 13 [1,3,12,6,8,10,0,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step371525 : Forces 13 101 14 [1,3,0,6,8,10,12,5,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371526 : Forces 13 101 14 [1,3,13,6,8,10,12,5,11,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step371527 : Forces 13 101 14 [1,3,0,6,8,10,12,5,11,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step292964 : Forces 13 101 13 [1,3,0,6,8,10,12,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step371525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371528 : Forces 13 101 14 [1,3,0,6,8,10,0,5,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371529 : Forces 13 101 14 [1,3,13,6,8,10,0,5,11,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step371530 : Forces 13 101 14 [1,3,0,6,8,10,13,5,11,12,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step292965 : Forces 13 101 13 [1,3,0,6,8,10,0,5,11,12,7,2] [] Required := by
  refine splitGap ?_ step371528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202461 : Forces 13 101 12 [1,3,0,6,8,10,0,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step292962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292964⟩, True.intro⟩, True.intro⟩, step292965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202462 : Forces 13 101 12 [1,3,0,6,8,10,0,5,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step128024 : Forces 13 101 11 [1,3,0,6,8,10,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202460⟩, True.intro⟩, step202461⟩, step202462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202463 : Forces 13 101 12 [1,3,0,6,8,0,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202464 : Forces 13 101 12 [1,3,11,6,8,0,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292966 : Forces 13 101 13 [1,3,0,6,8,11,10,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292967 : Forces 13 101 13 [1,3,12,6,8,11,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step371531 : Forces 13 101 14 [1,3,0,6,8,11,10,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371532 : Forces 13 101 14 [1,3,13,6,8,11,10,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371533 : Forces 13 101 14 [1,3,0,6,8,11,10,5,12,13,7,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step292968 : Forces 13 101 13 [1,3,0,6,8,11,10,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step371531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292969 : Forces 13 101 13 [1,3,0,6,8,11,10,5,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step202465 : Forces 13 101 12 [1,3,0,6,8,11,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step292966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292968⟩, step292969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292970 : Forces 13 101 13 [1,3,0,6,8,0,10,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292971 : Forces 13 101 13 [1,3,12,6,8,0,10,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step292972 : Forces 13 101 13 [1,3,0,6,8,12,10,5,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step371534 : Forces 13 101 14 [1,3,0,6,8,0,10,5,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step371535 : Forces 13 101 14 [1,3,13,6,8,0,10,5,11,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step371536 : Forces 13 101 14 [1,3,0,6,8,13,10,5,11,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step292973 : Forces 13 101 13 [1,3,0,6,8,0,10,5,11,12,7,2] [] Required := by
  refine splitGap ?_ step371534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371535⟩, True.intro⟩, True.intro⟩, step371536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202466 : Forces 13 101 12 [1,3,0,6,8,0,10,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step292970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292971⟩, True.intro⟩, True.intro⟩, step292972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292974 : Forces 13 101 13 [1,3,0,6,8,0,10,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292975 : Forces 13 101 13 [1,3,12,6,8,0,10,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step292976 : Forces 13 101 13 [1,3,0,6,8,12,10,5,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step371537 : Forces 13 101 14 [1,3,0,6,8,0,10,5,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step371538 : Forces 13 101 14 [1,3,13,6,8,0,10,5,12,11,7,2] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step371539 : Forces 13 101 14 [1,3,0,6,8,13,10,5,12,11,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step292977 : Forces 13 101 13 [1,3,0,6,8,0,10,5,12,11,7,2] [] Required := by
  refine splitGap ?_ step371537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371538⟩, True.intro⟩, True.intro⟩, step371539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202467 : Forces 13 101 12 [1,3,0,6,8,0,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step292974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292975⟩, True.intro⟩, True.intro⟩, step292976⟩, True.intro⟩, True.intro⟩, step292977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128025 : Forces 13 101 11 [1,3,0,6,8,0,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202464⟩, True.intro⟩, True.intro⟩, step202465⟩, True.intro⟩, True.intro⟩, step202466⟩, step202467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202468 : Forces 13 101 12 [1,3,0,6,8,0,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step202469 : Forces 13 101 12 [1,3,11,6,8,0,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step292978 : Forces 13 101 13 [1,3,0,6,8,11,0,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step292979 : Forces 13 101 13 [1,3,12,6,8,11,0,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step371540 : Forces 13 101 14 [1,3,0,6,8,11,12,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371541 : Forces 13 101 14 [1,3,13,6,8,11,12,5,10,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step371542 : Forces 13 101 14 [1,3,0,6,8,11,12,5,10,13,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step292980 : Forces 13 101 13 [1,3,0,6,8,11,12,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step371540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292981 : Forces 13 101 13 [1,3,0,6,8,11,0,5,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step202470 : Forces 13 101 12 [1,3,0,6,8,11,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step292978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292980⟩, True.intro⟩, True.intro⟩, step292981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292982 : Forces 13 101 13 [1,3,0,6,8,0,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292983 : Forces 13 101 13 [1,3,12,6,8,0,11,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step292984 : Forces 13 101 13 [1,3,0,6,8,12,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step292985 : Forces 13 101 13 [1,3,0,6,8,0,11,5,10,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step202471 : Forces 13 101 12 [1,3,0,6,8,0,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step292982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292983⟩, True.intro⟩, True.intro⟩, step292984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292986 : Forces 13 101 13 [1,3,0,6,8,0,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step292987 : Forces 13 101 13 [1,3,12,6,8,0,0,5,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step292988 : Forces 13 101 13 [1,3,0,6,8,12,0,5,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step292989 : Forces 13 101 13 [1,3,0,6,8,0,12,5,10,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step202472 : Forces 13 101 12 [1,3,0,6,8,0,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step292986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292987⟩, True.intro⟩, True.intro⟩, step292988⟩, step292989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128026 : Forces 13 101 11 [1,3,0,6,8,0,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step202468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202469⟩, True.intro⟩, True.intro⟩, step202470⟩, step202471⟩, True.intro⟩, True.intro⟩, step202472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202473 : Forces 13 101 12 [1,3,0,6,8,0,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step202474 : Forces 13 101 12 [1,3,11,6,8,0,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step202475 : Forces 13 101 12 [1,3,0,6,8,11,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292990 : Forces 13 101 13 [1,3,0,6,8,0,11,5,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292991 : Forces 13 101 13 [1,3,12,6,8,0,11,5,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371543 : Forces 13 101 14 [1,3,0,6,8,12,11,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371544 : Forces 13 101 14 [1,3,13,6,8,12,11,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step371545 : Forces 13 101 14 [1,3,0,6,8,12,11,5,13,10,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step292992 : Forces 13 101 13 [1,3,0,6,8,12,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step371543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292993 : Forces 13 101 13 [1,3,0,6,8,0,11,5,12,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202476 : Forces 13 101 12 [1,3,0,6,8,0,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step292990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292991⟩, True.intro⟩, True.intro⟩, step292992⟩, True.intro⟩, True.intro⟩, step292993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292994 : Forces 13 101 13 [1,3,0,6,8,0,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step292995 : Forces 13 101 13 [1,3,12,6,8,0,0,5,11,10,7,2] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step292996 : Forces 13 101 13 [1,3,0,6,8,12,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step292997 : Forces 13 101 13 [1,3,0,6,8,0,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202477 : Forces 13 101 12 [1,3,0,6,8,0,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step292994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292995⟩, True.intro⟩, True.intro⟩, step292996⟩, step292997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128027 : Forces 13 101 11 [1,3,0,6,8,0,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step202473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202474⟩, True.intro⟩, True.intro⟩, step202475⟩, step202476⟩, True.intro⟩, step202477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70393 : Forces 13 101 10 [1,3,0,6,8,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128023⟩, True.intro⟩, True.intro⟩, step128024⟩, step128025⟩, True.intro⟩, step128026⟩, step128027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32834 : Forces 13 101 9 [1,3,0,6,8,0,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70393
  decide +kernel

theorem step128028 : Forces 13 101 11 [1,3,0,6,0,8,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128029 : Forces 13 101 11 [1,3,10,6,0,8,0,5,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step202478 : Forces 13 101 12 [1,3,0,6,10,8,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202479 : Forces 13 101 12 [1,3,11,6,10,8,0,5,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step202480 : Forces 13 101 12 [1,3,0,6,10,8,11,5,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step202481 : Forces 13 101 12 [1,3,0,6,10,8,0,5,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step202482 : Forces 13 101 12 [1,3,0,6,10,8,0,5,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step128030 : Forces 13 101 11 [1,3,0,6,10,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202480⟩, True.intro⟩, step202481⟩, step202482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202483 : Forces 13 101 12 [1,3,0,6,0,8,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202484 : Forces 13 101 12 [1,3,11,6,0,8,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292998 : Forces 13 101 13 [1,3,0,6,11,8,10,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292999 : Forces 13 101 13 [1,3,12,6,11,8,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293000 : Forces 13 101 13 [1,3,0,6,11,8,10,5,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step293001 : Forces 13 101 13 [1,3,0,6,11,8,10,5,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step202485 : Forces 13 101 12 [1,3,0,6,11,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step292998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293000⟩, step293001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293002 : Forces 13 101 13 [1,3,0,6,0,8,10,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293003 : Forces 13 101 13 [1,3,12,6,0,8,10,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293004 : Forces 13 101 13 [1,3,0,6,12,8,10,5,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step293005 : Forces 13 101 13 [1,3,0,6,0,8,10,5,11,12,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step202486 : Forces 13 101 12 [1,3,0,6,0,8,10,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step293002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293003⟩, True.intro⟩, step293004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202487 : Forces 13 101 12 [1,3,0,6,0,8,10,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step128031 : Forces 13 101 11 [1,3,0,6,0,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202484⟩, True.intro⟩, step202485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202486⟩, step202487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202488 : Forces 13 101 12 [1,3,0,6,0,8,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202489 : Forces 13 101 12 [1,3,11,6,0,8,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293006 : Forces 13 101 13 [1,3,0,6,11,8,0,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293007 : Forces 13 101 13 [1,3,12,6,11,8,0,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293008 : Forces 13 101 13 [1,3,0,6,11,8,12,5,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step293009 : Forces 13 101 13 [1,3,0,6,11,8,0,5,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step202490 : Forces 13 101 12 [1,3,0,6,11,8,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293008⟩, True.intro⟩, True.intro⟩, step293009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293010 : Forces 13 101 13 [1,3,0,6,0,8,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293011 : Forces 13 101 13 [1,3,12,6,0,8,11,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293012 : Forces 13 101 13 [1,3,0,6,12,8,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step293013 : Forces 13 101 13 [1,3,0,6,0,8,11,5,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step202491 : Forces 13 101 12 [1,3,0,6,0,8,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293011⟩, True.intro⟩, step293012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293014 : Forces 13 101 13 [1,3,0,6,0,8,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293015 : Forces 13 101 13 [1,3,12,6,0,8,0,5,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step293016 : Forces 13 101 13 [1,3,0,6,12,8,0,5,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step293017 : Forces 13 101 13 [1,3,0,6,0,8,12,5,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step202492 : Forces 13 101 12 [1,3,0,6,0,8,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step293014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293015⟩, True.intro⟩, step293016⟩, True.intro⟩, step293017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128032 : Forces 13 101 11 [1,3,0,6,0,8,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step202488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202489⟩, True.intro⟩, step202490⟩, True.intro⟩, step202491⟩, True.intro⟩, True.intro⟩, step202492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202493 : Forces 13 101 12 [1,3,0,6,0,8,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202494 : Forces 13 101 12 [1,3,11,6,0,8,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step202495 : Forces 13 101 12 [1,3,0,6,11,8,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step202496 : Forces 13 101 12 [1,3,0,6,0,8,11,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step293018 : Forces 13 101 13 [1,3,0,6,0,8,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293019 : Forces 13 101 13 [1,3,12,6,0,8,0,5,11,10,7,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step293020 : Forces 13 101 13 [1,3,0,6,12,8,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step293021 : Forces 13 101 13 [1,3,0,6,0,8,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202497 : Forces 13 101 12 [1,3,0,6,0,8,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step293018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293019⟩, True.intro⟩, step293020⟩, True.intro⟩, step293021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128033 : Forces 13 101 11 [1,3,0,6,0,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step202493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202494⟩, True.intro⟩, step202495⟩, True.intro⟩, step202496⟩, True.intro⟩, step202497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70394 : Forces 13 101 10 [1,3,0,6,0,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128029⟩, True.intro⟩, step128030⟩, True.intro⟩, step128031⟩, True.intro⟩, step128032⟩, step128033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32835 : Forces 13 101 9 [1,3,0,6,0,8,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70394
  decide +kernel

theorem step128034 : Forces 13 101 11 [1,3,0,6,0,0,8,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step128035 : Forces 13 101 11 [1,3,10,6,0,0,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step202498 : Forces 13 101 12 [1,3,0,6,10,0,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202499 : Forces 13 101 12 [1,3,11,6,10,0,8,5,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0xcaa4a50252722398a),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step293022 : Forces 13 101 13 [1,3,0,6,10,11,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293023 : Forces 13 101 13 [1,3,12,6,10,11,8,5,0,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step415341 : Forces 13 101 15 [1,3,0,6,10,11,8,5,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415342 : Forces 13 101 15 [1,3,14,6,10,11,8,5,12,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step415343 : Forces 13 101 15 [1,3,0,6,10,11,8,5,12,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step371546 : Forces 13 101 14 [1,3,0,6,10,11,8,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step415341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293024 : Forces 13 101 13 [1,3,0,6,10,11,8,5,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step371546
  decide +kernel

theorem step293025 : Forces 13 101 13 [1,3,0,6,10,11,8,5,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step202500 : Forces 13 101 12 [1,3,0,6,10,11,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293024⟩, step293025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202501 : Forces 13 101 12 [1,3,0,6,10,0,8,5,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step293026 : Forces 13 101 13 [1,3,0,6,10,0,8,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293027 : Forces 13 101 13 [1,3,12,6,10,0,8,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step293028 : Forces 13 101 13 [1,3,0,6,10,12,8,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step415344 : Forces 13 101 15 [1,3,0,6,10,0,8,5,12,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415345 : Forces 13 101 15 [1,3,14,6,10,0,8,5,12,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step415346 : Forces 13 101 15 [1,3,0,6,10,14,8,5,12,11,7,2] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step371547 : Forces 13 101 14 [1,3,0,6,10,0,8,5,12,11,7,2] [] Required := by
  refine splitGap ?_ step415344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415345⟩, True.intro⟩, True.intro⟩, step415346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293029 : Forces 13 101 13 [1,3,0,6,10,0,8,5,12,11,7,2] [] Required := by
  refine advance 6 8 ?_ step371547
  decide +kernel

theorem step202502 : Forces 13 101 12 [1,3,0,6,10,0,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step293026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293027⟩, True.intro⟩, True.intro⟩, step293028⟩, True.intro⟩, True.intro⟩, step293029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128036 : Forces 13 101 11 [1,3,0,6,10,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202499⟩, True.intro⟩, True.intro⟩, step202500⟩, True.intro⟩, True.intro⟩, step202501⟩, step202502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202503 : Forces 13 101 12 [1,3,0,6,0,10,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202504 : Forces 13 101 12 [1,3,11,6,0,10,8,5,0,0,7,2] [] Required := by
  refine priced 9 [(2,p 0xca64a5025271e2948),(1,p 0x32992940949c294a)] ?_
  decide +kernel

theorem step293030 : Forces 13 101 13 [1,3,0,6,11,10,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293031 : Forces 13 101 13 [1,3,12,6,11,10,8,5,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step293032 : Forces 13 101 13 [1,3,0,6,11,10,8,5,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step293033 : Forces 13 101 13 [1,3,0,6,11,10,8,5,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step202505 : Forces 13 101 12 [1,3,0,6,11,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293032⟩, step293033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293034 : Forces 13 101 13 [1,3,0,6,0,10,8,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293035 : Forces 13 101 13 [1,3,12,6,0,10,8,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293036 : Forces 13 101 13 [1,3,0,6,12,10,8,5,11,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step293037 : Forces 13 101 13 [1,3,0,6,0,10,8,5,11,12,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step202506 : Forces 13 101 12 [1,3,0,6,0,10,8,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step293034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293035⟩, True.intro⟩, step293036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202507 : Forces 13 101 12 [1,3,0,6,0,10,8,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step128037 : Forces 13 101 11 [1,3,0,6,0,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202504⟩, True.intro⟩, step202505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202506⟩, step202507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202508 : Forces 13 101 12 [1,3,0,6,0,0,8,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step202509 : Forces 13 101 12 [1,3,11,6,0,0,8,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293038 : Forces 13 101 13 [1,3,0,6,11,0,8,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293039 : Forces 13 101 13 [1,3,12,6,11,0,8,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293040 : Forces 13 101 13 [1,3,0,6,11,12,8,5,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step293041 : Forces 13 101 13 [1,3,0,6,11,0,8,5,10,12,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202510 : Forces 13 101 12 [1,3,0,6,11,0,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293039⟩, True.intro⟩, True.intro⟩, step293040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293042 : Forces 13 101 13 [1,3,0,6,0,11,8,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293043 : Forces 13 101 13 [1,3,12,6,0,11,8,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293044 : Forces 13 101 13 [1,3,0,6,12,11,8,5,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step293045 : Forces 13 101 13 [1,3,0,6,0,11,8,5,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step202511 : Forces 13 101 12 [1,3,0,6,0,11,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293043⟩, True.intro⟩, step293044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202512 : Forces 13 101 12 [1,3,0,6,0,0,8,5,10,11,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step128038 : Forces 13 101 11 [1,3,0,6,0,0,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step202508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202509⟩, True.intro⟩, step202510⟩, step202511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202513 : Forces 13 101 12 [1,3,0,6,0,0,8,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step202514 : Forces 13 101 12 [1,3,11,6,0,0,8,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step202515 : Forces 13 101 12 [1,3,0,6,11,0,8,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step202516 : Forces 13 101 12 [1,3,0,6,0,11,8,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step202517 : Forces 13 101 12 [1,3,0,6,0,0,8,5,11,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step128039 : Forces 13 101 11 [1,3,0,6,0,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step202513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202514⟩, True.intro⟩, step202515⟩, step202516⟩, True.intro⟩, True.intro⟩, step202517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70395 : Forces 13 101 10 [1,3,0,6,0,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128035⟩, True.intro⟩, step128036⟩, step128037⟩, True.intro⟩, True.intro⟩, step128038⟩, step128039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32836 : Forces 13 101 9 [1,3,0,6,0,0,8,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70395
  decide +kernel

theorem step128040 : Forces 13 101 11 [1,3,0,6,0,0,0,5,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step128041 : Forces 13 101 11 [1,3,10,6,0,0,0,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step202518 : Forces 13 101 12 [1,3,0,6,10,0,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step202519 : Forces 13 101 12 [1,3,11,6,10,0,0,5,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step293046 : Forces 13 101 13 [1,3,0,6,10,11,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293047 : Forces 13 101 13 [1,3,12,6,10,11,0,5,8,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step415347 : Forces 13 101 15 [1,3,0,6,10,11,12,5,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415348 : Forces 13 101 15 [1,3,14,6,10,11,12,5,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415349 : Forces 13 101 15 [1,3,0,6,10,11,12,5,8,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step371548 : Forces 13 101 14 [1,3,0,6,10,11,12,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step415347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293048 : Forces 13 101 13 [1,3,0,6,10,11,12,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step371548
  decide +kernel

theorem step293049 : Forces 13 101 13 [1,3,0,6,10,11,0,5,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step202520 : Forces 13 101 12 [1,3,0,6,10,11,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293048⟩, True.intro⟩, True.intro⟩, step293049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202521 : Forces 13 101 12 [1,3,0,6,10,0,11,5,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step293050 : Forces 13 101 13 [1,3,0,6,10,0,0,5,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step293051 : Forces 13 101 13 [1,3,12,6,10,0,0,5,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step293052 : Forces 13 101 13 [1,3,0,6,10,12,0,5,8,11,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step293053 : Forces 13 101 13 [1,3,0,6,10,0,12,5,8,11,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202522 : Forces 13 101 12 [1,3,0,6,10,0,0,5,8,11,7,2] [] Required := by
  refine splitGap ?_ step293050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293051⟩, True.intro⟩, True.intro⟩, step293052⟩, step293053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128042 : Forces 13 101 11 [1,3,0,6,10,0,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step202518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202519⟩, True.intro⟩, True.intro⟩, step202520⟩, step202521⟩, True.intro⟩, True.intro⟩, step202522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202523 : Forces 13 101 12 [1,3,0,6,0,10,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293054 : Forces 13 101 13 [1,3,11,6,0,10,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step293055 : Forces 13 101 13 [1,3,11,6,12,10,0,5,8,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520992730839439c8),(741,p 0x64c52462904c939839ca),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step293056 : Forces 13 101 13 [1,3,11,6,0,10,12,5,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step293057 : Forces 13 101 13 [1,3,11,6,0,10,0,5,8,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step202524 : Forces 13 101 12 [1,3,11,6,0,10,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293055⟩, True.intro⟩, step293056⟩, True.intro⟩, True.intro⟩, step293057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293058 : Forces 13 101 13 [1,3,0,6,11,10,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293059 : Forces 13 101 13 [1,3,12,6,11,10,0,5,8,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step293060 : Forces 13 101 13 [1,3,0,6,11,10,12,5,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step293061 : Forces 13 101 13 [1,3,0,6,11,10,0,5,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step202525 : Forces 13 101 12 [1,3,0,6,11,10,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293060⟩, True.intro⟩, True.intro⟩, step293061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293062 : Forces 13 101 13 [1,3,0,6,0,10,11,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293063 : Forces 13 101 13 [1,3,12,6,0,10,11,5,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step415350 : Forces 13 101 15 [1,3,0,6,12,10,11,5,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415351 : Forces 13 101 15 [1,3,14,6,12,10,11,5,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step415352 : Forces 13 101 15 [1,3,0,6,12,10,11,5,8,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step371549 : Forces 13 101 14 [1,3,0,6,12,10,11,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step415350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293064 : Forces 13 101 13 [1,3,0,6,12,10,11,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step371549
  decide +kernel

theorem step293065 : Forces 13 101 13 [1,3,0,6,0,10,11,5,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step202526 : Forces 13 101 12 [1,3,0,6,0,10,11,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293063⟩, True.intro⟩, step293064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202527 : Forces 13 101 12 [1,3,0,6,0,10,0,5,8,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128043 : Forces 13 101 11 [1,3,0,6,0,10,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step202523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202524⟩, True.intro⟩, step202525⟩, True.intro⟩, step202526⟩, True.intro⟩, True.intro⟩, step202527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202528 : Forces 13 101 12 [1,3,0,6,0,0,10,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step202529 : Forces 13 101 12 [1,3,11,6,0,0,10,5,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293066 : Forces 13 101 13 [1,3,0,6,11,0,10,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293067 : Forces 13 101 13 [1,3,12,6,11,0,10,5,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293068 : Forces 13 101 13 [1,3,0,6,11,12,10,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step293069 : Forces 13 101 13 [1,3,0,6,11,0,10,5,8,12,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202530 : Forces 13 101 12 [1,3,0,6,11,0,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293067⟩, True.intro⟩, True.intro⟩, step293068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293070 : Forces 13 101 13 [1,3,0,6,0,11,10,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293071 : Forces 13 101 13 [1,3,12,6,0,11,10,5,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293072 : Forces 13 101 13 [1,3,0,6,12,11,10,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step293073 : Forces 13 101 13 [1,3,0,6,0,11,10,5,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step202531 : Forces 13 101 12 [1,3,0,6,0,11,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293071⟩, True.intro⟩, step293072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202532 : Forces 13 101 12 [1,3,0,6,0,0,10,5,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step128044 : Forces 13 101 11 [1,3,0,6,0,0,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step202528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202529⟩, True.intro⟩, step202530⟩, step202531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128045 : Forces 13 101 11 [1,3,0,6,0,0,0,5,8,10,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step70396 : Forces 13 101 10 [1,3,0,6,0,0,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step128040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128041⟩, True.intro⟩, step128042⟩, step128043⟩, step128044⟩, True.intro⟩, True.intro⟩, step128045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32837 : Forces 13 101 9 [1,3,0,6,0,0,0,5,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70396
  decide +kernel

theorem step128046 : Forces 13 101 11 [1,3,0,6,0,0,0,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step128047 : Forces 13 101 11 [1,3,10,6,0,0,0,5,0,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step202533 : Forces 13 101 12 [1,3,0,6,10,0,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step202534 : Forces 13 101 12 [1,3,11,6,10,0,0,5,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step293074 : Forces 13 101 13 [1,3,0,6,10,11,0,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293075 : Forces 13 101 13 [1,3,12,6,10,11,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step293076 : Forces 13 101 13 [1,3,0,6,10,11,12,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step293077 : Forces 13 101 13 [1,3,0,6,10,11,0,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202535 : Forces 13 101 12 [1,3,0,6,10,11,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step293074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293076⟩, True.intro⟩, step293077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202536 : Forces 13 101 12 [1,3,0,6,10,0,11,5,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step202537 : Forces 13 101 12 [1,3,0,6,10,0,0,5,11,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step128048 : Forces 13 101 11 [1,3,0,6,10,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step202533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202534⟩, True.intro⟩, True.intro⟩, step202535⟩, step202536⟩, True.intro⟩, step202537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202538 : Forces 13 101 12 [1,3,0,6,0,10,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202539 : Forces 13 101 12 [1,3,11,6,0,10,0,5,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step202540 : Forces 13 101 12 [1,3,0,6,11,10,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step293078 : Forces 13 101 13 [1,3,0,6,0,10,11,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293079 : Forces 13 101 13 [1,3,12,6,0,10,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step371550 : Forces 13 101 14 [1,3,0,6,12,10,11,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371551 : Forces 13 101 14 [1,3,13,6,12,10,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371552 : Forces 13 101 14 [1,3,0,6,12,10,11,5,13,8,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step293080 : Forces 13 101 13 [1,3,0,6,12,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step371550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293081 : Forces 13 101 13 [1,3,0,6,0,10,11,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202541 : Forces 13 101 12 [1,3,0,6,0,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step293078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293079⟩, True.intro⟩, step293080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202542 : Forces 13 101 12 [1,3,0,6,0,10,0,5,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128049 : Forces 13 101 11 [1,3,0,6,0,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step202538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202539⟩, True.intro⟩, step202540⟩, True.intro⟩, step202541⟩, True.intro⟩, step202542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128050 : Forces 13 101 11 [1,3,0,6,0,0,10,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step128051 : Forces 13 101 11 [1,3,0,6,0,0,0,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70397 : Forces 13 101 10 [1,3,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step128046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128047⟩, True.intro⟩, step128048⟩, step128049⟩, step128050⟩, True.intro⟩, step128051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32838 : Forces 13 101 9 [1,3,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step70397
  decide +kernel

theorem step14586 : Forces 13 101 8 [1,3,0,6,0,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step32832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32833⟩, True.intro⟩, step32834⟩, step32835⟩, step32836⟩, True.intro⟩, step32837⟩, step32838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14587 : Forces 13 101 8 [1,3,0,0,6,0,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
