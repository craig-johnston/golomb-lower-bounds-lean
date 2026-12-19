import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96156 : Forces 13 101 10 [3,1,0,7,0,0,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step96157 : Forces 13 101 10 [3,1,9,7,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step160855 : Forces 13 101 11 [3,1,0,7,9,0,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step160856 : Forces 13 101 11 [3,1,10,7,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step245426 : Forces 13 101 12 [3,1,0,7,9,10,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step245427 : Forces 13 101 12 [3,1,11,7,9,10,0,5,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step245428 : Forces 13 101 12 [3,1,0,7,9,10,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step245429 : Forces 13 101 12 [3,1,0,7,9,10,0,5,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step245430 : Forces 13 101 12 [3,1,0,7,9,10,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160857 : Forces 13 101 11 [3,1,0,7,9,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245428⟩, True.intro⟩, step245429⟩, step245430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245431 : Forces 13 101 12 [3,1,0,7,9,0,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245432 : Forces 13 101 12 [3,1,11,7,9,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341478 : Forces 13 101 13 [3,1,0,7,9,11,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341479 : Forces 13 101 13 [3,1,12,7,9,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step341480 : Forces 13 101 13 [3,1,0,7,9,11,10,5,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341481 : Forces 13 101 13 [3,1,0,7,9,11,10,5,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step245433 : Forces 13 101 12 [3,1,0,7,9,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341480⟩, step341481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245434 : Forces 13 101 12 [3,1,0,7,9,0,10,5,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step341482 : Forces 13 101 13 [3,1,0,7,9,0,10,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341483 : Forces 13 101 13 [3,1,12,7,9,0,10,5,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step400026 : Forces 13 101 14 [3,1,0,7,9,12,10,5,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400027 : Forces 13 101 14 [3,1,13,7,9,12,10,5,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step400028 : Forces 13 101 14 [3,1,0,7,9,12,10,5,13,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step341484 : Forces 13 101 13 [3,1,0,7,9,12,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step400026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341485 : Forces 13 101 13 [3,1,0,7,9,0,10,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245435 : Forces 13 101 12 [3,1,0,7,9,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step341482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341483⟩, True.intro⟩, True.intro⟩, step341484⟩, True.intro⟩, True.intro⟩, step341485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160858 : Forces 13 101 11 [3,1,0,7,9,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245432⟩, True.intro⟩, True.intro⟩, step245433⟩, True.intro⟩, True.intro⟩, step245434⟩, step245435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245436 : Forces 13 101 12 [3,1,0,7,9,0,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step245437 : Forces 13 101 12 [3,1,11,7,9,0,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341486 : Forces 13 101 13 [3,1,0,7,9,11,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341487 : Forces 13 101 13 [3,1,12,7,9,11,0,5,10,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step341488 : Forces 13 101 13 [3,1,0,7,9,11,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341489 : Forces 13 101 13 [3,1,0,7,9,11,0,5,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step245438 : Forces 13 101 12 [3,1,0,7,9,11,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341488⟩, True.intro⟩, True.intro⟩, step341489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245439 : Forces 13 101 12 [3,1,0,7,9,0,11,5,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step245440 : Forces 13 101 12 [3,1,0,7,9,0,0,5,10,11,6,2] [] Required := by
  refine priced 10001 [(769,p 0x154c831439882c518828c2),(385,p 0x1344731431882c518820c2)] ?_
  decide +kernel

theorem step160859 : Forces 13 101 11 [3,1,0,7,9,0,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245437⟩, True.intro⟩, True.intro⟩, step245438⟩, step245439⟩, True.intro⟩, True.intro⟩, step245440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160860 : Forces 13 101 11 [3,1,0,7,9,0,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step96158 : Forces 13 101 10 [3,1,0,7,9,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160856⟩, True.intro⟩, True.intro⟩, step160857⟩, step160858⟩, True.intro⟩, step160859⟩, step160860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160861 : Forces 13 101 11 [3,1,0,7,0,9,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160862 : Forces 13 101 11 [3,1,10,7,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step245441 : Forces 13 101 12 [3,1,0,7,10,9,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step245442 : Forces 13 101 12 [3,1,11,7,10,9,0,5,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step341490 : Forces 13 101 13 [3,1,0,7,10,9,11,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341491 : Forces 13 101 13 [3,1,12,7,10,9,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step341492 : Forces 13 101 13 [3,1,0,7,10,9,11,5,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341493 : Forces 13 101 13 [3,1,0,7,10,9,11,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step245443 : Forces 13 101 12 [3,1,0,7,10,9,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341492⟩, step341493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341494 : Forces 13 101 13 [3,1,0,7,10,9,0,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341495 : Forces 13 101 13 [3,1,12,7,10,9,0,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341496 : Forces 13 101 13 [3,1,0,7,10,9,12,5,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step400029 : Forces 13 101 14 [3,1,0,7,10,9,0,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step400030 : Forces 13 101 14 [3,1,13,7,10,9,0,5,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step400031 : Forces 13 101 14 [3,1,0,7,10,9,13,5,11,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step341497 : Forces 13 101 13 [3,1,0,7,10,9,0,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step400029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245444 : Forces 13 101 12 [3,1,0,7,10,9,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step341494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341496⟩, True.intro⟩, True.intro⟩, step341497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245445 : Forces 13 101 12 [3,1,0,7,10,9,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160863 : Forces 13 101 11 [3,1,0,7,10,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245443⟩, True.intro⟩, step245444⟩, step245445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245446 : Forces 13 101 12 [3,1,0,7,0,9,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245447 : Forces 13 101 12 [3,1,11,7,0,9,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341498 : Forces 13 101 13 [3,1,0,7,11,9,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341499 : Forces 13 101 13 [3,1,12,7,11,9,10,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step341500 : Forces 13 101 13 [3,1,0,7,11,9,10,5,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341501 : Forces 13 101 13 [3,1,0,7,11,9,10,5,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step245448 : Forces 13 101 12 [3,1,0,7,11,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341500⟩, step341501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341502 : Forces 13 101 13 [3,1,0,7,0,9,10,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341503 : Forces 13 101 13 [3,1,12,7,0,9,10,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341504 : Forces 13 101 13 [3,1,0,7,12,9,10,5,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step400032 : Forces 13 101 14 [3,1,0,7,0,9,10,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step400033 : Forces 13 101 14 [3,1,13,7,0,9,10,5,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step400034 : Forces 13 101 14 [3,1,0,7,13,9,10,5,11,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step341505 : Forces 13 101 13 [3,1,0,7,0,9,10,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step400032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400033⟩, True.intro⟩, step400034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245449 : Forces 13 101 12 [3,1,0,7,0,9,10,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step341502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341503⟩, True.intro⟩, step341504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245450 : Forces 13 101 12 [3,1,0,7,0,9,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step160864 : Forces 13 101 11 [3,1,0,7,0,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245447⟩, True.intro⟩, step245448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245449⟩, step245450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245451 : Forces 13 101 12 [3,1,0,7,0,9,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245452 : Forces 13 101 12 [3,1,11,7,0,9,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341506 : Forces 13 101 13 [3,1,0,7,11,9,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341507 : Forces 13 101 13 [3,1,12,7,11,9,0,5,10,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step341508 : Forces 13 101 13 [3,1,0,7,11,9,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341509 : Forces 13 101 13 [3,1,0,7,11,9,0,5,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step245453 : Forces 13 101 12 [3,1,0,7,11,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341508⟩, True.intro⟩, True.intro⟩, step341509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341510 : Forces 13 101 13 [3,1,0,7,0,9,11,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341511 : Forces 13 101 13 [3,1,12,7,0,9,11,5,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400035 : Forces 13 101 14 [3,1,0,7,12,9,11,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400036 : Forces 13 101 14 [3,1,13,7,12,9,11,5,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step400037 : Forces 13 101 14 [3,1,0,7,12,9,11,5,10,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step341512 : Forces 13 101 13 [3,1,0,7,12,9,11,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341513 : Forces 13 101 13 [3,1,0,7,0,9,11,5,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step245454 : Forces 13 101 12 [3,1,0,7,0,9,11,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341511⟩, True.intro⟩, step341512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245455 : Forces 13 101 12 [3,1,0,7,0,9,0,5,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step160865 : Forces 13 101 11 [3,1,0,7,0,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245452⟩, True.intro⟩, step245453⟩, True.intro⟩, step245454⟩, True.intro⟩, True.intro⟩, step245455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245456 : Forces 13 101 12 [3,1,0,7,0,9,0,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245457 : Forces 13 101 12 [3,1,11,7,0,9,0,5,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step245458 : Forces 13 101 12 [3,1,0,7,11,9,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step245459 : Forces 13 101 12 [3,1,0,7,0,9,11,5,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step245460 : Forces 13 101 12 [3,1,0,7,0,9,0,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160866 : Forces 13 101 11 [3,1,0,7,0,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step245456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245457⟩, True.intro⟩, step245458⟩, True.intro⟩, step245459⟩, True.intro⟩, step245460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96159 : Forces 13 101 10 [3,1,0,7,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160862⟩, True.intro⟩, step160863⟩, True.intro⟩, step160864⟩, True.intro⟩, step160865⟩, step160866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160867 : Forces 13 101 11 [3,1,0,7,0,0,9,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160868 : Forces 13 101 11 [3,1,10,7,0,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step245461 : Forces 13 101 12 [3,1,0,7,10,0,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245462 : Forces 13 101 12 [3,1,11,7,10,0,9,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step341514 : Forces 13 101 13 [3,1,0,7,10,11,9,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341515 : Forces 13 101 13 [3,1,12,7,10,11,9,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step341516 : Forces 13 101 13 [3,1,0,7,10,11,9,5,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341517 : Forces 13 101 13 [3,1,0,7,10,11,9,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step245463 : Forces 13 101 12 [3,1,0,7,10,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341516⟩, step341517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341518 : Forces 13 101 13 [3,1,0,7,10,0,9,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341519 : Forces 13 101 13 [3,1,12,7,10,0,9,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step400038 : Forces 13 101 14 [3,1,0,7,10,12,9,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400039 : Forces 13 101 14 [3,1,13,7,10,12,9,5,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step400040 : Forces 13 101 14 [3,1,0,7,10,12,9,5,11,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341520 : Forces 13 101 13 [3,1,0,7,10,12,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step400038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341521 : Forces 13 101 13 [3,1,0,7,10,0,9,5,11,12,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245464 : Forces 13 101 12 [3,1,0,7,10,0,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step341518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341519⟩, True.intro⟩, True.intro⟩, step341520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245465 : Forces 13 101 12 [3,1,0,7,10,0,9,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160869 : Forces 13 101 11 [3,1,0,7,10,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245462⟩, True.intro⟩, True.intro⟩, step245463⟩, True.intro⟩, True.intro⟩, step245464⟩, step245465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245466 : Forces 13 101 12 [3,1,0,7,0,10,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245467 : Forces 13 101 12 [3,1,11,7,0,10,9,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step341522 : Forces 13 101 13 [3,1,0,7,11,10,9,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341523 : Forces 13 101 13 [3,1,12,7,11,10,9,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step400041 : Forces 13 101 14 [3,1,0,7,11,10,9,5,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400042 : Forces 13 101 14 [3,1,13,7,11,10,9,5,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400043 : Forces 13 101 14 [3,1,0,7,11,10,9,5,12,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step341524 : Forces 13 101 13 [3,1,0,7,11,10,9,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step400041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341525 : Forces 13 101 13 [3,1,0,7,11,10,9,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245468 : Forces 13 101 12 [3,1,0,7,11,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341524⟩, step341525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341526 : Forces 13 101 13 [3,1,0,7,0,10,9,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341527 : Forces 13 101 13 [3,1,12,7,0,10,9,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341528 : Forces 13 101 13 [3,1,0,7,12,10,9,5,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step341529 : Forces 13 101 13 [3,1,0,7,0,10,9,5,11,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step245469 : Forces 13 101 12 [3,1,0,7,0,10,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step341526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341527⟩, True.intro⟩, step341528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245470 : Forces 13 101 12 [3,1,0,7,0,10,9,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step160870 : Forces 13 101 11 [3,1,0,7,0,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245467⟩, True.intro⟩, step245468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245469⟩, step245470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245471 : Forces 13 101 12 [3,1,0,7,0,0,9,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245472 : Forces 13 101 12 [3,1,11,7,0,0,9,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341530 : Forces 13 101 13 [3,1,0,7,11,0,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341531 : Forces 13 101 13 [3,1,12,7,11,0,9,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c5245a904473143188),(1,p 0xa528318c),(2,p 0x318c)] ?_
  decide +kernel

theorem step400044 : Forces 13 101 14 [3,1,0,7,11,12,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400045 : Forces 13 101 14 [3,1,13,7,11,12,9,5,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step400046 : Forces 13 101 14 [3,1,0,7,11,12,9,5,10,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341532 : Forces 13 101 13 [3,1,0,7,11,12,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341533 : Forces 13 101 13 [3,1,0,7,11,0,9,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245473 : Forces 13 101 12 [3,1,0,7,11,0,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341531⟩, True.intro⟩, True.intro⟩, step341532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341534 : Forces 13 101 13 [3,1,0,7,0,11,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341535 : Forces 13 101 13 [3,1,12,7,0,11,9,5,10,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step400047 : Forces 13 101 14 [3,1,0,7,12,11,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400048 : Forces 13 101 14 [3,1,13,7,12,11,9,5,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step400049 : Forces 13 101 14 [3,1,0,7,12,11,9,5,10,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341536 : Forces 13 101 13 [3,1,0,7,12,11,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341537 : Forces 13 101 13 [3,1,0,7,0,11,9,5,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step245474 : Forces 13 101 12 [3,1,0,7,0,11,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341535⟩, True.intro⟩, step341536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245475 : Forces 13 101 12 [3,1,0,7,0,0,9,5,10,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160871 : Forces 13 101 11 [3,1,0,7,0,0,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245472⟩, True.intro⟩, step245473⟩, step245474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245476 : Forces 13 101 12 [3,1,0,7,0,0,9,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step245477 : Forces 13 101 12 [3,1,11,7,0,0,9,5,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step245478 : Forces 13 101 12 [3,1,0,7,11,0,9,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step341538 : Forces 13 101 13 [3,1,0,7,0,11,9,5,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341539 : Forces 13 101 13 [3,1,12,7,0,11,9,5,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step400050 : Forces 13 101 14 [3,1,0,7,12,11,9,5,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400051 : Forces 13 101 14 [3,1,13,7,12,11,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step400052 : Forces 13 101 14 [3,1,0,7,12,11,9,5,13,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step341540 : Forces 13 101 13 [3,1,0,7,12,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step400050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341541 : Forces 13 101 13 [3,1,0,7,0,11,9,5,12,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step245479 : Forces 13 101 12 [3,1,0,7,0,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step341538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341539⟩, True.intro⟩, step341540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245480 : Forces 13 101 12 [3,1,0,7,0,0,9,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160872 : Forces 13 101 11 [3,1,0,7,0,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step245476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245477⟩, True.intro⟩, step245478⟩, step245479⟩, True.intro⟩, True.intro⟩, step245480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96160 : Forces 13 101 10 [3,1,0,7,0,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160868⟩, True.intro⟩, step160869⟩, step160870⟩, True.intro⟩, True.intro⟩, step160871⟩, step160872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160873 : Forces 13 101 11 [3,1,0,7,0,0,0,5,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step160874 : Forces 13 101 11 [3,1,10,7,0,0,0,5,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step245481 : Forces 13 101 12 [3,1,0,7,10,0,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step245482 : Forces 13 101 12 [3,1,11,7,10,0,0,5,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step341542 : Forces 13 101 13 [3,1,0,7,10,11,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341543 : Forces 13 101 13 [3,1,12,7,10,11,0,5,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step341544 : Forces 13 101 13 [3,1,0,7,10,11,12,5,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step341545 : Forces 13 101 13 [3,1,0,7,10,11,0,5,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step245483 : Forces 13 101 12 [3,1,0,7,10,11,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341544⟩, True.intro⟩, True.intro⟩, step341545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341546 : Forces 13 101 13 [3,1,0,7,10,0,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341547 : Forces 13 101 13 [3,1,12,7,10,0,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400053 : Forces 13 101 14 [3,1,0,7,10,12,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400054 : Forces 13 101 14 [3,1,13,7,10,12,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400055 : Forces 13 101 14 [3,1,0,7,10,12,11,5,9,13,6,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step341548 : Forces 13 101 13 [3,1,0,7,10,12,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341549 : Forces 13 101 13 [3,1,0,7,10,0,11,5,9,12,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245484 : Forces 13 101 12 [3,1,0,7,10,0,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341547⟩, True.intro⟩, True.intro⟩, step341548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245485 : Forces 13 101 12 [3,1,0,7,10,0,0,5,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160875 : Forces 13 101 11 [3,1,0,7,10,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245482⟩, True.intro⟩, True.intro⟩, step245483⟩, step245484⟩, True.intro⟩, True.intro⟩, step245485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245486 : Forces 13 101 12 [3,1,0,7,0,10,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245487 : Forces 13 101 12 [3,1,11,7,0,10,0,5,9,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step341550 : Forces 13 101 13 [3,1,0,7,11,10,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341551 : Forces 13 101 13 [3,1,12,7,11,10,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step400056 : Forces 13 101 14 [3,1,0,7,11,10,12,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400057 : Forces 13 101 14 [3,1,13,7,11,10,12,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400058 : Forces 13 101 14 [3,1,0,7,11,10,12,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step341552 : Forces 13 101 13 [3,1,0,7,11,10,12,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341553 : Forces 13 101 13 [3,1,0,7,11,10,0,5,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245488 : Forces 13 101 12 [3,1,0,7,11,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341552⟩, True.intro⟩, True.intro⟩, step341553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341554 : Forces 13 101 13 [3,1,0,7,0,10,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341555 : Forces 13 101 13 [3,1,12,7,0,10,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400059 : Forces 13 101 14 [3,1,0,7,12,10,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400060 : Forces 13 101 14 [3,1,13,7,12,10,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400061 : Forces 13 101 14 [3,1,0,7,12,10,11,5,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341556 : Forces 13 101 13 [3,1,0,7,12,10,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341557 : Forces 13 101 13 [3,1,0,7,0,10,11,5,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step245489 : Forces 13 101 12 [3,1,0,7,0,10,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341555⟩, True.intro⟩, step341556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245490 : Forces 13 101 12 [3,1,0,7,0,10,0,5,9,11,6,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step160876 : Forces 13 101 11 [3,1,0,7,0,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245487⟩, True.intro⟩, step245488⟩, True.intro⟩, step245489⟩, True.intro⟩, True.intro⟩, step245490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245491 : Forces 13 101 12 [3,1,0,7,0,0,10,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245492 : Forces 13 101 12 [3,1,11,7,0,0,10,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341558 : Forces 13 101 13 [3,1,0,7,11,0,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341559 : Forces 13 101 13 [3,1,12,7,11,0,10,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c5245a904473143188),(1,p 0xa528318c),(2,p 0x318c)] ?_
  decide +kernel

theorem step400062 : Forces 13 101 14 [3,1,0,7,11,12,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400063 : Forces 13 101 14 [3,1,13,7,11,12,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400064 : Forces 13 101 14 [3,1,0,7,11,12,10,5,9,13,6,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step341560 : Forces 13 101 13 [3,1,0,7,11,12,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341561 : Forces 13 101 13 [3,1,0,7,11,0,10,5,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245493 : Forces 13 101 12 [3,1,0,7,11,0,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341559⟩, True.intro⟩, True.intro⟩, step341560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341562 : Forces 13 101 13 [3,1,0,7,0,11,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341563 : Forces 13 101 13 [3,1,12,7,0,11,10,5,9,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481a2948),(5714,p 0x294a)] ?_
  decide +kernel

theorem step400065 : Forces 13 101 14 [3,1,0,7,12,11,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400066 : Forces 13 101 14 [3,1,13,7,12,11,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400067 : Forces 13 101 14 [3,1,0,7,12,11,10,5,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341564 : Forces 13 101 13 [3,1,0,7,12,11,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341565 : Forces 13 101 13 [3,1,0,7,0,11,10,5,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step245494 : Forces 13 101 12 [3,1,0,7,0,11,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341563⟩, True.intro⟩, step341564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245495 : Forces 13 101 12 [3,1,0,7,0,0,10,5,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160877 : Forces 13 101 11 [3,1,0,7,0,0,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245492⟩, True.intro⟩, step245493⟩, step245494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160878 : Forces 13 101 11 [3,1,0,7,0,0,0,5,9,10,6,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step96161 : Forces 13 101 10 [3,1,0,7,0,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step160873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160874⟩, True.intro⟩, step160875⟩, step160876⟩, step160877⟩, True.intro⟩, True.intro⟩, step160878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160879 : Forces 13 101 11 [3,1,0,7,0,0,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step160880 : Forces 13 101 11 [3,1,10,7,0,0,0,5,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step160881 : Forces 13 101 11 [3,1,0,7,10,0,0,5,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step245496 : Forces 13 101 12 [3,1,0,7,0,10,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245497 : Forces 13 101 12 [3,1,11,7,0,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step341566 : Forces 13 101 13 [3,1,0,7,11,10,0,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341567 : Forces 13 101 13 [3,1,12,7,11,10,0,5,0,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x1931282241cc),(4,p 0x1325282239cc)] ?_
  decide +kernel

theorem step341568 : Forces 13 101 13 [3,1,0,7,11,10,12,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step341569 : Forces 13 101 13 [3,1,0,7,11,10,0,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245498 : Forces 13 101 12 [3,1,0,7,11,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step341566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341568⟩, True.intro⟩, step341569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341570 : Forces 13 101 13 [3,1,0,7,0,10,11,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341571 : Forces 13 101 13 [3,1,12,7,0,10,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400068 : Forces 13 101 14 [3,1,0,7,12,10,11,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400069 : Forces 13 101 14 [3,1,13,7,12,10,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step400070 : Forces 13 101 14 [3,1,0,7,12,10,11,5,13,9,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step341572 : Forces 13 101 13 [3,1,0,7,12,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step400068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341573 : Forces 13 101 13 [3,1,0,7,0,10,11,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245499 : Forces 13 101 12 [3,1,0,7,0,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step341570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341571⟩, True.intro⟩, step341572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245500 : Forces 13 101 12 [3,1,0,7,0,10,0,5,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step160882 : Forces 13 101 11 [3,1,0,7,0,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step245496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245497⟩, True.intro⟩, step245498⟩, True.intro⟩, step245499⟩, True.intro⟩, step245500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160883 : Forces 13 101 11 [3,1,0,7,0,0,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step160884 : Forces 13 101 11 [3,1,0,7,0,0,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96162 : Forces 13 101 10 [3,1,0,7,0,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step160879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160880⟩, True.intro⟩, step160881⟩, step160882⟩, step160883⟩, True.intro⟩, step160884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46863 : Forces 13 101 9 [3,1,0,7,0,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96157⟩, True.intro⟩, step96158⟩, step96159⟩, step96160⟩, True.intro⟩, step96161⟩, step96162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20453 : Forces 13 101 8 [3,1,0,7,0,0,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46863
  decide +kernel

end Pure13L101
