import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step69373 : Forces 13 101 10 [1,3,0,0,7,5,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step69374 : Forces 13 101 10 [1,3,9,0,7,5,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step126332 : Forces 13 101 11 [1,3,0,9,7,5,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step126333 : Forces 13 101 11 [1,3,10,9,7,5,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step200315 : Forces 13 101 12 [1,3,0,9,7,5,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200316 : Forces 13 101 12 [1,3,11,9,7,5,10,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step200317 : Forces 13 101 12 [1,3,0,9,7,5,10,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step369700 : Forces 13 101 14 [1,3,0,9,7,5,10,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369701 : Forces 13 101 14 [1,3,13,9,7,5,10,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step414449 : Forces 13 101 15 [1,3,0,9,7,5,10,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414450 : Forces 13 101 15 [1,3,14,9,7,5,10,13,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 34 ?_
  decide +kernel

theorem step414451 : Forces 13 101 15 [1,3,0,9,7,5,10,13,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step369702 : Forces 13 101 14 [1,3,0,9,7,5,10,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step414449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369703 : Forces 13 101 14 [1,3,0,9,7,5,10,0,11,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step290542 : Forces 13 101 13 [1,3,0,9,7,5,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step369700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369702⟩, True.intro⟩, step369703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200318 : Forces 13 101 12 [1,3,0,9,7,5,10,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290542
  decide +kernel

theorem step369704 : Forces 13 101 14 [1,3,0,9,7,5,10,0,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step369705 : Forces 13 101 14 [1,3,13,9,7,5,10,0,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step414452 : Forces 13 101 15 [1,3,0,9,7,5,10,13,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414453 : Forces 13 101 15 [1,3,14,9,7,5,10,13,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414454 : Forces 13 101 15 [1,3,0,9,7,5,10,13,14,11,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step369706 : Forces 13 101 14 [1,3,0,9,7,5,10,13,0,11,6,2] [] Required := by
  refine splitGap ?_ step414452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414455 : Forces 13 101 15 [1,3,0,9,7,5,10,0,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414456 : Forces 13 101 15 [1,3,14,9,7,5,10,0,13,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414457 : Forces 13 101 15 [1,3,0,9,7,5,10,14,13,11,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step369707 : Forces 13 101 14 [1,3,0,9,7,5,10,0,13,11,6,2] [] Required := by
  refine splitGap ?_ step414455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290543 : Forces 13 101 13 [1,3,0,9,7,5,10,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step369704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369706⟩, step369707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200319 : Forces 13 101 12 [1,3,0,9,7,5,10,0,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step290543
  decide +kernel

theorem step126334 : Forces 13 101 11 [1,3,0,9,7,5,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step200315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200317⟩, step200318⟩, step200319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200320 : Forces 13 101 12 [1,3,0,9,7,5,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step200321 : Forces 13 101 12 [1,3,11,9,7,5,0,10,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step200322 : Forces 13 101 12 [1,3,0,9,7,5,11,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step200323 : Forces 13 101 12 [1,3,0,9,7,5,0,10,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step369708 : Forces 13 101 14 [1,3,0,9,7,5,0,10,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step369709 : Forces 13 101 14 [1,3,13,9,7,5,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step414458 : Forces 13 101 15 [1,3,0,9,7,5,13,10,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414459 : Forces 13 101 15 [1,3,14,9,7,5,13,10,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414460 : Forces 13 101 15 [1,3,0,9,7,5,13,10,14,11,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step369710 : Forces 13 101 14 [1,3,0,9,7,5,13,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step414458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414461 : Forces 13 101 15 [1,3,0,9,7,5,0,10,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414462 : Forces 13 101 15 [1,3,14,9,7,5,0,10,13,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414463 : Forces 13 101 15 [1,3,0,9,7,5,14,10,13,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step369711 : Forces 13 101 14 [1,3,0,9,7,5,0,10,13,11,6,2] [] Required := by
  refine splitGap ?_ step414461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290544 : Forces 13 101 13 [1,3,0,9,7,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step369708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369710⟩, True.intro⟩, step369711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200324 : Forces 13 101 12 [1,3,0,9,7,5,0,10,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step290544
  decide +kernel

theorem step126335 : Forces 13 101 11 [1,3,0,9,7,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step200320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200322⟩, True.intro⟩, step200323⟩, step200324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200325 : Forces 13 101 12 [1,3,0,9,7,5,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step200326 : Forces 13 101 12 [1,3,11,9,7,5,0,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step200327 : Forces 13 101 12 [1,3,0,9,7,5,11,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step200328 : Forces 13 101 12 [1,3,0,9,7,5,0,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step200329 : Forces 13 101 12 [1,3,0,9,7,5,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step126336 : Forces 13 101 11 [1,3,0,9,7,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step200325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200327⟩, step200328⟩, True.intro⟩, step200329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126337 : Forces 13 101 11 [1,3,0,9,7,5,0,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step69375 : Forces 13 101 10 [1,3,0,9,7,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step126332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126334⟩, step126335⟩, step126336⟩, step126337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126338 : Forces 13 101 11 [1,3,0,0,7,5,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step126339 : Forces 13 101 11 [1,3,10,0,7,5,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step200330 : Forces 13 101 12 [1,3,0,10,7,5,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200331 : Forces 13 101 12 [1,3,11,10,7,5,9,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step369712 : Forces 13 101 14 [1,3,0,10,7,5,9,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369713 : Forces 13 101 14 [1,3,13,10,7,5,9,11,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step436534 : Forces 13 101 16 [1,3,0,10,7,5,9,11,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436535 : Forces 13 101 16 [1,3,15,10,7,5,9,11,13,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step436536 : Forces 13 101 16 [1,3,0,10,7,5,9,11,13,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step414464 : Forces 13 101 15 [1,3,0,10,7,5,9,11,13,0,6,2] [] Required := by
  refine splitGap ?_ step436534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369714 : Forces 13 101 14 [1,3,0,10,7,5,9,11,13,0,6,2] [] Required := by
  refine advance 5 7 ?_ step414464
  decide +kernel

theorem step369715 : Forces 13 101 14 [1,3,0,10,7,5,9,11,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step290545 : Forces 13 101 13 [1,3,0,10,7,5,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step369712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369714⟩, step369715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200332 : Forces 13 101 12 [1,3,0,10,7,5,9,11,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290545
  decide +kernel

theorem step369716 : Forces 13 101 14 [1,3,0,10,7,5,9,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369717 : Forces 13 101 14 [1,3,13,10,7,5,9,0,11,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step369718 : Forces 13 101 14 [1,3,0,10,7,5,9,13,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step369719 : Forces 13 101 14 [1,3,0,10,7,5,9,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step290546 : Forces 13 101 13 [1,3,0,10,7,5,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step369716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369718⟩, True.intro⟩, step369719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200333 : Forces 13 101 12 [1,3,0,10,7,5,9,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290546
  decide +kernel

theorem step200334 : Forces 13 101 12 [1,3,0,10,7,5,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step126340 : Forces 13 101 11 [1,3,0,10,7,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step200330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200332⟩, step200333⟩, step200334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200335 : Forces 13 101 12 [1,3,0,0,7,5,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step200336 : Forces 13 101 12 [1,3,11,0,7,5,9,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step369720 : Forces 13 101 14 [1,3,0,11,7,5,9,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369721 : Forces 13 101 14 [1,3,13,11,7,5,9,10,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step369722 : Forces 13 101 14 [1,3,0,11,7,5,9,10,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step369723 : Forces 13 101 14 [1,3,0,11,7,5,9,10,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step290547 : Forces 13 101 13 [1,3,0,11,7,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step369720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369722⟩, step369723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200337 : Forces 13 101 12 [1,3,0,11,7,5,9,10,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290547
  decide +kernel

theorem step200338 : Forces 13 101 12 [1,3,0,0,7,5,9,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step200339 : Forces 13 101 12 [1,3,0,0,7,5,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step126341 : Forces 13 101 11 [1,3,0,0,7,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step200335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200336⟩, step200337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200338⟩, step200339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200340 : Forces 13 101 12 [1,3,0,0,7,5,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step200341 : Forces 13 101 12 [1,3,11,0,7,5,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step369724 : Forces 13 101 14 [1,3,0,11,7,5,9,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369725 : Forces 13 101 14 [1,3,13,11,7,5,9,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step369726 : Forces 13 101 14 [1,3,0,11,7,5,9,13,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step369727 : Forces 13 101 14 [1,3,0,11,7,5,9,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step290548 : Forces 13 101 13 [1,3,0,11,7,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step369724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369726⟩, True.intro⟩, step369727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200342 : Forces 13 101 12 [1,3,0,11,7,5,9,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290548
  decide +kernel

theorem step200343 : Forces 13 101 12 [1,3,0,0,7,5,9,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step200344 : Forces 13 101 12 [1,3,0,0,7,5,9,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step126342 : Forces 13 101 11 [1,3,0,0,7,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step200340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200341⟩, step200342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200343⟩, True.intro⟩, step200344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200345 : Forces 13 101 12 [1,3,0,0,7,5,9,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step200346 : Forces 13 101 12 [1,3,11,0,7,5,9,0,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step200347 : Forces 13 101 12 [1,3,0,11,7,5,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step200348 : Forces 13 101 12 [1,3,0,0,7,5,9,11,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step200349 : Forces 13 101 12 [1,3,0,0,7,5,9,0,11,10,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step126343 : Forces 13 101 11 [1,3,0,0,7,5,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step200345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200346⟩, step200347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200348⟩, step200349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69376 : Forces 13 101 10 [1,3,0,0,7,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step126338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126339⟩, step126340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126341⟩, step126342⟩, step126343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126344 : Forces 13 101 11 [1,3,0,0,7,5,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step126345 : Forces 13 101 11 [1,3,10,0,7,5,0,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step200350 : Forces 13 101 12 [1,3,0,10,7,5,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step200351 : Forces 13 101 12 [1,3,11,10,7,5,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step369728 : Forces 13 101 14 [1,3,0,10,7,5,11,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369729 : Forces 13 101 14 [1,3,13,10,7,5,11,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step369730 : Forces 13 101 14 [1,3,0,10,7,5,11,9,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step414465 : Forces 13 101 15 [1,3,0,10,7,5,11,9,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414466 : Forces 13 101 15 [1,3,14,10,7,5,11,9,0,13,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step414467 : Forces 13 101 15 [1,3,0,10,7,5,11,9,14,13,6,2] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step369731 : Forces 13 101 14 [1,3,0,10,7,5,11,9,0,13,6,2] [] Required := by
  refine splitGap ?_ step414465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290549 : Forces 13 101 13 [1,3,0,10,7,5,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step369728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369730⟩, step369731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200352 : Forces 13 101 12 [1,3,0,10,7,5,11,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290549
  decide +kernel

theorem step369732 : Forces 13 101 14 [1,3,0,10,7,5,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step369733 : Forces 13 101 14 [1,3,13,10,7,5,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step369734 : Forces 13 101 14 [1,3,0,10,7,5,13,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step414468 : Forces 13 101 15 [1,3,0,10,7,5,0,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414469 : Forces 13 101 15 [1,3,14,10,7,5,0,9,11,13,6,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step414470 : Forces 13 101 15 [1,3,0,10,7,5,14,9,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step369735 : Forces 13 101 14 [1,3,0,10,7,5,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step414468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290550 : Forces 13 101 13 [1,3,0,10,7,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step369732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369734⟩, True.intro⟩, True.intro⟩, step369735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200353 : Forces 13 101 12 [1,3,0,10,7,5,0,9,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290550
  decide +kernel

theorem step200354 : Forces 13 101 12 [1,3,0,10,7,5,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step126346 : Forces 13 101 11 [1,3,0,10,7,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step200350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200352⟩, True.intro⟩, step200353⟩, step200354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200355 : Forces 13 101 12 [1,3,0,0,7,5,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step200356 : Forces 13 101 12 [1,3,11,0,7,5,10,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step369736 : Forces 13 101 14 [1,3,0,11,7,5,10,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369737 : Forces 13 101 14 [1,3,13,11,7,5,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step369738 : Forces 13 101 14 [1,3,0,11,7,5,10,9,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step369739 : Forces 13 101 14 [1,3,0,11,7,5,10,9,0,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step290551 : Forces 13 101 13 [1,3,0,11,7,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step369736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369738⟩, step369739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200357 : Forces 13 101 12 [1,3,0,11,7,5,10,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290551
  decide +kernel

theorem step369740 : Forces 13 101 14 [1,3,0,0,7,5,10,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414471 : Forces 13 101 15 [1,3,13,0,7,5,10,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step414472 : Forces 13 101 15 [1,3,13,14,7,5,10,9,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step414473 : Forces 13 101 15 [1,3,13,0,7,5,10,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step369741 : Forces 13 101 14 [1,3,13,0,7,5,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step414471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369742 : Forces 13 101 14 [1,3,0,13,7,5,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step369743 : Forces 13 101 14 [1,3,0,0,7,5,10,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step290552 : Forces 13 101 13 [1,3,0,0,7,5,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step369740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369741⟩, step369742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200358 : Forces 13 101 12 [1,3,0,0,7,5,10,9,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290552
  decide +kernel

theorem step200359 : Forces 13 101 12 [1,3,0,0,7,5,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step126347 : Forces 13 101 11 [1,3,0,0,7,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step200355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200356⟩, step200357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200358⟩, step200359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200360 : Forces 13 101 12 [1,3,0,0,7,5,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step369744 : Forces 13 101 14 [1,3,11,0,7,5,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step369745 : Forces 13 101 14 [1,3,11,13,7,5,0,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step445970 : Forces 13 101 17 [1,3,11,0,7,5,13,9,10,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445971 : Forces 13 101 17 [1,3,11,16,7,5,13,9,10,0,6,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step445972 : Forces 13 101 17 [1,3,11,0,7,5,13,9,10,16,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step436537 : Forces 13 101 16 [1,3,11,0,7,5,13,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step445970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414474 : Forces 13 101 15 [1,3,11,0,7,5,13,9,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step436537
  decide +kernel

theorem step369746 : Forces 13 101 14 [1,3,11,0,7,5,13,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step414474
  decide +kernel

theorem step369747 : Forces 13 101 14 [1,3,11,0,7,5,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290553 : Forces 13 101 13 [1,3,11,0,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step369744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369745⟩, True.intro⟩, True.intro⟩, step369746⟩, True.intro⟩, True.intro⟩, step369747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200361 : Forces 13 101 12 [1,3,11,0,7,5,0,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290553
  decide +kernel

theorem step369748 : Forces 13 101 14 [1,3,0,11,7,5,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step369749 : Forces 13 101 14 [1,3,13,11,7,5,0,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step369750 : Forces 13 101 14 [1,3,0,11,7,5,13,9,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step369751 : Forces 13 101 14 [1,3,0,11,7,5,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290554 : Forces 13 101 13 [1,3,0,11,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step369748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369750⟩, True.intro⟩, True.intro⟩, step369751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200362 : Forces 13 101 12 [1,3,0,11,7,5,0,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290554
  decide +kernel

theorem step369752 : Forces 13 101 14 [1,3,0,0,7,5,11,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369753 : Forces 13 101 14 [1,3,13,0,7,5,11,9,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step369754 : Forces 13 101 14 [1,3,0,13,7,5,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step369755 : Forces 13 101 14 [1,3,0,0,7,5,11,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290555 : Forces 13 101 13 [1,3,0,0,7,5,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step369752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369753⟩, step369754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200363 : Forces 13 101 12 [1,3,0,0,7,5,11,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290555
  decide +kernel

theorem step200364 : Forces 13 101 12 [1,3,0,0,7,5,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126348 : Forces 13 101 11 [1,3,0,0,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step200360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200361⟩, step200362⟩, True.intro⟩, True.intro⟩, step200363⟩, True.intro⟩, True.intro⟩, step200364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200365 : Forces 13 101 12 [1,3,0,0,7,5,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step200366 : Forces 13 101 12 [1,3,11,0,7,5,0,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step200367 : Forces 13 101 12 [1,3,0,11,7,5,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step200368 : Forces 13 101 12 [1,3,0,0,7,5,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step369756 : Forces 13 101 14 [1,3,0,0,7,5,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369757 : Forces 13 101 14 [1,3,13,0,7,5,0,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369758 : Forces 13 101 14 [1,3,0,13,7,5,0,9,11,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step369759 : Forces 13 101 14 [1,3,0,0,7,5,13,9,11,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step290556 : Forces 13 101 13 [1,3,0,0,7,5,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step369756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369757⟩, step369758⟩, True.intro⟩, True.intro⟩, step369759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200369 : Forces 13 101 12 [1,3,0,0,7,5,0,9,11,10,6,2] [] Required := by
  refine advance 4 6 ?_ step290556
  decide +kernel

theorem step126349 : Forces 13 101 11 [1,3,0,0,7,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step200365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200366⟩, step200367⟩, True.intro⟩, True.intro⟩, step200368⟩, True.intro⟩, step200369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69377 : Forces 13 101 10 [1,3,0,0,7,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step126344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126345⟩, step126346⟩, True.intro⟩, True.intro⟩, step126347⟩, True.intro⟩, step126348⟩, step126349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126350 : Forces 13 101 11 [1,3,0,0,7,5,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step126351 : Forces 13 101 11 [1,3,10,0,7,5,0,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step200370 : Forces 13 101 12 [1,3,0,10,7,5,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step200371 : Forces 13 101 12 [1,3,11,10,7,5,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step369760 : Forces 13 101 14 [1,3,0,10,7,5,11,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369761 : Forces 13 101 14 [1,3,13,10,7,5,11,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step369762 : Forces 13 101 14 [1,3,0,10,7,5,11,13,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step369763 : Forces 13 101 14 [1,3,0,10,7,5,11,0,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step290557 : Forces 13 101 13 [1,3,0,10,7,5,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step369760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369762⟩, True.intro⟩, step369763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200372 : Forces 13 101 12 [1,3,0,10,7,5,11,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290557
  decide +kernel

theorem step369764 : Forces 13 101 14 [1,3,0,10,7,5,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step369765 : Forces 13 101 14 [1,3,13,10,7,5,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step414475 : Forces 13 101 15 [1,3,0,10,7,5,13,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414476 : Forces 13 101 15 [1,3,14,10,7,5,13,11,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step414477 : Forces 13 101 15 [1,3,0,10,7,5,13,11,9,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step369766 : Forces 13 101 14 [1,3,0,10,7,5,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step414475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369767 : Forces 13 101 14 [1,3,0,10,7,5,0,11,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step290558 : Forces 13 101 13 [1,3,0,10,7,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step369764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369766⟩, True.intro⟩, True.intro⟩, step369767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200373 : Forces 13 101 12 [1,3,0,10,7,5,0,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290558
  decide +kernel

theorem step200374 : Forces 13 101 12 [1,3,0,10,7,5,0,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step126352 : Forces 13 101 11 [1,3,0,10,7,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step200370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200372⟩, step200373⟩, True.intro⟩, step200374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200375 : Forces 13 101 12 [1,3,0,0,7,5,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step200376 : Forces 13 101 12 [1,3,11,0,7,5,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step369768 : Forces 13 101 14 [1,3,0,11,7,5,10,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369769 : Forces 13 101 14 [1,3,13,11,7,5,10,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step369770 : Forces 13 101 14 [1,3,0,11,7,5,10,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step369771 : Forces 13 101 14 [1,3,0,11,7,5,10,0,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step290559 : Forces 13 101 13 [1,3,0,11,7,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step369768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369770⟩, True.intro⟩, step369771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200377 : Forces 13 101 12 [1,3,0,11,7,5,10,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290559
  decide +kernel

theorem step369772 : Forces 13 101 14 [1,3,0,0,7,5,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414478 : Forces 13 101 15 [1,3,13,0,7,5,10,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step414479 : Forces 13 101 15 [1,3,13,14,7,5,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step414480 : Forces 13 101 15 [1,3,13,0,7,5,10,11,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step369773 : Forces 13 101 14 [1,3,13,0,7,5,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step414478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369774 : Forces 13 101 14 [1,3,0,13,7,5,10,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step369775 : Forces 13 101 14 [1,3,0,0,7,5,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step290560 : Forces 13 101 13 [1,3,0,0,7,5,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step369772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369773⟩, step369774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200378 : Forces 13 101 12 [1,3,0,0,7,5,10,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290560
  decide +kernel

theorem step369776 : Forces 13 101 14 [1,3,0,0,7,5,10,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step369777 : Forces 13 101 14 [1,3,13,0,7,5,10,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369778 : Forces 13 101 14 [1,3,0,13,7,5,10,0,9,11,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step369779 : Forces 13 101 14 [1,3,0,0,7,5,10,13,9,11,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step290561 : Forces 13 101 13 [1,3,0,0,7,5,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step369776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369777⟩, step369778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200379 : Forces 13 101 12 [1,3,0,0,7,5,10,0,9,11,6,2] [] Required := by
  refine advance 4 6 ?_ step290561
  decide +kernel

theorem step126353 : Forces 13 101 11 [1,3,0,0,7,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step200375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200376⟩, step200377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200378⟩, True.intro⟩, step200379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200380 : Forces 13 101 12 [1,3,0,0,7,5,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step369780 : Forces 13 101 14 [1,3,11,0,7,5,0,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step369781 : Forces 13 101 14 [1,3,11,13,7,5,0,10,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step445973 : Forces 13 101 17 [1,3,11,0,7,5,13,10,9,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445974 : Forces 13 101 17 [1,3,11,16,7,5,13,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step445975 : Forces 13 101 17 [1,3,11,0,7,5,13,10,9,16,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step436538 : Forces 13 101 16 [1,3,11,0,7,5,13,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step445973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414481 : Forces 13 101 15 [1,3,11,0,7,5,13,10,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step436538
  decide +kernel

theorem step369782 : Forces 13 101 14 [1,3,11,0,7,5,13,10,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step414481
  decide +kernel

theorem step369783 : Forces 13 101 14 [1,3,11,0,7,5,0,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290562 : Forces 13 101 13 [1,3,11,0,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step369780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369781⟩, True.intro⟩, True.intro⟩, step369782⟩, True.intro⟩, True.intro⟩, step369783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200381 : Forces 13 101 12 [1,3,11,0,7,5,0,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290562
  decide +kernel

theorem step369784 : Forces 13 101 14 [1,3,0,11,7,5,0,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step369785 : Forces 13 101 14 [1,3,13,11,7,5,0,10,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step369786 : Forces 13 101 14 [1,3,0,11,7,5,13,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step369787 : Forces 13 101 14 [1,3,0,11,7,5,0,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290563 : Forces 13 101 13 [1,3,0,11,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step369784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369786⟩, True.intro⟩, True.intro⟩, step369787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200382 : Forces 13 101 12 [1,3,0,11,7,5,0,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290563
  decide +kernel

theorem step369788 : Forces 13 101 14 [1,3,0,0,7,5,11,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369789 : Forces 13 101 14 [1,3,13,0,7,5,11,10,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step414482 : Forces 13 101 15 [1,3,0,13,7,5,11,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414483 : Forces 13 101 15 [1,3,14,13,7,5,11,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step414484 : Forces 13 101 15 [1,3,0,13,7,5,11,10,9,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step369790 : Forces 13 101 14 [1,3,0,13,7,5,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step414482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369791 : Forces 13 101 14 [1,3,0,0,7,5,11,10,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step290564 : Forces 13 101 13 [1,3,0,0,7,5,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step369788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369789⟩, step369790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200383 : Forces 13 101 12 [1,3,0,0,7,5,11,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step290564
  decide +kernel

theorem step200384 : Forces 13 101 12 [1,3,0,0,7,5,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126354 : Forces 13 101 11 [1,3,0,0,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step200380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200381⟩, step200382⟩, True.intro⟩, True.intro⟩, step200383⟩, True.intro⟩, True.intro⟩, step200384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200385 : Forces 13 101 12 [1,3,0,0,7,5,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step200386 : Forces 13 101 12 [1,3,11,0,7,5,0,0,9,10,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x113c73982908),(3334,p 0x44739c2108)] ?_
  decide +kernel

theorem step200387 : Forces 13 101 12 [1,3,0,11,7,5,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step200388 : Forces 13 101 12 [1,3,0,0,7,5,11,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step369792 : Forces 13 101 14 [1,3,0,0,7,5,0,11,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369793 : Forces 13 101 14 [1,3,13,0,7,5,0,11,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369794 : Forces 13 101 14 [1,3,0,13,7,5,0,11,9,10,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step369795 : Forces 13 101 14 [1,3,0,0,7,5,13,11,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step290565 : Forces 13 101 13 [1,3,0,0,7,5,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step369792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369793⟩, step369794⟩, True.intro⟩, True.intro⟩, step369795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200389 : Forces 13 101 12 [1,3,0,0,7,5,0,11,9,10,6,2] [] Required := by
  refine advance 4 6 ?_ step290565
  decide +kernel

theorem step126355 : Forces 13 101 11 [1,3,0,0,7,5,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step200385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200386⟩, step200387⟩, True.intro⟩, True.intro⟩, step200388⟩, step200389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69378 : Forces 13 101 10 [1,3,0,0,7,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step126350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126351⟩, step126352⟩, True.intro⟩, True.intro⟩, step126353⟩, step126354⟩, True.intro⟩, step126355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126356 : Forces 13 101 11 [1,3,0,0,7,5,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step126357 : Forces 13 101 11 [1,3,10,0,7,5,0,0,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x5513c73982908)] ?_
  decide +kernel

theorem step126358 : Forces 13 101 11 [1,3,0,10,7,5,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step126359 : Forces 13 101 11 [1,3,0,0,7,5,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step200390 : Forces 13 101 12 [1,3,0,0,7,5,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step200391 : Forces 13 101 12 [1,3,11,0,7,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step369796 : Forces 13 101 14 [1,3,0,11,7,5,0,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step369797 : Forces 13 101 14 [1,3,13,11,7,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369798 : Forces 13 101 14 [1,3,0,11,7,5,13,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step369799 : Forces 13 101 14 [1,3,0,11,7,5,0,10,13,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step290566 : Forces 13 101 13 [1,3,0,11,7,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step369796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369798⟩, True.intro⟩, step369799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200392 : Forces 13 101 12 [1,3,0,11,7,5,0,10,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step290566
  decide +kernel

theorem step369800 : Forces 13 101 14 [1,3,0,0,7,5,11,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step369801 : Forces 13 101 14 [1,3,13,0,7,5,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414485 : Forces 13 101 15 [1,3,0,13,7,5,11,10,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414486 : Forces 13 101 15 [1,3,14,13,7,5,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414487 : Forces 13 101 15 [1,3,0,13,7,5,11,10,14,9,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step369802 : Forces 13 101 14 [1,3,0,13,7,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step414485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369803 : Forces 13 101 14 [1,3,0,0,7,5,11,10,13,9,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step290567 : Forces 13 101 13 [1,3,0,0,7,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step369800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369801⟩, step369802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200393 : Forces 13 101 12 [1,3,0,0,7,5,11,10,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step290567
  decide +kernel

theorem step369804 : Forces 13 101 14 [1,3,0,0,7,5,0,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369805 : Forces 13 101 14 [1,3,13,0,7,5,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369806 : Forces 13 101 14 [1,3,0,13,7,5,0,10,11,9,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step369807 : Forces 13 101 14 [1,3,0,0,7,5,13,10,11,9,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step290568 : Forces 13 101 13 [1,3,0,0,7,5,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step369804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369805⟩, step369806⟩, True.intro⟩, True.intro⟩, step369807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200394 : Forces 13 101 12 [1,3,0,0,7,5,0,10,11,9,6,2] [] Required := by
  refine advance 4 6 ?_ step290568
  decide +kernel

theorem step126360 : Forces 13 101 11 [1,3,0,0,7,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step200390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200391⟩, step200392⟩, True.intro⟩, True.intro⟩, step200393⟩, True.intro⟩, step200394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200395 : Forces 13 101 12 [1,3,0,0,7,5,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step200396 : Forces 13 101 12 [1,3,11,0,7,5,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step369808 : Forces 13 101 14 [1,3,0,11,7,5,0,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step369809 : Forces 13 101 14 [1,3,13,11,7,5,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369810 : Forces 13 101 14 [1,3,0,11,7,5,13,0,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step369811 : Forces 13 101 14 [1,3,0,11,7,5,0,13,10,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step290569 : Forces 13 101 13 [1,3,0,11,7,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step369808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369810⟩, step369811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200397 : Forces 13 101 12 [1,3,0,11,7,5,0,0,10,9,6,2] [] Required := by
  refine advance 4 6 ?_ step290569
  decide +kernel

theorem step200398 : Forces 13 101 12 [1,3,0,0,7,5,11,0,10,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step369812 : Forces 13 101 14 [1,3,0,0,7,5,0,11,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369813 : Forces 13 101 14 [1,3,13,0,7,5,0,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369814 : Forces 13 101 14 [1,3,0,13,7,5,0,11,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step369815 : Forces 13 101 14 [1,3,0,0,7,5,13,11,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step290570 : Forces 13 101 13 [1,3,0,0,7,5,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step369812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369813⟩, step369814⟩, True.intro⟩, True.intro⟩, step369815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200399 : Forces 13 101 12 [1,3,0,0,7,5,0,11,10,9,6,2] [] Required := by
  refine advance 4 6 ?_ step290570
  decide +kernel

theorem step126361 : Forces 13 101 11 [1,3,0,0,7,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step200395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200396⟩, step200397⟩, True.intro⟩, True.intro⟩, step200398⟩, step200399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69379 : Forces 13 101 10 [1,3,0,0,7,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step126356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126357⟩, step126358⟩, True.intro⟩, True.intro⟩, step126359⟩, step126360⟩, step126361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32471 : Forces 13 101 9 [1,3,0,0,7,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step69373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69374⟩, step69375⟩, True.intro⟩, True.intro⟩, step69376⟩, step69377⟩, step69378⟩, step69379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14502 : Forces 13 101 8 [1,3,0,0,7,5,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32471
  decide +kernel

end Pure13L101
