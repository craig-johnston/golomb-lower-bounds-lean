import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65363 : Forces 13 101 10 [1,6,0,0,0,4,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step120268 : Forces 13 101 11 [1,6,9,0,0,4,0,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step191518 : Forces 13 101 12 [1,6,9,10,0,4,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191519 : Forces 13 101 12 [1,6,9,10,11,4,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step191520 : Forces 13 101 12 [1,6,9,10,0,4,11,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step191521 : Forces 13 101 12 [1,6,9,10,0,4,0,8,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step191522 : Forces 13 101 12 [1,6,9,10,0,4,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120269 : Forces 13 101 11 [1,6,9,10,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191519⟩, True.intro⟩, step191520⟩, True.intro⟩, step191521⟩, step191522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191523 : Forces 13 101 12 [1,6,9,0,10,4,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step279416 : Forces 13 101 13 [1,6,9,11,10,4,0,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step279417 : Forces 13 101 13 [1,6,9,11,10,4,12,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step279418 : Forces 13 101 13 [1,6,9,11,10,4,0,8,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step279419 : Forces 13 101 13 [1,6,9,11,10,4,0,8,0,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191524 : Forces 13 101 12 [1,6,9,11,10,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279417⟩, True.intro⟩, step279418⟩, step279419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191525 : Forces 13 101 12 [1,6,9,0,10,4,11,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step279420 : Forces 13 101 13 [1,6,9,0,10,4,0,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363400 : Forces 13 101 14 [1,6,9,12,10,4,0,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step363401 : Forces 13 101 14 [1,6,9,12,10,4,13,8,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step363402 : Forces 13 101 14 [1,6,9,12,10,4,0,8,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279421 : Forces 13 101 13 [1,6,9,12,10,4,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step363400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363401⟩, True.intro⟩, True.intro⟩, step363402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279422 : Forces 13 101 13 [1,6,9,0,10,4,12,8,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step279423 : Forces 13 101 13 [1,6,9,0,10,4,0,8,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191526 : Forces 13 101 12 [1,6,9,0,10,4,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step279420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279421⟩, True.intro⟩, True.intro⟩, step279422⟩, True.intro⟩, True.intro⟩, step279423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191527 : Forces 13 101 12 [1,6,9,0,10,4,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120270 : Forces 13 101 11 [1,6,9,0,10,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191524⟩, True.intro⟩, True.intro⟩, step191525⟩, True.intro⟩, step191526⟩, step191527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191528 : Forces 13 101 12 [1,6,9,0,0,4,10,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step279424 : Forces 13 101 13 [1,6,9,11,0,4,10,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step279425 : Forces 13 101 13 [1,6,9,11,12,4,10,8,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step279426 : Forces 13 101 13 [1,6,9,11,0,4,10,8,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step279427 : Forces 13 101 13 [1,6,9,11,0,4,10,8,0,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191529 : Forces 13 101 12 [1,6,9,11,0,4,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279426⟩, step279427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191530 : Forces 13 101 12 [1,6,9,0,11,4,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step279428 : Forces 13 101 13 [1,6,9,0,0,4,10,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step363403 : Forces 13 101 14 [1,6,9,12,0,4,10,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step363404 : Forces 13 101 14 [1,6,9,12,13,4,10,8,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step363405 : Forces 13 101 14 [1,6,9,12,0,4,10,8,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step279429 : Forces 13 101 13 [1,6,9,12,0,4,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step363403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279430 : Forces 13 101 13 [1,6,9,0,12,4,10,8,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step279431 : Forces 13 101 13 [1,6,9,0,0,4,10,8,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191531 : Forces 13 101 12 [1,6,9,0,0,4,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step279428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279429⟩, step279430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191532 : Forces 13 101 12 [1,6,9,0,0,4,10,8,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120271 : Forces 13 101 11 [1,6,9,0,0,4,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191529⟩, step191530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191531⟩, step191532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191533 : Forces 13 101 12 [1,6,9,0,0,4,0,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step279432 : Forces 13 101 13 [1,6,9,11,0,4,0,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279433 : Forces 13 101 13 [1,6,9,11,12,4,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step279434 : Forces 13 101 13 [1,6,9,11,0,4,12,8,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step279435 : Forces 13 101 13 [1,6,9,11,0,4,0,8,10,12,2,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step191534 : Forces 13 101 12 [1,6,9,11,0,4,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step279432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279433⟩, True.intro⟩, step279434⟩, True.intro⟩, True.intro⟩, step279435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191535 : Forces 13 101 12 [1,6,9,0,11,4,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step191536 : Forces 13 101 12 [1,6,9,0,0,4,11,8,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step191537 : Forces 13 101 12 [1,6,9,0,0,4,0,8,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120272 : Forces 13 101 11 [1,6,9,0,0,4,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step191533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191534⟩, step191535⟩, True.intro⟩, step191536⟩, True.intro⟩, True.intro⟩, step191537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120273 : Forces 13 101 11 [1,6,9,0,0,4,0,8,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65364 : Forces 13 101 10 [1,6,9,0,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step120268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120269⟩, step120270⟩, True.intro⟩, step120271⟩, True.intro⟩, step120272⟩, step120273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120274 : Forces 13 101 11 [1,6,0,9,0,4,0,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191538 : Forces 13 101 12 [1,6,10,9,0,4,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191539 : Forces 13 101 12 [1,6,10,9,11,4,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step191540 : Forces 13 101 12 [1,6,10,9,0,4,11,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step191541 : Forces 13 101 12 [1,6,10,9,0,4,0,8,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step191542 : Forces 13 101 12 [1,6,10,9,0,4,0,8,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120275 : Forces 13 101 11 [1,6,10,9,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191539⟩, True.intro⟩, step191540⟩, True.intro⟩, step191541⟩, step191542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191543 : Forces 13 101 12 [1,6,0,9,10,4,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step279436 : Forces 13 101 13 [1,6,11,9,10,4,0,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step279437 : Forces 13 101 13 [1,6,11,9,10,4,12,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step279438 : Forces 13 101 13 [1,6,11,9,10,4,0,8,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step279439 : Forces 13 101 13 [1,6,11,9,10,4,0,8,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191544 : Forces 13 101 12 [1,6,11,9,10,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279437⟩, True.intro⟩, step279438⟩, step279439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191545 : Forces 13 101 12 [1,6,0,9,10,4,11,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step191546 : Forces 13 101 12 [1,6,0,9,10,4,0,8,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step279440 : Forces 13 101 13 [1,6,0,9,10,4,0,8,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step279441 : Forces 13 101 13 [1,6,12,9,10,4,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step279442 : Forces 13 101 13 [1,6,0,9,10,4,12,8,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step279443 : Forces 13 101 13 [1,6,0,9,10,4,0,8,12,11,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step191547 : Forces 13 101 12 [1,6,0,9,10,4,0,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step279440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279442⟩, True.intro⟩, step279443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120276 : Forces 13 101 11 [1,6,0,9,10,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191545⟩, True.intro⟩, step191546⟩, step191547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191548 : Forces 13 101 12 [1,6,0,9,0,4,10,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step191549 : Forces 13 101 12 [1,6,11,9,0,4,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step279444 : Forces 13 101 13 [1,6,0,9,11,4,10,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step279445 : Forces 13 101 13 [1,6,12,9,11,4,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step279446 : Forces 13 101 13 [1,6,0,9,11,4,10,8,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step279447 : Forces 13 101 13 [1,6,0,9,11,4,10,8,0,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191550 : Forces 13 101 12 [1,6,0,9,11,4,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279446⟩, step279447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279448 : Forces 13 101 13 [1,6,0,9,0,4,10,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279449 : Forces 13 101 13 [1,6,12,9,0,4,10,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step363406 : Forces 13 101 14 [1,6,0,9,12,4,10,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363407 : Forces 13 101 14 [1,6,13,9,12,4,10,8,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step363408 : Forces 13 101 14 [1,6,0,9,12,4,10,8,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step279450 : Forces 13 101 13 [1,6,0,9,12,4,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step363406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279451 : Forces 13 101 13 [1,6,0,9,0,4,10,8,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191551 : Forces 13 101 12 [1,6,0,9,0,4,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step279448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279449⟩, True.intro⟩, step279450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279452 : Forces 13 101 13 [1,6,0,9,0,4,10,8,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step279453 : Forces 13 101 13 [1,6,12,9,0,4,10,8,0,11,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step279454 : Forces 13 101 13 [1,6,0,9,12,4,10,8,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279455 : Forces 13 101 13 [1,6,0,9,0,4,10,8,12,11,2,3] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step191552 : Forces 13 101 12 [1,6,0,9,0,4,10,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step279452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279453⟩, True.intro⟩, step279454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120277 : Forces 13 101 11 [1,6,0,9,0,4,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191549⟩, True.intro⟩, step191550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191551⟩, step191552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191553 : Forces 13 101 12 [1,6,0,9,0,4,0,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191554 : Forces 13 101 12 [1,6,11,9,0,4,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step279456 : Forces 13 101 13 [1,6,0,9,11,4,0,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279457 : Forces 13 101 13 [1,6,12,9,11,4,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279458 : Forces 13 101 13 [1,6,0,9,11,4,12,8,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step279459 : Forces 13 101 13 [1,6,0,9,11,4,0,8,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step191555 : Forces 13 101 12 [1,6,0,9,11,4,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step279456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279458⟩, True.intro⟩, True.intro⟩, step279459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279460 : Forces 13 101 13 [1,6,0,9,0,4,11,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279461 : Forces 13 101 13 [1,6,12,9,0,4,11,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step363409 : Forces 13 101 14 [1,6,0,9,12,4,11,8,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363410 : Forces 13 101 14 [1,6,13,9,12,4,11,8,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step363411 : Forces 13 101 14 [1,6,0,9,12,4,11,8,10,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279462 : Forces 13 101 13 [1,6,0,9,12,4,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step363409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279463 : Forces 13 101 13 [1,6,0,9,0,4,11,8,10,12,2,3] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step191556 : Forces 13 101 12 [1,6,0,9,0,4,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step279460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279461⟩, True.intro⟩, step279462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279464 : Forces 13 101 13 [1,6,0,9,0,4,0,8,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279465 : Forces 13 101 13 [1,6,12,9,0,4,0,8,10,11,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step279466 : Forces 13 101 13 [1,6,0,9,12,4,0,8,10,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279467 : Forces 13 101 13 [1,6,0,9,0,4,12,8,10,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step191557 : Forces 13 101 12 [1,6,0,9,0,4,0,8,10,11,2,3] [] Required := by
  refine splitGap ?_ step279464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279465⟩, True.intro⟩, step279466⟩, True.intro⟩, step279467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120278 : Forces 13 101 11 [1,6,0,9,0,4,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step191553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191554⟩, True.intro⟩, step191555⟩, True.intro⟩, step191556⟩, True.intro⟩, True.intro⟩, step191557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191558 : Forces 13 101 12 [1,6,0,9,0,4,0,8,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step363412 : Forces 13 101 14 [1,6,11,9,0,4,0,8,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step363413 : Forces 13 101 14 [1,6,11,9,13,4,0,8,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step363414 : Forces 13 101 14 [1,6,11,9,0,4,13,8,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step363415 : Forces 13 101 14 [1,6,11,9,0,4,0,8,13,10,2,3] [] Required := by
  refine priced 4 [(1,p 0x1120e61a3148)] ?_
  decide +kernel

theorem step279468 : Forces 13 101 13 [1,6,11,9,0,4,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step363412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363413⟩, True.intro⟩, step363414⟩, True.intro⟩, step363415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191559 : Forces 13 101 12 [1,6,11,9,0,4,0,8,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step279468
  decide +kernel

theorem step191560 : Forces 13 101 12 [1,6,0,9,11,4,0,8,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step191561 : Forces 13 101 12 [1,6,0,9,0,4,11,8,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step191562 : Forces 13 101 12 [1,6,0,9,0,4,0,8,11,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step120279 : Forces 13 101 11 [1,6,0,9,0,4,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step191558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191559⟩, True.intro⟩, step191560⟩, True.intro⟩, step191561⟩, True.intro⟩, step191562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65365 : Forces 13 101 10 [1,6,0,9,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step120274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120275⟩, True.intro⟩, step120276⟩, True.intro⟩, step120277⟩, True.intro⟩, step120278⟩, step120279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120280 : Forces 13 101 11 [1,6,0,0,9,4,0,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step191563 : Forces 13 101 12 [1,6,10,0,9,4,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step279469 : Forces 13 101 13 [1,6,10,11,9,4,0,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step279470 : Forces 13 101 13 [1,6,10,11,9,4,12,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step279471 : Forces 13 101 13 [1,6,10,11,9,4,0,8,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step279472 : Forces 13 101 13 [1,6,10,11,9,4,0,8,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191564 : Forces 13 101 12 [1,6,10,11,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279470⟩, True.intro⟩, step279471⟩, step279472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279473 : Forces 13 101 13 [1,6,10,0,9,4,11,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step279474 : Forces 13 101 13 [1,6,10,12,9,4,11,8,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x65931281293894984a4a),(1333,p 0xca64a50)] ?_
  decide +kernel

theorem step411322 : Forces 13 101 15 [1,6,10,0,9,4,11,8,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411323 : Forces 13 101 15 [1,6,10,14,9,4,11,8,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step411324 : Forces 13 101 15 [1,6,10,0,9,4,11,8,12,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363416 : Forces 13 101 14 [1,6,10,0,9,4,11,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step411322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279475 : Forces 13 101 13 [1,6,10,0,9,4,11,8,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363416
  decide +kernel

theorem step279476 : Forces 13 101 13 [1,6,10,0,9,4,11,8,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191565 : Forces 13 101 12 [1,6,10,0,9,4,11,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279475⟩, step279476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279477 : Forces 13 101 13 [1,6,10,0,9,4,0,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279478 : Forces 13 101 13 [1,6,10,12,9,4,0,8,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step279479 : Forces 13 101 13 [1,6,10,0,9,4,12,8,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step279480 : Forces 13 101 13 [1,6,10,0,9,4,0,8,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191566 : Forces 13 101 12 [1,6,10,0,9,4,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step279477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279478⟩, True.intro⟩, True.intro⟩, step279479⟩, True.intro⟩, True.intro⟩, step279480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191567 : Forces 13 101 12 [1,6,10,0,9,4,0,8,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120281 : Forces 13 101 11 [1,6,10,0,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191564⟩, True.intro⟩, True.intro⟩, step191565⟩, True.intro⟩, step191566⟩, step191567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191568 : Forces 13 101 12 [1,6,0,10,9,4,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step279481 : Forces 13 101 13 [1,6,11,10,9,4,0,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step279482 : Forces 13 101 13 [1,6,11,10,9,4,12,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step279483 : Forces 13 101 13 [1,6,11,10,9,4,0,8,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step279484 : Forces 13 101 13 [1,6,11,10,9,4,0,8,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191569 : Forces 13 101 12 [1,6,11,10,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279482⟩, True.intro⟩, step279483⟩, step279484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191570 : Forces 13 101 12 [1,6,0,10,9,4,11,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step191571 : Forces 13 101 12 [1,6,0,10,9,4,0,8,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step191572 : Forces 13 101 12 [1,6,0,10,9,4,0,8,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120282 : Forces 13 101 11 [1,6,0,10,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191570⟩, True.intro⟩, step191571⟩, step191572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191573 : Forces 13 101 12 [1,6,0,0,9,4,10,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step191574 : Forces 13 101 12 [1,6,11,0,9,4,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step279485 : Forces 13 101 13 [1,6,0,11,9,4,10,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step279486 : Forces 13 101 13 [1,6,12,11,9,4,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step279487 : Forces 13 101 13 [1,6,0,11,9,4,10,8,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step279488 : Forces 13 101 13 [1,6,0,11,9,4,10,8,0,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191575 : Forces 13 101 12 [1,6,0,11,9,4,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279487⟩, step279488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279489 : Forces 13 101 13 [1,6,0,0,9,4,10,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279490 : Forces 13 101 13 [1,6,12,0,9,4,10,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step435477 : Forces 13 101 16 [1,6,0,12,9,4,10,8,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435478 : Forces 13 101 16 [1,6,15,12,9,4,10,8,11,0,2,3] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step435479 : Forces 13 101 16 [1,6,0,12,9,4,10,8,11,15,2,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step411325 : Forces 13 101 15 [1,6,0,12,9,4,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step435477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363417 : Forces 13 101 14 [1,6,0,12,9,4,10,8,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411325
  decide +kernel

theorem step279491 : Forces 13 101 13 [1,6,0,12,9,4,10,8,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363417
  decide +kernel

theorem step279492 : Forces 13 101 13 [1,6,0,0,9,4,10,8,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191576 : Forces 13 101 12 [1,6,0,0,9,4,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step279489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279490⟩, step279491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191577 : Forces 13 101 12 [1,6,0,0,9,4,10,8,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120283 : Forces 13 101 11 [1,6,0,0,9,4,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191574⟩, step191575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191576⟩, step191577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191578 : Forces 13 101 12 [1,6,0,0,9,4,0,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step191579 : Forces 13 101 12 [1,6,11,0,9,4,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step279493 : Forces 13 101 13 [1,6,0,11,9,4,0,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279494 : Forces 13 101 13 [1,6,12,11,9,4,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279495 : Forces 13 101 13 [1,6,0,11,9,4,12,8,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step279496 : Forces 13 101 13 [1,6,0,11,9,4,0,8,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step191580 : Forces 13 101 12 [1,6,0,11,9,4,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step279493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279495⟩, True.intro⟩, True.intro⟩, step279496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279497 : Forces 13 101 13 [1,6,0,0,9,4,11,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279498 : Forces 13 101 13 [1,6,12,0,9,4,11,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step411326 : Forces 13 101 15 [1,6,0,12,9,4,11,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411327 : Forces 13 101 15 [1,6,14,12,9,4,11,8,10,0,2,3] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step411328 : Forces 13 101 15 [1,6,0,12,9,4,11,8,10,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363418 : Forces 13 101 14 [1,6,0,12,9,4,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step411326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279499 : Forces 13 101 13 [1,6,0,12,9,4,11,8,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363418
  decide +kernel

theorem step279500 : Forces 13 101 13 [1,6,0,0,9,4,11,8,10,12,2,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step191581 : Forces 13 101 12 [1,6,0,0,9,4,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step279497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279498⟩, step279499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191582 : Forces 13 101 12 [1,6,0,0,9,4,0,8,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120284 : Forces 13 101 11 [1,6,0,0,9,4,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step191578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191579⟩, step191580⟩, True.intro⟩, True.intro⟩, step191581⟩, True.intro⟩, True.intro⟩, step191582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120285 : Forces 13 101 11 [1,6,0,0,9,4,0,8,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step65366 : Forces 13 101 10 [1,6,0,0,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step120280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120281⟩, step120282⟩, True.intro⟩, True.intro⟩, step120283⟩, True.intro⟩, step120284⟩, step120285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120286 : Forces 13 101 11 [1,6,0,0,0,4,9,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step120287 : Forces 13 101 11 [1,6,10,0,0,4,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step191583 : Forces 13 101 12 [1,6,0,10,0,4,9,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step191584 : Forces 13 101 12 [1,6,11,10,0,4,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step191585 : Forces 13 101 12 [1,6,0,10,11,4,9,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step279501 : Forces 13 101 13 [1,6,0,10,0,4,9,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279502 : Forces 13 101 13 [1,6,12,10,0,4,9,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step411329 : Forces 13 101 15 [1,6,0,10,12,4,9,8,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411330 : Forces 13 101 15 [1,6,14,10,12,4,9,8,11,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step411331 : Forces 13 101 15 [1,6,0,10,12,4,9,8,11,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step363419 : Forces 13 101 14 [1,6,0,10,12,4,9,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step411329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279503 : Forces 13 101 13 [1,6,0,10,12,4,9,8,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363419
  decide +kernel

theorem step279504 : Forces 13 101 13 [1,6,0,10,0,4,9,8,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step191586 : Forces 13 101 12 [1,6,0,10,0,4,9,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step279501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279502⟩, True.intro⟩, step279503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191587 : Forces 13 101 12 [1,6,0,10,0,4,9,8,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120288 : Forces 13 101 11 [1,6,0,10,0,4,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191584⟩, True.intro⟩, step191585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191586⟩, step191587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191588 : Forces 13 101 12 [1,6,0,0,10,4,9,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step191589 : Forces 13 101 12 [1,6,11,0,10,4,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step191590 : Forces 13 101 12 [1,6,0,11,10,4,9,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step279505 : Forces 13 101 13 [1,6,0,0,10,4,9,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279506 : Forces 13 101 13 [1,6,12,0,10,4,9,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step435480 : Forces 13 101 16 [1,6,0,12,10,4,9,8,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435481 : Forces 13 101 16 [1,6,15,12,10,4,9,8,11,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step435482 : Forces 13 101 16 [1,6,0,12,10,4,9,8,11,15,2,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step411332 : Forces 13 101 15 [1,6,0,12,10,4,9,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step435480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363420 : Forces 13 101 14 [1,6,0,12,10,4,9,8,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step411332
  decide +kernel

theorem step279507 : Forces 13 101 13 [1,6,0,12,10,4,9,8,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363420
  decide +kernel

theorem step279508 : Forces 13 101 13 [1,6,0,0,10,4,9,8,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step191591 : Forces 13 101 12 [1,6,0,0,10,4,9,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step279505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279506⟩, step279507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191592 : Forces 13 101 12 [1,6,0,0,10,4,9,8,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120289 : Forces 13 101 11 [1,6,0,0,10,4,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step191588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191589⟩, step191590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191591⟩, step191592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191593 : Forces 13 101 12 [1,6,0,0,0,4,9,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step191594 : Forces 13 101 12 [1,6,11,0,0,4,9,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step279509 : Forces 13 101 13 [1,6,0,11,0,4,9,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279510 : Forces 13 101 13 [1,6,12,11,0,4,9,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279511 : Forces 13 101 13 [1,6,0,11,12,4,9,8,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step279512 : Forces 13 101 13 [1,6,0,11,0,4,9,8,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step191595 : Forces 13 101 12 [1,6,0,11,0,4,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step279509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279510⟩, True.intro⟩, step279511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279513 : Forces 13 101 13 [1,6,0,0,11,4,9,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279514 : Forces 13 101 13 [1,6,12,0,11,4,9,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279515 : Forces 13 101 13 [1,6,0,12,11,4,9,8,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step279516 : Forces 13 101 13 [1,6,0,0,11,4,9,8,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step191596 : Forces 13 101 12 [1,6,0,0,11,4,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step279513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279514⟩, step279515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191597 : Forces 13 101 12 [1,6,0,0,0,4,9,8,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120290 : Forces 13 101 11 [1,6,0,0,0,4,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step191593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191594⟩, step191595⟩, step191596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120291 : Forces 13 101 11 [1,6,0,0,0,4,9,8,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step65367 : Forces 13 101 10 [1,6,0,0,0,4,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step120286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120287⟩, step120288⟩, step120289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120290⟩, step120291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120292 : Forces 13 101 11 [1,6,0,0,0,4,0,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step120293 : Forces 13 101 11 [1,6,10,0,0,4,0,8,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step191598 : Forces 13 101 12 [1,6,0,10,0,4,0,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191599 : Forces 13 101 12 [1,6,11,10,0,4,0,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step279517 : Forces 13 101 13 [1,6,0,10,11,4,0,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363421 : Forces 13 101 14 [1,6,12,10,11,4,0,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step363422 : Forces 13 101 14 [1,6,12,10,11,4,13,8,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step363423 : Forces 13 101 14 [1,6,12,10,11,4,0,8,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step279518 : Forces 13 101 13 [1,6,12,10,11,4,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step363421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363422⟩, True.intro⟩, True.intro⟩, step363423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363424 : Forces 13 101 14 [1,6,0,10,11,4,12,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363425 : Forces 13 101 14 [1,6,13,10,11,4,12,8,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step363426 : Forces 13 101 14 [1,6,0,10,11,4,12,8,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step279519 : Forces 13 101 13 [1,6,0,10,11,4,12,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step363424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279520 : Forces 13 101 13 [1,6,0,10,11,4,0,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191600 : Forces 13 101 12 [1,6,0,10,11,4,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step279517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279519⟩, True.intro⟩, True.intro⟩, step279520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279521 : Forces 13 101 13 [1,6,0,10,0,4,11,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279522 : Forces 13 101 13 [1,6,12,10,0,4,11,8,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step363427 : Forces 13 101 14 [1,6,0,10,12,4,11,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363428 : Forces 13 101 14 [1,6,13,10,12,4,11,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step363429 : Forces 13 101 14 [1,6,0,10,12,4,11,8,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279523 : Forces 13 101 13 [1,6,0,10,12,4,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step363427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279524 : Forces 13 101 13 [1,6,0,10,0,4,11,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191601 : Forces 13 101 12 [1,6,0,10,0,4,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step279521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279522⟩, True.intro⟩, step279523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191602 : Forces 13 101 12 [1,6,0,10,0,4,0,8,9,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step120294 : Forces 13 101 11 [1,6,0,10,0,4,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step191598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191599⟩, True.intro⟩, step191600⟩, True.intro⟩, step191601⟩, True.intro⟩, True.intro⟩, step191602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191603 : Forces 13 101 12 [1,6,0,0,10,4,0,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step191604 : Forces 13 101 12 [1,6,11,0,10,4,0,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step279525 : Forces 13 101 13 [1,6,0,11,10,4,0,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363430 : Forces 13 101 14 [1,6,12,11,10,4,0,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step363431 : Forces 13 101 14 [1,6,12,11,10,4,13,8,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step363432 : Forces 13 101 14 [1,6,12,11,10,4,0,8,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step279526 : Forces 13 101 13 [1,6,12,11,10,4,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step363430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363431⟩, True.intro⟩, True.intro⟩, step363432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363433 : Forces 13 101 14 [1,6,0,11,10,4,12,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363434 : Forces 13 101 14 [1,6,13,11,10,4,12,8,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step363435 : Forces 13 101 14 [1,6,0,11,10,4,12,8,9,13,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step279527 : Forces 13 101 13 [1,6,0,11,10,4,12,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step363433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279528 : Forces 13 101 13 [1,6,0,11,10,4,0,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191605 : Forces 13 101 12 [1,6,0,11,10,4,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step279525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279527⟩, True.intro⟩, True.intro⟩, step279528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279529 : Forces 13 101 13 [1,6,0,0,10,4,11,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279530 : Forces 13 101 13 [1,6,12,0,10,4,11,8,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step363436 : Forces 13 101 14 [1,6,0,12,10,4,11,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363437 : Forces 13 101 14 [1,6,13,12,10,4,11,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step363438 : Forces 13 101 14 [1,6,0,12,10,4,11,8,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279531 : Forces 13 101 13 [1,6,0,12,10,4,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step363436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279532 : Forces 13 101 13 [1,6,0,0,10,4,11,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191606 : Forces 13 101 12 [1,6,0,0,10,4,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step279529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279530⟩, step279531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191607 : Forces 13 101 12 [1,6,0,0,10,4,0,8,9,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step120295 : Forces 13 101 11 [1,6,0,0,10,4,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step191603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191604⟩, step191605⟩, True.intro⟩, True.intro⟩, step191606⟩, True.intro⟩, True.intro⟩, step191607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191608 : Forces 13 101 12 [1,6,0,0,0,4,10,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step191609 : Forces 13 101 12 [1,6,11,0,0,4,10,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step279533 : Forces 13 101 13 [1,6,0,11,0,4,10,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279534 : Forces 13 101 13 [1,6,12,11,0,4,10,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step279535 : Forces 13 101 13 [1,6,0,11,12,4,10,8,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step279536 : Forces 13 101 13 [1,6,0,11,0,4,10,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191610 : Forces 13 101 12 [1,6,0,11,0,4,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step279533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279534⟩, True.intro⟩, step279535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279537 : Forces 13 101 13 [1,6,0,0,11,4,10,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279538 : Forces 13 101 13 [1,6,12,0,11,4,10,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step279539 : Forces 13 101 13 [1,6,0,12,11,4,10,8,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step279540 : Forces 13 101 13 [1,6,0,0,11,4,10,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191611 : Forces 13 101 12 [1,6,0,0,11,4,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step279537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279538⟩, step279539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191612 : Forces 13 101 12 [1,6,0,0,0,4,10,8,9,11,2,3] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step120296 : Forces 13 101 11 [1,6,0,0,0,4,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step191608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191609⟩, step191610⟩, step191611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120297 : Forces 13 101 11 [1,6,0,0,0,4,0,8,9,10,2,3] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step65368 : Forces 13 101 10 [1,6,0,0,0,4,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step120292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120293⟩, step120294⟩, step120295⟩, True.intro⟩, step120296⟩, True.intro⟩, True.intro⟩, step120297⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
