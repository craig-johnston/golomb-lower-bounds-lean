import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23635 : Forces 13 101 9 [1,2,0,0,0,5,0,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23636 : Forces 13 101 9 [1,2,8,0,0,5,0,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step52830 : Forces 13 101 10 [1,2,0,8,0,5,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52831 : Forces 13 101 10 [1,2,9,8,0,5,0,7,0,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step169513 : Forces 13 101 12 [1,2,0,8,9,5,0,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step169514 : Forces 13 101 12 [1,2,11,8,9,5,0,7,0,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step169515 : Forces 13 101 12 [1,2,0,8,9,5,11,7,0,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step169516 : Forces 13 101 12 [1,2,0,8,9,5,0,7,11,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step169517 : Forces 13 101 12 [1,2,0,8,9,5,0,7,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step103796 : Forces 13 101 11 [1,2,0,8,9,5,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step169513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169515⟩, True.intro⟩, step169516⟩, step169517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52832 : Forces 13 101 10 [1,2,0,8,9,5,0,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103796
  decide +kernel

theorem step169518 : Forces 13 101 12 [1,2,0,8,0,5,9,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169519 : Forces 13 101 12 [1,2,11,8,0,5,9,7,0,0,6,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step169520 : Forces 13 101 12 [1,2,0,8,11,5,9,7,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step257045 : Forces 13 101 13 [1,2,0,8,0,5,9,7,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257046 : Forces 13 101 13 [1,2,12,8,0,5,9,7,11,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257047 : Forces 13 101 13 [1,2,0,8,12,5,9,7,11,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257048 : Forces 13 101 13 [1,2,0,8,0,5,9,7,11,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step169521 : Forces 13 101 12 [1,2,0,8,0,5,9,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step257045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257046⟩, True.intro⟩, step257047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169522 : Forces 13 101 12 [1,2,0,8,0,5,9,7,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step103797 : Forces 13 101 11 [1,2,0,8,0,5,9,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step169518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169519⟩, True.intro⟩, step169520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169521⟩, step169522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52833 : Forces 13 101 10 [1,2,0,8,0,5,9,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103797
  decide +kernel

theorem step169523 : Forces 13 101 12 [1,2,0,8,0,5,0,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169524 : Forces 13 101 12 [1,2,11,8,0,5,0,7,9,0,6,4] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step169525 : Forces 13 101 12 [1,2,0,8,11,5,0,7,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step169526 : Forces 13 101 12 [1,2,0,8,0,5,11,7,9,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step257049 : Forces 13 101 13 [1,2,0,8,0,5,0,7,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step257050 : Forces 13 101 13 [1,2,12,8,0,5,0,7,9,11,6,4] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step257051 : Forces 13 101 13 [1,2,0,8,12,5,0,7,9,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step257052 : Forces 13 101 13 [1,2,0,8,0,5,12,7,9,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step169527 : Forces 13 101 12 [1,2,0,8,0,5,0,7,9,11,6,4] [] Required := by
  refine splitGap ?_ step257049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257050⟩, True.intro⟩, step257051⟩, True.intro⟩, step257052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103798 : Forces 13 101 11 [1,2,0,8,0,5,0,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step169523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169524⟩, True.intro⟩, step169525⟩, True.intro⟩, step169526⟩, True.intro⟩, True.intro⟩, step169527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52834 : Forces 13 101 10 [1,2,0,8,0,5,0,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103798
  decide +kernel

theorem step169528 : Forces 13 101 12 [1,2,0,8,0,5,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169529 : Forces 13 101 12 [1,2,11,8,0,5,0,7,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step169530 : Forces 13 101 12 [1,2,0,8,11,5,0,7,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step257053 : Forces 13 101 13 [1,2,0,8,0,5,11,7,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257054 : Forces 13 101 13 [1,2,12,8,0,5,11,7,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step350574 : Forces 13 101 14 [1,2,0,8,12,5,11,7,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350575 : Forces 13 101 14 [1,2,13,8,12,5,11,7,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350576 : Forces 13 101 14 [1,2,0,8,12,5,11,7,13,9,6,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step257055 : Forces 13 101 13 [1,2,0,8,12,5,11,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step350574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257056 : Forces 13 101 13 [1,2,0,8,0,5,11,7,12,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step169531 : Forces 13 101 12 [1,2,0,8,0,5,11,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step257053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257054⟩, True.intro⟩, step257055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257057 : Forces 13 101 13 [1,2,0,8,0,5,0,7,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step257058 : Forces 13 101 13 [1,2,12,8,0,5,0,7,11,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step257059 : Forces 13 101 13 [1,2,0,8,12,5,0,7,11,9,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step257060 : Forces 13 101 13 [1,2,0,8,0,5,12,7,11,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step169532 : Forces 13 101 12 [1,2,0,8,0,5,0,7,11,9,6,4] [] Required := by
  refine splitGap ?_ step257057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257058⟩, True.intro⟩, step257059⟩, True.intro⟩, step257060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103799 : Forces 13 101 11 [1,2,0,8,0,5,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step169528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169529⟩, True.intro⟩, step169530⟩, True.intro⟩, step169531⟩, True.intro⟩, step169532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52835 : Forces 13 101 10 [1,2,0,8,0,5,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103799
  decide +kernel

theorem step23637 : Forces 13 101 9 [1,2,0,8,0,5,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step52830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52831⟩, True.intro⟩, step52832⟩, True.intro⟩, step52833⟩, True.intro⟩, step52834⟩, step52835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52836 : Forces 13 101 10 [1,2,0,0,8,5,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52837 : Forces 13 101 10 [1,2,9,0,8,5,0,7,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step52838 : Forces 13 101 10 [1,2,0,9,8,5,0,7,0,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step52839 : Forces 13 101 10 [1,2,0,0,8,5,9,7,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169533 : Forces 13 101 12 [1,2,0,0,8,5,0,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169534 : Forces 13 101 12 [1,2,11,0,8,5,0,7,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step257061 : Forces 13 101 13 [1,2,0,11,8,5,0,7,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257062 : Forces 13 101 13 [1,2,12,11,8,5,0,7,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step257063 : Forces 13 101 13 [1,2,0,11,8,5,12,7,9,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step404632 : Forces 13 101 15 [1,2,0,11,8,5,0,7,9,12,6,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step404633 : Forces 13 101 15 [1,2,14,11,8,5,0,7,9,12,6,4] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step404634 : Forces 13 101 15 [1,2,0,11,8,5,14,7,9,12,6,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step350577 : Forces 13 101 14 [1,2,0,11,8,5,0,7,9,12,6,4] [] Required := by
  refine splitGap ?_ step404632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257064 : Forces 13 101 13 [1,2,0,11,8,5,0,7,9,12,6,4] [] Required := by
  refine advance 4 6 ?_ step350577
  decide +kernel

theorem step169535 : Forces 13 101 12 [1,2,0,11,8,5,0,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step257061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257063⟩, True.intro⟩, True.intro⟩, step257064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169536 : Forces 13 101 12 [1,2,0,0,8,5,11,7,9,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step257065 : Forces 13 101 13 [1,2,0,0,8,5,0,7,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step257066 : Forces 13 101 13 [1,2,12,0,8,5,0,7,9,11,6,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step257067 : Forces 13 101 13 [1,2,0,12,8,5,0,7,9,11,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step257068 : Forces 13 101 13 [1,2,0,0,8,5,12,7,9,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step169537 : Forces 13 101 12 [1,2,0,0,8,5,0,7,9,11,6,4] [] Required := by
  refine splitGap ?_ step257065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257066⟩, step257067⟩, True.intro⟩, True.intro⟩, step257068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103800 : Forces 13 101 11 [1,2,0,0,8,5,0,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step169533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169534⟩, step169535⟩, True.intro⟩, True.intro⟩, step169536⟩, True.intro⟩, True.intro⟩, step169537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52840 : Forces 13 101 10 [1,2,0,0,8,5,0,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103800
  decide +kernel

theorem step169538 : Forces 13 101 12 [1,2,0,0,8,5,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step169539 : Forces 13 101 12 [1,2,11,0,8,5,0,7,0,9,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step169540 : Forces 13 101 12 [1,2,0,11,8,5,0,7,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step169541 : Forces 13 101 12 [1,2,0,0,8,5,11,7,0,9,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step257069 : Forces 13 101 13 [1,2,0,0,8,5,0,7,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step257070 : Forces 13 101 13 [1,2,12,0,8,5,0,7,11,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step257071 : Forces 13 101 13 [1,2,0,12,8,5,0,7,11,9,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step257072 : Forces 13 101 13 [1,2,0,0,8,5,12,7,11,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step169542 : Forces 13 101 12 [1,2,0,0,8,5,0,7,11,9,6,4] [] Required := by
  refine splitGap ?_ step257069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257070⟩, step257071⟩, True.intro⟩, True.intro⟩, step257072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103801 : Forces 13 101 11 [1,2,0,0,8,5,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step169538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169539⟩, step169540⟩, True.intro⟩, True.intro⟩, step169541⟩, True.intro⟩, step169542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52841 : Forces 13 101 10 [1,2,0,0,8,5,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103801
  decide +kernel

theorem step23638 : Forces 13 101 9 [1,2,0,0,8,5,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step52836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52837⟩, step52838⟩, True.intro⟩, True.intro⟩, step52839⟩, True.intro⟩, step52840⟩, step52841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52842 : Forces 13 101 10 [1,2,0,0,0,5,8,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step52843 : Forces 13 101 10 [1,2,9,0,0,5,8,7,0,0,6,4] [] Required := by
  refine priced 10001 [(1429,p 0x195494a04a4e25261e58841842082102),(1428,p 0x65325281a2908)] ?_
  decide +kernel

theorem step169543 : Forces 13 101 12 [1,2,0,9,0,5,8,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169544 : Forces 13 101 12 [1,2,11,9,0,5,8,7,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step169545 : Forces 13 101 12 [1,2,0,9,11,5,8,7,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step257073 : Forces 13 101 13 [1,2,0,9,0,5,8,7,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257074 : Forces 13 101 13 [1,2,12,9,0,5,8,7,11,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step257075 : Forces 13 101 13 [1,2,0,9,12,5,8,7,11,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257076 : Forces 13 101 13 [1,2,0,9,0,5,8,7,11,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step169546 : Forces 13 101 12 [1,2,0,9,0,5,8,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step257073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257074⟩, True.intro⟩, step257075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257077 : Forces 13 101 13 [1,2,0,9,0,5,8,7,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257078 : Forces 13 101 13 [1,2,12,9,0,5,8,7,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step257079 : Forces 13 101 13 [1,2,0,9,12,5,8,7,0,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step257080 : Forces 13 101 13 [1,2,0,9,0,5,8,7,12,11,6,4] [] Required := by
  refine priced 9996 [(185,p 0x26414834618830c2),(741,p 0x22314824418820c2),(555,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step169547 : Forces 13 101 12 [1,2,0,9,0,5,8,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step257077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257078⟩, True.intro⟩, step257079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103802 : Forces 13 101 11 [1,2,0,9,0,5,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step169543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169544⟩, True.intro⟩, step169545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169546⟩, step169547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52844 : Forces 13 101 10 [1,2,0,9,0,5,8,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103802
  decide +kernel

theorem step52845 : Forces 13 101 10 [1,2,0,0,9,5,8,7,0,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step52846 : Forces 13 101 10 [1,2,0,0,0,5,8,7,9,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step52847 : Forces 13 101 10 [1,2,0,0,0,5,8,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23639 : Forces 13 101 9 [1,2,0,0,0,5,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step52842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52843⟩, step52844⟩, step52845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52846⟩, step52847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52848 : Forces 13 101 10 [1,2,0,0,0,5,0,7,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52849 : Forces 13 101 10 [1,2,9,0,0,5,0,7,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step169548 : Forces 13 101 12 [1,2,0,9,0,5,0,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step257081 : Forces 13 101 13 [1,2,11,9,0,5,0,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step257082 : Forces 13 101 13 [1,2,11,9,12,5,0,7,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step257083 : Forces 13 101 13 [1,2,11,9,0,5,12,7,8,0,6,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step257084 : Forces 13 101 13 [1,2,11,9,0,5,0,7,8,12,6,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step169549 : Forces 13 101 12 [1,2,11,9,0,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step257081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257082⟩, True.intro⟩, step257083⟩, True.intro⟩, True.intro⟩, step257084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257085 : Forces 13 101 13 [1,2,0,9,11,5,0,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257086 : Forces 13 101 13 [1,2,12,9,11,5,0,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257087 : Forces 13 101 13 [1,2,0,9,11,5,12,7,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257088 : Forces 13 101 13 [1,2,0,9,11,5,0,7,8,12,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step169550 : Forces 13 101 12 [1,2,0,9,11,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step257085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257087⟩, True.intro⟩, True.intro⟩, step257088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257089 : Forces 13 101 13 [1,2,0,9,0,5,11,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257090 : Forces 13 101 13 [1,2,12,9,0,5,11,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257091 : Forces 13 101 13 [1,2,0,9,12,5,11,7,8,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257092 : Forces 13 101 13 [1,2,0,9,0,5,11,7,8,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step169551 : Forces 13 101 12 [1,2,0,9,0,5,11,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step257089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257090⟩, True.intro⟩, step257091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169552 : Forces 13 101 12 [1,2,0,9,0,5,0,7,8,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step103803 : Forces 13 101 11 [1,2,0,9,0,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step169548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169549⟩, True.intro⟩, step169550⟩, True.intro⟩, step169551⟩, True.intro⟩, True.intro⟩, step169552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52850 : Forces 13 101 10 [1,2,0,9,0,5,0,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103803
  decide +kernel

theorem step169553 : Forces 13 101 12 [1,2,0,0,9,5,0,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169554 : Forces 13 101 12 [1,2,11,0,9,5,0,7,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step257093 : Forces 13 101 13 [1,2,0,11,9,5,0,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257094 : Forces 13 101 13 [1,2,12,11,9,5,0,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257095 : Forces 13 101 13 [1,2,0,11,9,5,12,7,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257096 : Forces 13 101 13 [1,2,0,11,9,5,0,7,8,12,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step169555 : Forces 13 101 12 [1,2,0,11,9,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step257093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257095⟩, True.intro⟩, True.intro⟩, step257096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257097 : Forces 13 101 13 [1,2,0,0,9,5,11,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257098 : Forces 13 101 13 [1,2,12,0,9,5,11,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257099 : Forces 13 101 13 [1,2,0,12,9,5,11,7,8,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257100 : Forces 13 101 13 [1,2,0,0,9,5,11,7,8,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step169556 : Forces 13 101 12 [1,2,0,0,9,5,11,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step257097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257098⟩, step257099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257101 : Forces 13 101 13 [1,2,0,0,9,5,0,7,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step257102 : Forces 13 101 13 [1,2,12,0,9,5,0,7,8,11,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257103 : Forces 13 101 13 [1,2,0,12,9,5,0,7,8,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step257104 : Forces 13 101 13 [1,2,0,0,9,5,12,7,8,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step169557 : Forces 13 101 12 [1,2,0,0,9,5,0,7,8,11,6,4] [] Required := by
  refine splitGap ?_ step257101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257102⟩, step257103⟩, True.intro⟩, True.intro⟩, step257104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103804 : Forces 13 101 11 [1,2,0,0,9,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step169553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169554⟩, step169555⟩, True.intro⟩, True.intro⟩, step169556⟩, True.intro⟩, True.intro⟩, step169557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52851 : Forces 13 101 10 [1,2,0,0,9,5,0,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103804
  decide +kernel

theorem step169558 : Forces 13 101 12 [1,2,0,0,0,5,9,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step169559 : Forces 13 101 12 [1,2,11,0,0,5,9,7,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step257105 : Forces 13 101 13 [1,2,0,11,0,5,9,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257106 : Forces 13 101 13 [1,2,12,11,0,5,9,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257107 : Forces 13 101 13 [1,2,0,11,12,5,9,7,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257108 : Forces 13 101 13 [1,2,0,11,0,5,9,7,8,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step169560 : Forces 13 101 12 [1,2,0,11,0,5,9,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step257105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257106⟩, True.intro⟩, step257107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169561 : Forces 13 101 12 [1,2,0,0,11,5,9,7,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169562 : Forces 13 101 12 [1,2,0,0,0,5,9,7,8,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step103805 : Forces 13 101 11 [1,2,0,0,0,5,9,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step169558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169559⟩, step169560⟩, step169561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52852 : Forces 13 101 10 [1,2,0,0,0,5,9,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103805
  decide +kernel

theorem step52853 : Forces 13 101 10 [1,2,0,0,0,5,0,7,8,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23640 : Forces 13 101 9 [1,2,0,0,0,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step52848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52849⟩, step52850⟩, step52851⟩, True.intro⟩, step52852⟩, True.intro⟩, True.intro⟩, step52853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52854 : Forces 13 101 10 [1,2,0,0,0,5,0,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52855 : Forces 13 101 10 [1,2,9,0,0,5,0,7,0,8,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a504473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step169563 : Forces 13 101 12 [1,2,0,9,0,5,0,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169564 : Forces 13 101 12 [1,2,11,9,0,5,0,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step257109 : Forces 13 101 13 [1,2,0,9,11,5,0,7,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step257110 : Forces 13 101 13 [1,2,12,9,11,5,0,7,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350578 : Forces 13 101 14 [1,2,0,9,11,5,12,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350579 : Forces 13 101 14 [1,2,13,9,11,5,12,7,0,8,6,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step350580 : Forces 13 101 14 [1,2,0,9,11,5,12,7,13,8,6,4] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step257111 : Forces 13 101 13 [1,2,0,9,11,5,12,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step350578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257112 : Forces 13 101 13 [1,2,0,9,11,5,0,7,12,8,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step169565 : Forces 13 101 12 [1,2,0,9,11,5,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step257109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257111⟩, True.intro⟩, step257112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169566 : Forces 13 101 12 [1,2,0,9,0,5,11,7,0,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step169567 : Forces 13 101 12 [1,2,0,9,0,5,0,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step103806 : Forces 13 101 11 [1,2,0,9,0,5,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step169563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169564⟩, True.intro⟩, step169565⟩, True.intro⟩, step169566⟩, True.intro⟩, step169567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52856 : Forces 13 101 10 [1,2,0,9,0,5,0,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103806
  decide +kernel

theorem step52857 : Forces 13 101 10 [1,2,0,0,9,5,0,7,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step52858 : Forces 13 101 10 [1,2,0,0,0,5,9,7,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step52859 : Forces 13 101 10 [1,2,0,0,0,5,0,7,9,8,6,4] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step23641 : Forces 13 101 9 [1,2,0,0,0,5,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step52854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52855⟩, step52856⟩, step52857⟩, True.intro⟩, step52858⟩, True.intro⟩, step52859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10826 : Forces 13 101 8 [1,2,0,0,0,5,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step23635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23636⟩, step23637⟩, step23638⟩, True.intro⟩, step23639⟩, True.intro⟩, step23640⟩, step23641⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
