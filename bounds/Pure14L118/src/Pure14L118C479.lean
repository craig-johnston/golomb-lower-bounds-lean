import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32505 : Forces 14 118 11 [1,3,0,0,9,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step32506 : Forces 14 118 11 [1,3,10,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step61206 : Forces 14 118 12 [1,3,0,10,9,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step61207 : Forces 14 118 12 [1,3,11,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105751 : Forces 14 118 13 [1,3,0,10,9,11,6,0,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105752 : Forces 14 118 13 [1,3,12,10,9,11,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step105753 : Forces 14 118 13 [1,3,0,10,9,11,6,12,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step166455 : Forces 14 118 15 [1,3,0,10,9,11,6,0,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166456 : Forces 14 118 15 [1,3,14,10,9,11,6,0,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step166457 : Forces 14 118 15 [1,3,0,10,9,11,6,14,12,0,8,5,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step166458 : Forces 14 118 15 [1,3,0,10,9,11,6,0,12,14,8,5,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step145471 : Forces 14 118 14 [1,3,0,10,9,11,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166457⟩, True.intro⟩, step166458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105754 : Forces 14 118 13 [1,3,0,10,9,11,6,0,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145471
  decide +kernel

theorem step105755 : Forces 14 118 13 [1,3,0,10,9,11,6,0,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step61208 : Forces 14 118 12 [1,3,0,10,9,11,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step105751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105753⟩, step105754⟩, step105755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105756 : Forces 14 118 13 [1,3,0,10,9,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105757 : Forces 14 118 13 [1,3,12,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166459 : Forces 14 118 15 [1,3,0,10,9,12,6,11,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166460 : Forces 14 118 15 [1,3,14,10,9,12,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step166461 : Forces 14 118 15 [1,3,0,10,9,12,6,11,14,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166462 : Forces 14 118 15 [1,3,0,10,9,12,6,11,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step145472 : Forces 14 118 14 [1,3,0,10,9,12,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166461⟩, step166462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105758 : Forces 14 118 13 [1,3,0,10,9,12,6,11,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145472
  decide +kernel

theorem step166463 : Forces 14 118 15 [1,3,0,10,9,0,6,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166464 : Forces 14 118 15 [1,3,14,10,9,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step166465 : Forces 14 118 15 [1,3,0,10,9,14,6,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step166466 : Forces 14 118 15 [1,3,0,10,9,0,6,11,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step145473 : Forces 14 118 14 [1,3,0,10,9,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166464⟩, True.intro⟩, True.intro⟩, step166465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105759 : Forces 14 118 13 [1,3,0,10,9,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145473
  decide +kernel

theorem step166467 : Forces 14 118 15 [1,3,0,10,9,0,6,11,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166468 : Forces 14 118 15 [1,3,14,10,9,0,6,11,0,12,8,5,2] [] Required := by
  refine collision 1 4 9 13 27 ?_
  decide +kernel

theorem step166469 : Forces 14 118 15 [1,3,0,10,9,14,6,11,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step166470 : Forces 14 118 15 [1,3,0,10,9,0,6,11,14,12,8,5,2] [] Required := by
  refine collision 7 9 9 12 25 ?_
  decide +kernel

theorem step145474 : Forces 14 118 14 [1,3,0,10,9,0,6,11,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step166467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166468⟩, True.intro⟩, True.intro⟩, step166469⟩, True.intro⟩, True.intro⟩, step166470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105760 : Forces 14 118 13 [1,3,0,10,9,0,6,11,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145474
  decide +kernel

theorem step61209 : Forces 14 118 12 [1,3,0,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step105756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105757⟩, True.intro⟩, True.intro⟩, step105758⟩, True.intro⟩, True.intro⟩, step105759⟩, step105760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105761 : Forces 14 118 13 [1,3,0,10,9,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105762 : Forces 14 118 13 [1,3,12,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166471 : Forces 14 118 15 [1,3,0,10,9,12,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166472 : Forces 14 118 15 [1,3,14,10,9,12,6,0,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166473 : Forces 14 118 15 [1,3,0,10,9,12,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166474 : Forces 14 118 15 [1,3,0,10,9,12,6,0,11,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step145475 : Forces 14 118 14 [1,3,0,10,9,12,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166473⟩, True.intro⟩, step166474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105763 : Forces 14 118 13 [1,3,0,10,9,12,6,0,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145475
  decide +kernel

theorem step166475 : Forces 14 118 15 [1,3,0,10,9,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166476 : Forces 14 118 15 [1,3,14,10,9,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step166477 : Forces 14 118 15 [1,3,0,10,9,14,6,12,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step166478 : Forces 14 118 15 [1,3,0,10,9,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step145476 : Forces 14 118 14 [1,3,0,10,9,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166476⟩, True.intro⟩, True.intro⟩, step166477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105764 : Forces 14 118 13 [1,3,0,10,9,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145476
  decide +kernel

theorem step105765 : Forces 14 118 13 [1,3,0,10,9,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x2e520e4c831439882c518828c2),(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step61210 : Forces 14 118 12 [1,3,0,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step105761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105762⟩, True.intro⟩, True.intro⟩, step105763⟩, True.intro⟩, step105764⟩, True.intro⟩, step105765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61211 : Forces 14 118 12 [1,3,0,10,9,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32507 : Forces 14 118 11 [1,3,0,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step61206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61207⟩, True.intro⟩, True.intro⟩, step61208⟩, True.intro⟩, step61209⟩, step61210⟩, step61211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61212 : Forces 14 118 12 [1,3,0,0,9,10,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250610828f34518828c2),(2,p 0x1b555250710830d24418820c2),(2,p 0xaa699083891c318818c2)] ?_
  decide +kernel

theorem step61213 : Forces 14 118 12 [1,3,11,0,9,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105766 : Forces 14 118 13 [1,3,0,11,9,10,6,0,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105767 : Forces 14 118 13 [1,3,12,11,9,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step105768 : Forces 14 118 13 [1,3,0,11,9,10,6,12,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step166479 : Forces 14 118 15 [1,3,0,11,9,10,6,0,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166480 : Forces 14 118 15 [1,3,14,11,9,10,6,0,12,0,8,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step166481 : Forces 14 118 15 [1,3,0,11,9,10,6,14,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step166482 : Forces 14 118 15 [1,3,0,11,9,10,6,0,12,14,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x4c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step145477 : Forces 14 118 14 [1,3,0,11,9,10,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166481⟩, True.intro⟩, step166482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105769 : Forces 14 118 13 [1,3,0,11,9,10,6,0,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145477
  decide +kernel

theorem step105770 : Forces 14 118 13 [1,3,0,11,9,10,6,0,0,12,8,5,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step61214 : Forces 14 118 12 [1,3,0,11,9,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step105766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105768⟩, step105769⟩, step105770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61215 : Forces 14 118 12 [1,3,0,0,9,10,6,11,0,0,8,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x2e992940b1c318818c2),(1666,p 0xa9294891c318818c2),(5000,p 0x5494a42108)] ?_
  decide +kernel

theorem step105771 : Forces 14 118 13 [1,3,0,0,9,10,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step105772 : Forces 14 118 13 [1,3,12,0,9,10,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166483 : Forces 14 118 15 [1,3,0,12,9,10,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166484 : Forces 14 118 15 [1,3,14,12,9,10,6,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step166485 : Forces 14 118 15 [1,3,0,12,9,10,6,14,11,0,8,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step166486 : Forces 14 118 15 [1,3,0,12,9,10,6,0,11,14,8,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step145478 : Forces 14 118 14 [1,3,0,12,9,10,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166485⟩, True.intro⟩, step166486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105773 : Forces 14 118 13 [1,3,0,12,9,10,6,0,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145478
  decide +kernel

theorem step105774 : Forces 14 118 13 [1,3,0,0,9,10,6,12,11,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x16a50b1c318818c2),(3334,p 0xa5282108)] ?_
  decide +kernel

theorem step105775 : Forces 14 118 13 [1,3,0,0,9,10,6,0,11,12,8,5,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step61216 : Forces 14 118 12 [1,3,0,0,9,10,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step105771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105772⟩, step105773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105774⟩, True.intro⟩, step105775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61217 : Forces 14 118 12 [1,3,0,0,9,10,6,0,0,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step32508 : Forces 14 118 11 [1,3,0,0,9,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step61212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61213⟩, step61214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61215⟩, step61216⟩, step61217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61218 : Forces 14 118 12 [1,3,0,0,9,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step61219 : Forces 14 118 12 [1,3,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105776 : Forces 14 118 13 [1,3,0,11,9,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105777 : Forces 14 118 13 [1,3,12,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166487 : Forces 14 118 15 [1,3,0,11,9,12,6,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166488 : Forces 14 118 15 [1,3,14,11,9,12,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step185559 : Forces 14 118 18 [1,3,0,11,9,12,6,10,14,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185560 : Forces 14 118 18 [1,3,17,11,9,12,6,10,14,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 28 ?_
  decide +kernel

theorem step185561 : Forces 14 118 18 [1,3,0,11,9,12,6,10,14,17,8,5,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step182587 : Forces 14 118 17 [1,3,0,11,9,12,6,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step185559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176685 : Forces 14 118 16 [1,3,0,11,9,12,6,10,14,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step182587
  decide +kernel

theorem step166489 : Forces 14 118 15 [1,3,0,11,9,12,6,10,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176685
  decide +kernel

theorem step166490 : Forces 14 118 15 [1,3,0,11,9,12,6,10,0,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step145479 : Forces 14 118 14 [1,3,0,11,9,12,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166489⟩, step166490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105778 : Forces 14 118 13 [1,3,0,11,9,12,6,10,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145479
  decide +kernel

theorem step166491 : Forces 14 118 15 [1,3,0,11,9,0,6,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166492 : Forces 14 118 15 [1,3,14,11,9,0,6,10,12,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step166493 : Forces 14 118 15 [1,3,0,11,9,14,6,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step166494 : Forces 14 118 15 [1,3,0,11,9,0,6,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step145480 : Forces 14 118 14 [1,3,0,11,9,0,6,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166492⟩, True.intro⟩, True.intro⟩, step166493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105779 : Forces 14 118 13 [1,3,0,11,9,0,6,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145480
  decide +kernel

theorem step105780 : Forces 14 118 13 [1,3,0,11,9,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step61220 : Forces 14 118 12 [1,3,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step105776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105777⟩, True.intro⟩, True.intro⟩, step105778⟩, True.intro⟩, True.intro⟩, step105779⟩, step105780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61221 : Forces 14 118 12 [1,3,0,0,9,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x2e992940b1c318818c2),(1666,p 0xa9294891c318818c2),(5000,p 0x5494a42108)] ?_
  decide +kernel

theorem step105781 : Forces 14 118 13 [1,3,0,0,9,0,6,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step105782 : Forces 14 118 13 [1,3,12,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step105783 : Forces 14 118 13 [1,3,0,12,9,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step105784 : Forces 14 118 13 [1,3,0,0,9,12,6,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105785 : Forces 14 118 13 [1,3,0,0,9,0,6,10,11,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step61222 : Forces 14 118 12 [1,3,0,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step105781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105782⟩, step105783⟩, True.intro⟩, step105784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61223 : Forces 14 118 12 [1,3,0,0,9,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step32509 : Forces 14 118 11 [1,3,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step61218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61219⟩, step61220⟩, True.intro⟩, step61221⟩, True.intro⟩, True.intro⟩, step61222⟩, step61223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61224 : Forces 14 118 12 [1,3,0,0,9,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step61225 : Forces 14 118 12 [1,3,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105786 : Forces 14 118 13 [1,3,0,11,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105787 : Forces 14 118 13 [1,3,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166495 : Forces 14 118 15 [1,3,0,11,9,12,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166496 : Forces 14 118 15 [1,3,14,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166497 : Forces 14 118 15 [1,3,0,11,9,12,6,14,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step166498 : Forces 14 118 15 [1,3,0,11,9,12,6,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step145481 : Forces 14 118 14 [1,3,0,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166497⟩, True.intro⟩, step166498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105788 : Forces 14 118 13 [1,3,0,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145481
  decide +kernel

theorem step166499 : Forces 14 118 15 [1,3,0,11,9,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166500 : Forces 14 118 15 [1,3,14,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step166501 : Forces 14 118 15 [1,3,0,11,9,14,6,12,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step166502 : Forces 14 118 15 [1,3,0,11,9,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step145482 : Forces 14 118 14 [1,3,0,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166500⟩, True.intro⟩, True.intro⟩, step166501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105789 : Forces 14 118 13 [1,3,0,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145482
  decide +kernel

theorem step105790 : Forces 14 118 13 [1,3,0,11,9,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step61226 : Forces 14 118 12 [1,3,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step105786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105787⟩, True.intro⟩, True.intro⟩, step105788⟩, True.intro⟩, step105789⟩, True.intro⟩, step105790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105791 : Forces 14 118 13 [1,3,0,0,9,11,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step105792 : Forces 14 118 13 [1,3,12,0,9,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166503 : Forces 14 118 15 [1,3,0,12,9,11,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166504 : Forces 14 118 15 [1,3,14,12,9,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step166505 : Forces 14 118 15 [1,3,0,12,9,11,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step166506 : Forces 14 118 15 [1,3,0,12,9,11,6,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step145483 : Forces 14 118 14 [1,3,0,12,9,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166505⟩, True.intro⟩, step166506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105793 : Forces 14 118 13 [1,3,0,12,9,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145483
  decide +kernel

theorem step166507 : Forces 14 118 15 [1,3,0,0,9,11,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166508 : Forces 14 118 15 [1,3,14,0,9,11,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step182588 : Forces 14 118 17 [1,3,0,14,9,11,6,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182589 : Forces 14 118 17 [1,3,16,14,9,11,6,12,10,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step182590 : Forces 14 118 17 [1,3,0,14,9,11,6,12,10,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step176686 : Forces 14 118 16 [1,3,0,14,9,11,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166509 : Forces 14 118 15 [1,3,0,14,9,11,6,12,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176686
  decide +kernel

theorem step166510 : Forces 14 118 15 [1,3,0,0,9,11,6,12,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step145484 : Forces 14 118 14 [1,3,0,0,9,11,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166508⟩, step166509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105794 : Forces 14 118 13 [1,3,0,0,9,11,6,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145484
  decide +kernel

theorem step105795 : Forces 14 118 13 [1,3,0,0,9,11,6,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step61227 : Forces 14 118 12 [1,3,0,0,9,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step105791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105792⟩, step105793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105794⟩, True.intro⟩, step105795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105796 : Forces 14 118 13 [1,3,0,0,9,0,6,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step105797 : Forces 14 118 13 [1,3,12,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step105798 : Forces 14 118 13 [1,3,0,12,9,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step105799 : Forces 14 118 13 [1,3,0,0,9,12,6,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105800 : Forces 14 118 13 [1,3,0,0,9,0,6,11,10,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step61228 : Forces 14 118 12 [1,3,0,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step105796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105797⟩, step105798⟩, True.intro⟩, step105799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61229 : Forces 14 118 12 [1,3,0,0,9,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32510 : Forces 14 118 11 [1,3,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step61224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61225⟩, step61226⟩, True.intro⟩, step61227⟩, True.intro⟩, step61228⟩, True.intro⟩, step61229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32511 : Forces 14 118 11 [1,3,0,0,9,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b5ca41c890628f2c518828c2),(666,p 0x154c841c78e628b1c318818c2),(667,p 0x1544841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step17475 : Forces 14 118 10 [1,3,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step32505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32506⟩, step32507⟩, True.intro⟩, step32508⟩, True.intro⟩, step32509⟩, step32510⟩, step32511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17476 : Forces 14 118 10 [1,3,0,0,0,9,6,0,0,0,8,5,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step17477 : Forces 14 118 10 [1,3,0,0,0,0,6,9,0,0,8,5,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step32512 : Forces 14 118 11 [1,3,0,0,0,0,6,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step32513 : Forces 14 118 11 [1,3,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step61230 : Forces 14 118 12 [1,3,0,10,0,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step61231 : Forces 14 118 12 [1,3,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105801 : Forces 14 118 13 [1,3,0,10,11,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105802 : Forces 14 118 13 [1,3,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166511 : Forces 14 118 15 [1,3,0,10,11,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166512 : Forces 14 118 15 [1,3,14,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166513 : Forces 14 118 15 [1,3,0,10,11,12,6,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step166514 : Forces 14 118 15 [1,3,0,10,11,12,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step145485 : Forces 14 118 14 [1,3,0,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166513⟩, True.intro⟩, step166514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105803 : Forces 14 118 13 [1,3,0,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145485
  decide +kernel

theorem step105804 : Forces 14 118 13 [1,3,0,10,11,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step105805 : Forces 14 118 13 [1,3,0,10,11,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step61232 : Forces 14 118 12 [1,3,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105802⟩, True.intro⟩, True.intro⟩, step105803⟩, True.intro⟩, step105804⟩, True.intro⟩, step105805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105806 : Forces 14 118 13 [1,3,0,10,0,11,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105807 : Forces 14 118 13 [1,3,12,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166515 : Forces 14 118 15 [1,3,0,10,12,11,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166516 : Forces 14 118 15 [1,3,14,10,12,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step166517 : Forces 14 118 15 [1,3,0,10,12,11,6,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step166518 : Forces 14 118 15 [1,3,0,10,12,11,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step145486 : Forces 14 118 14 [1,3,0,10,12,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166517⟩, True.intro⟩, step166518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105808 : Forces 14 118 13 [1,3,0,10,12,11,6,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145486
  decide +kernel

theorem step166519 : Forces 14 118 15 [1,3,0,10,0,11,6,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166520 : Forces 14 118 15 [1,3,14,10,0,11,6,12,9,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step182591 : Forces 14 118 17 [1,3,0,10,14,11,6,12,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182592 : Forces 14 118 17 [1,3,16,10,14,11,6,12,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step182593 : Forces 14 118 17 [1,3,0,10,14,11,6,12,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176687 : Forces 14 118 16 [1,3,0,10,14,11,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166521 : Forces 14 118 15 [1,3,0,10,14,11,6,12,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176687
  decide +kernel

theorem step166522 : Forces 14 118 15 [1,3,0,10,0,11,6,12,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step145487 : Forces 14 118 14 [1,3,0,10,0,11,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166520⟩, True.intro⟩, step166521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105809 : Forces 14 118 13 [1,3,0,10,0,11,6,12,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145487
  decide +kernel

theorem step105810 : Forces 14 118 13 [1,3,0,10,0,11,6,0,9,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step61233 : Forces 14 118 12 [1,3,0,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105807⟩, True.intro⟩, step105808⟩, True.intro⟩, True.intro⟩, step105809⟩, True.intro⟩, step105810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105811 : Forces 14 118 13 [1,3,0,10,0,0,6,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step105812 : Forces 14 118 13 [1,3,12,10,0,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166523 : Forces 14 118 15 [1,3,0,10,12,0,6,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166524 : Forces 14 118 15 [1,3,14,10,12,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step166525 : Forces 14 118 15 [1,3,0,10,12,14,6,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step166526 : Forces 14 118 15 [1,3,0,10,12,0,6,11,9,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step145488 : Forces 14 118 14 [1,3,0,10,12,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166524⟩, True.intro⟩, True.intro⟩, step166525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105813 : Forces 14 118 13 [1,3,0,10,12,0,6,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145488
  decide +kernel

theorem step166527 : Forces 14 118 15 [1,3,0,10,0,12,6,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166528 : Forces 14 118 15 [1,3,14,10,0,12,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step166529 : Forces 14 118 15 [1,3,0,10,14,12,6,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step166530 : Forces 14 118 15 [1,3,0,10,0,12,6,11,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step145489 : Forces 14 118 14 [1,3,0,10,0,12,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166528⟩, True.intro⟩, step166529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105814 : Forces 14 118 13 [1,3,0,10,0,12,6,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145489
  decide +kernel

theorem step105815 : Forces 14 118 13 [1,3,0,10,0,0,6,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step61234 : Forces 14 118 12 [1,3,0,10,0,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105812⟩, True.intro⟩, step105813⟩, step105814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61235 : Forces 14 118 12 [1,3,0,10,0,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step32514 : Forces 14 118 11 [1,3,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step61230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61231⟩, True.intro⟩, step61232⟩, step61233⟩, True.intro⟩, step61234⟩, True.intro⟩, step61235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61236 : Forces 14 118 12 [1,3,0,0,10,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step61237 : Forces 14 118 12 [1,3,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105816 : Forces 14 118 13 [1,3,0,11,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105817 : Forces 14 118 13 [1,3,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166531 : Forces 14 118 15 [1,3,0,11,10,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166532 : Forces 14 118 15 [1,3,14,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step182594 : Forces 14 118 17 [1,3,0,11,10,12,6,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182595 : Forces 14 118 17 [1,3,16,11,10,12,6,14,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182596 : Forces 14 118 17 [1,3,0,11,10,12,6,14,9,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step176688 : Forces 14 118 16 [1,3,0,11,10,12,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166533 : Forces 14 118 15 [1,3,0,11,10,12,6,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176688
  decide +kernel

theorem step166534 : Forces 14 118 15 [1,3,0,11,10,12,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step145490 : Forces 14 118 14 [1,3,0,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166533⟩, True.intro⟩, step166534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105818 : Forces 14 118 13 [1,3,0,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145490
  decide +kernel

theorem step105819 : Forces 14 118 13 [1,3,0,11,10,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step105820 : Forces 14 118 13 [1,3,0,11,10,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step61238 : Forces 14 118 12 [1,3,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105817⟩, True.intro⟩, True.intro⟩, step105818⟩, True.intro⟩, step105819⟩, True.intro⟩, step105820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105821 : Forces 14 118 13 [1,3,0,0,10,11,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step105822 : Forces 14 118 13 [1,3,12,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166535 : Forces 14 118 15 [1,3,0,12,10,11,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166536 : Forces 14 118 15 [1,3,14,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step182597 : Forces 14 118 17 [1,3,0,12,10,11,6,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182598 : Forces 14 118 17 [1,3,16,12,10,11,6,14,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182599 : Forces 14 118 17 [1,3,0,12,10,11,6,14,9,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176689 : Forces 14 118 16 [1,3,0,12,10,11,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166537 : Forces 14 118 15 [1,3,0,12,10,11,6,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176689
  decide +kernel

theorem step166538 : Forces 14 118 15 [1,3,0,12,10,11,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step145491 : Forces 14 118 14 [1,3,0,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166537⟩, True.intro⟩, step166538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105823 : Forces 14 118 13 [1,3,0,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145491
  decide +kernel

theorem step105824 : Forces 14 118 13 [1,3,0,0,10,11,6,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105825 : Forces 14 118 13 [1,3,0,0,10,11,6,0,9,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step61239 : Forces 14 118 12 [1,3,0,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105822⟩, step105823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105824⟩, True.intro⟩, step105825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105826 : Forces 14 118 13 [1,3,0,0,10,0,6,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step105827 : Forces 14 118 13 [1,3,12,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166539 : Forces 14 118 15 [1,3,0,12,10,0,6,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166540 : Forces 14 118 15 [1,3,14,12,10,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step166541 : Forces 14 118 15 [1,3,0,12,10,14,6,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step166542 : Forces 14 118 15 [1,3,0,12,10,0,6,11,9,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step145492 : Forces 14 118 14 [1,3,0,12,10,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166540⟩, True.intro⟩, True.intro⟩, step166541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105828 : Forces 14 118 13 [1,3,0,12,10,0,6,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145492
  decide +kernel

theorem step166543 : Forces 14 118 15 [1,3,0,0,10,12,6,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166544 : Forces 14 118 15 [1,3,14,0,10,12,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step182600 : Forces 14 118 17 [1,3,0,14,10,12,6,11,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182601 : Forces 14 118 17 [1,3,16,14,10,12,6,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182602 : Forces 14 118 17 [1,3,0,14,10,12,6,11,9,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step176690 : Forces 14 118 16 [1,3,0,14,10,12,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166545 : Forces 14 118 15 [1,3,0,14,10,12,6,11,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176690
  decide +kernel

theorem step166546 : Forces 14 118 15 [1,3,0,0,10,12,6,11,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step145493 : Forces 14 118 14 [1,3,0,0,10,12,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166544⟩, step166545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105829 : Forces 14 118 13 [1,3,0,0,10,12,6,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145493
  decide +kernel

theorem step105830 : Forces 14 118 13 [1,3,0,0,10,0,6,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step61240 : Forces 14 118 12 [1,3,0,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105827⟩, step105828⟩, True.intro⟩, step105829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61241 : Forces 14 118 12 [1,3,0,0,10,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32515 : Forces 14 118 11 [1,3,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step61236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61237⟩, step61238⟩, True.intro⟩, step61239⟩, True.intro⟩, step61240⟩, True.intro⟩, step61241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61242 : Forces 14 118 12 [1,3,0,0,0,10,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step61243 : Forces 14 118 12 [1,3,11,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105831 : Forces 14 118 13 [1,3,0,11,0,10,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105832 : Forces 14 118 13 [1,3,12,11,0,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166547 : Forces 14 118 15 [1,3,0,11,12,10,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166548 : Forces 14 118 15 [1,3,14,11,12,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step166549 : Forces 14 118 15 [1,3,0,11,12,10,6,14,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step166550 : Forces 14 118 15 [1,3,0,11,12,10,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step145494 : Forces 14 118 14 [1,3,0,11,12,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166549⟩, True.intro⟩, step166550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105833 : Forces 14 118 13 [1,3,0,11,12,10,6,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145494
  decide +kernel

theorem step166551 : Forces 14 118 15 [1,3,0,11,0,10,6,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166552 : Forces 14 118 15 [1,3,14,11,0,10,6,12,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step185562 : Forces 14 118 18 [1,3,0,11,14,10,6,12,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185563 : Forces 14 118 18 [1,3,17,11,14,10,6,12,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185564 : Forces 14 118 18 [1,3,0,11,14,10,6,12,9,17,8,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step182603 : Forces 14 118 17 [1,3,0,11,14,10,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step185562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176691 : Forces 14 118 16 [1,3,0,11,14,10,6,12,9,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step182603
  decide +kernel

theorem step166553 : Forces 14 118 15 [1,3,0,11,14,10,6,12,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176691
  decide +kernel

theorem step166554 : Forces 14 118 15 [1,3,0,11,0,10,6,12,9,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step145495 : Forces 14 118 14 [1,3,0,11,0,10,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166552⟩, True.intro⟩, step166553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105834 : Forces 14 118 13 [1,3,0,11,0,10,6,12,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145495
  decide +kernel

theorem step105835 : Forces 14 118 13 [1,3,0,11,0,10,6,0,9,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step61244 : Forces 14 118 12 [1,3,0,11,0,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105832⟩, True.intro⟩, step105833⟩, True.intro⟩, True.intro⟩, step105834⟩, True.intro⟩, step105835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105836 : Forces 14 118 13 [1,3,0,0,11,10,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step105837 : Forces 14 118 13 [1,3,12,0,11,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166555 : Forces 14 118 15 [1,3,0,12,11,10,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166556 : Forces 14 118 15 [1,3,14,12,11,10,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step166557 : Forces 14 118 15 [1,3,0,12,11,10,6,14,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step166558 : Forces 14 118 15 [1,3,0,12,11,10,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step145496 : Forces 14 118 14 [1,3,0,12,11,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166557⟩, True.intro⟩, step166558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105838 : Forces 14 118 13 [1,3,0,12,11,10,6,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145496
  decide +kernel

theorem step105839 : Forces 14 118 13 [1,3,0,0,11,10,6,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105840 : Forces 14 118 13 [1,3,0,0,11,10,6,0,9,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step61245 : Forces 14 118 12 [1,3,0,0,11,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105837⟩, step105838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105839⟩, True.intro⟩, step105840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61246 : Forces 14 118 12 [1,3,0,0,0,10,6,11,9,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x52942c91c318818c2),(6667,p 0x294a162108)] ?_
  decide +kernel

theorem step61247 : Forces 14 118 12 [1,3,0,0,0,10,6,0,9,11,8,5,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c4a0c44f2c518828c2),(357,p 0x4c941c420c3cb24418820c2),(358,p 0x4c941c420c3cb24318818c2)] ?_
  decide +kernel

theorem step32516 : Forces 14 118 11 [1,3,0,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step61242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61243⟩, step61244⟩, step61245⟩, True.intro⟩, True.intro⟩, step61246⟩, True.intro⟩, step61247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61248 : Forces 14 118 12 [1,3,0,0,0,0,6,10,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d4814a39344f34518828c2),(2,p 0x1b294914a4113cd24418820c2),(2,p 0x14a50f3491c318818c2)] ?_
  decide +kernel

theorem step61249 : Forces 14 118 12 [1,3,11,0,0,0,6,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105841 : Forces 14 118 13 [1,3,0,11,0,0,6,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step105842 : Forces 14 118 13 [1,3,12,11,0,0,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166559 : Forces 14 118 15 [1,3,0,11,12,0,6,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166560 : Forces 14 118 15 [1,3,14,11,12,0,6,10,9,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step185565 : Forces 14 118 18 [1,3,0,11,12,14,6,10,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185566 : Forces 14 118 18 [1,3,17,11,12,14,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step185567 : Forces 14 118 18 [1,3,0,11,12,14,6,10,9,17,8,5,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step182604 : Forces 14 118 17 [1,3,0,11,12,14,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step185565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176692 : Forces 14 118 16 [1,3,0,11,12,14,6,10,9,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step182604
  decide +kernel

theorem step166561 : Forces 14 118 15 [1,3,0,11,12,14,6,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176692
  decide +kernel

theorem step166562 : Forces 14 118 15 [1,3,0,11,12,0,6,10,9,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step145497 : Forces 14 118 14 [1,3,0,11,12,0,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166560⟩, True.intro⟩, True.intro⟩, step166561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105843 : Forces 14 118 13 [1,3,0,11,12,0,6,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145497
  decide +kernel

theorem step105844 : Forces 14 118 13 [1,3,0,11,0,12,6,10,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step105845 : Forces 14 118 13 [1,3,0,11,0,0,6,10,9,12,8,5,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step61250 : Forces 14 118 12 [1,3,0,11,0,0,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105842⟩, True.intro⟩, step105843⟩, step105844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105846 : Forces 14 118 13 [1,3,0,0,11,0,6,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step105847 : Forces 14 118 13 [1,3,12,0,11,0,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166563 : Forces 14 118 15 [1,3,0,12,11,0,6,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166564 : Forces 14 118 15 [1,3,14,12,11,0,6,10,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step166565 : Forces 14 118 15 [1,3,0,12,11,14,6,10,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step166566 : Forces 14 118 15 [1,3,0,12,11,0,6,10,9,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step145498 : Forces 14 118 14 [1,3,0,12,11,0,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166564⟩, True.intro⟩, True.intro⟩, step166565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105848 : Forces 14 118 13 [1,3,0,12,11,0,6,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145498
  decide +kernel

theorem step105849 : Forces 14 118 13 [1,3,0,0,11,12,6,10,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step105850 : Forces 14 118 13 [1,3,0,0,11,0,6,10,9,12,8,5,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step61251 : Forces 14 118 12 [1,3,0,0,11,0,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step105846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105847⟩, step105848⟩, True.intro⟩, step105849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61252 : Forces 14 118 12 [1,3,0,0,0,11,6,10,9,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x52942c91c318818c2),(6667,p 0x294a162108)] ?_
  decide +kernel

theorem step61253 : Forces 14 118 12 [1,3,0,0,0,0,6,10,9,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step32517 : Forces 14 118 11 [1,3,0,0,0,0,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step61248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61249⟩, step61250⟩, step61251⟩, step61252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32518 : Forces 14 118 11 [1,3,0,0,0,0,6,0,9,10,8,5,2] [] Required := by
  refine priced 10001 [(376,p 0xb94839344f2c518828c2),(422,p 0xa94839344f2c518828c2),(94,p 0x99283913cd24418820c2),(235,p 0x99283913cb24418820c2),(141,p 0x99083913c91c318818c2),(47,p 0x990838f3491c318818c2),(93,p 0x10840f2c91c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step17478 : Forces 14 118 10 [1,3,0,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step32512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32513⟩, step32514⟩, step32515⟩, step32516⟩, True.intro⟩, step32517⟩, True.intro⟩, step32518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17479 : Forces 14 118 10 [1,3,0,0,0,0,6,0,0,9,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step8397 : Forces 14 118 9 [1,3,0,0,0,0,0,6,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f34518828c2),(2,p 0x36daa52504d13cd24418820c2),(2,p 0x36aa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step8398 : Forces 14 118 9 [1,3,8,0,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d525291e6962108)] ?_
  decide +kernel

theorem step17480 : Forces 14 118 10 [1,3,0,8,0,0,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step17481 : Forces 14 118 10 [1,3,9,8,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xdb6a94941544d18a40a51852882942),(541,p 0xdb6a94941344d14a40a51852882942),(270,p 0xdaea9494133cd14a40a51852882942),(541,p 0x1b55529282679a2948),(810,p 0x6d54c94a089e314a)] ?_
  decide +kernel

end Pure14L118
