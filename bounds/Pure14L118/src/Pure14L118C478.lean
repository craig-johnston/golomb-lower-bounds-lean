import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32498 : Forces 14 118 11 [1,3,0,9,0,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step32499 : Forces 14 118 11 [1,3,10,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step61176 : Forces 14 118 12 [1,3,0,9,10,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step61177 : Forces 14 118 12 [1,3,11,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105691 : Forces 14 118 13 [1,3,0,9,10,11,6,0,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105692 : Forces 14 118 13 [1,3,12,9,10,11,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166379 : Forces 14 118 15 [1,3,0,9,10,11,6,12,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166380 : Forces 14 118 15 [1,3,14,9,10,11,6,12,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step182564 : Forces 14 118 17 [1,3,0,9,10,11,6,12,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182565 : Forces 14 118 17 [1,3,16,9,10,11,6,12,14,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step182566 : Forces 14 118 17 [1,3,0,9,10,11,6,12,14,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step176676 : Forces 14 118 16 [1,3,0,9,10,11,6,12,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166381 : Forces 14 118 15 [1,3,0,9,10,11,6,12,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176676
  decide +kernel

theorem step166382 : Forces 14 118 15 [1,3,0,9,10,11,6,12,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step145452 : Forces 14 118 14 [1,3,0,9,10,11,6,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166381⟩, step166382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105693 : Forces 14 118 13 [1,3,0,9,10,11,6,12,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145452
  decide +kernel

theorem step166383 : Forces 14 118 15 [1,3,0,9,10,11,6,0,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166384 : Forces 14 118 15 [1,3,14,9,10,11,6,0,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step182567 : Forces 14 118 17 [1,3,0,9,10,11,6,14,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182568 : Forces 14 118 17 [1,3,16,9,10,11,6,14,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182569 : Forces 14 118 17 [1,3,0,9,10,11,6,14,12,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176677 : Forces 14 118 16 [1,3,0,9,10,11,6,14,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166385 : Forces 14 118 15 [1,3,0,9,10,11,6,14,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176677
  decide +kernel

theorem step166386 : Forces 14 118 15 [1,3,0,9,10,11,6,0,12,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step145453 : Forces 14 118 14 [1,3,0,9,10,11,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166385⟩, True.intro⟩, step166386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105694 : Forces 14 118 13 [1,3,0,9,10,11,6,0,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145453
  decide +kernel

theorem step105695 : Forces 14 118 13 [1,3,0,9,10,11,6,0,0,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step61178 : Forces 14 118 12 [1,3,0,9,10,11,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step105691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105693⟩, step105694⟩, step105695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105696 : Forces 14 118 13 [1,3,0,9,10,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105697 : Forces 14 118 13 [1,3,12,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166387 : Forces 14 118 15 [1,3,0,9,10,12,6,11,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166388 : Forces 14 118 15 [1,3,14,9,10,12,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step166389 : Forces 14 118 15 [1,3,0,9,10,12,6,11,14,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166390 : Forces 14 118 15 [1,3,0,9,10,12,6,11,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step145454 : Forces 14 118 14 [1,3,0,9,10,12,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166389⟩, step166390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105698 : Forces 14 118 13 [1,3,0,9,10,12,6,11,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145454
  decide +kernel

theorem step166391 : Forces 14 118 15 [1,3,0,9,10,0,6,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166392 : Forces 14 118 15 [1,3,14,9,10,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step182570 : Forces 14 118 17 [1,3,0,9,10,14,6,11,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182571 : Forces 14 118 17 [1,3,16,9,10,14,6,11,12,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182572 : Forces 14 118 17 [1,3,0,9,10,14,6,11,12,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176678 : Forces 14 118 16 [1,3,0,9,10,14,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166393 : Forces 14 118 15 [1,3,0,9,10,14,6,11,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176678
  decide +kernel

theorem step166394 : Forces 14 118 15 [1,3,0,9,10,0,6,11,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step145455 : Forces 14 118 14 [1,3,0,9,10,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166392⟩, True.intro⟩, True.intro⟩, step166393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105699 : Forces 14 118 13 [1,3,0,9,10,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145455
  decide +kernel

theorem step166395 : Forces 14 118 15 [1,3,0,9,10,0,6,11,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166396 : Forces 14 118 15 [1,3,14,9,10,0,6,11,0,12,8,5,2] [] Required := by
  refine collision 0 4 9 13 27 ?_
  decide +kernel

theorem step166397 : Forces 14 118 15 [1,3,0,9,10,14,6,11,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step166398 : Forces 14 118 15 [1,3,0,9,10,0,6,11,14,12,8,5,2] [] Required := by
  refine collision 7 9 9 12 25 ?_
  decide +kernel

theorem step145456 : Forces 14 118 14 [1,3,0,9,10,0,6,11,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step166395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166396⟩, True.intro⟩, True.intro⟩, step166397⟩, True.intro⟩, True.intro⟩, step166398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105700 : Forces 14 118 13 [1,3,0,9,10,0,6,11,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145456
  decide +kernel

theorem step61179 : Forces 14 118 12 [1,3,0,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step105696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105697⟩, True.intro⟩, True.intro⟩, step105698⟩, True.intro⟩, True.intro⟩, step105699⟩, step105700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105701 : Forces 14 118 13 [1,3,0,9,10,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105702 : Forces 14 118 13 [1,3,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166399 : Forces 14 118 15 [1,3,0,9,10,12,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166400 : Forces 14 118 15 [1,3,14,9,10,12,6,0,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166401 : Forces 14 118 15 [1,3,0,9,10,12,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166402 : Forces 14 118 15 [1,3,0,9,10,12,6,0,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step145457 : Forces 14 118 14 [1,3,0,9,10,12,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166401⟩, True.intro⟩, step166402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105703 : Forces 14 118 13 [1,3,0,9,10,12,6,0,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145457
  decide +kernel

theorem step166403 : Forces 14 118 15 [1,3,0,9,10,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166404 : Forces 14 118 15 [1,3,14,9,10,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step182573 : Forces 14 118 17 [1,3,0,9,10,14,6,12,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182574 : Forces 14 118 17 [1,3,16,9,10,14,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182575 : Forces 14 118 17 [1,3,0,9,10,14,6,12,11,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step176679 : Forces 14 118 16 [1,3,0,9,10,14,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166405 : Forces 14 118 15 [1,3,0,9,10,14,6,12,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176679
  decide +kernel

theorem step166406 : Forces 14 118 15 [1,3,0,9,10,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step145458 : Forces 14 118 14 [1,3,0,9,10,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166404⟩, True.intro⟩, True.intro⟩, step166405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105704 : Forces 14 118 13 [1,3,0,9,10,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145458
  decide +kernel

theorem step105705 : Forces 14 118 13 [1,3,0,9,10,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x2e520e4c831439882c518828c2),(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step61180 : Forces 14 118 12 [1,3,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step105701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105702⟩, True.intro⟩, True.intro⟩, step105703⟩, True.intro⟩, step105704⟩, True.intro⟩, step105705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61181 : Forces 14 118 12 [1,3,0,9,10,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32500 : Forces 14 118 11 [1,3,0,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step61176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61177⟩, True.intro⟩, True.intro⟩, step61178⟩, True.intro⟩, step61179⟩, step61180⟩, step61181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61182 : Forces 14 118 12 [1,3,0,9,0,10,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step61183 : Forces 14 118 12 [1,3,11,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105706 : Forces 14 118 13 [1,3,0,9,11,10,6,0,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105707 : Forces 14 118 13 [1,3,12,9,11,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step105708 : Forces 14 118 13 [1,3,0,9,11,10,6,12,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step166407 : Forces 14 118 15 [1,3,0,9,11,10,6,0,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166408 : Forces 14 118 15 [1,3,14,9,11,10,6,0,12,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step166409 : Forces 14 118 15 [1,3,0,9,11,10,6,14,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step166410 : Forces 14 118 15 [1,3,0,9,11,10,6,0,12,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step145459 : Forces 14 118 14 [1,3,0,9,11,10,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166409⟩, True.intro⟩, step166410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105709 : Forces 14 118 13 [1,3,0,9,11,10,6,0,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145459
  decide +kernel

theorem step105710 : Forces 14 118 13 [1,3,0,9,11,10,6,0,0,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step61184 : Forces 14 118 12 [1,3,0,9,11,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step105706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105708⟩, step105709⟩, step105710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61185 : Forces 14 118 12 [1,3,0,9,0,10,6,11,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948529418c6)] ?_
  decide +kernel

theorem step105711 : Forces 14 118 13 [1,3,0,9,0,10,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105712 : Forces 14 118 13 [1,3,12,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166411 : Forces 14 118 15 [1,3,0,9,12,10,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166412 : Forces 14 118 15 [1,3,14,9,12,10,6,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step166413 : Forces 14 118 15 [1,3,0,9,12,10,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166414 : Forces 14 118 15 [1,3,0,9,12,10,6,0,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step145460 : Forces 14 118 14 [1,3,0,9,12,10,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166413⟩, True.intro⟩, step166414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105713 : Forces 14 118 13 [1,3,0,9,12,10,6,0,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145460
  decide +kernel

theorem step166415 : Forces 14 118 15 [1,3,0,9,0,10,6,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166416 : Forces 14 118 15 [1,3,14,9,0,10,6,12,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step166417 : Forces 14 118 15 [1,3,0,9,14,10,6,12,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step166418 : Forces 14 118 15 [1,3,0,9,0,10,6,12,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step145461 : Forces 14 118 14 [1,3,0,9,0,10,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166416⟩, True.intro⟩, step166417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105714 : Forces 14 118 13 [1,3,0,9,0,10,6,12,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145461
  decide +kernel

theorem step105715 : Forces 14 118 13 [1,3,0,9,0,10,6,0,11,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step61186 : Forces 14 118 12 [1,3,0,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step105711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105712⟩, True.intro⟩, step105713⟩, True.intro⟩, True.intro⟩, step105714⟩, True.intro⟩, step105715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61187 : Forces 14 118 12 [1,3,0,9,0,10,6,0,0,11,8,5,2] [] Required := by
  refine priced 10001 [(385,p 0xdaa4a0e21061e394824418820c2),(769,p 0xbaa4a0e21061e314824418820c2),(769,p 0xaa6420e21061e314824318818c2)] ?_
  decide +kernel

theorem step32501 : Forces 14 118 11 [1,3,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step61182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61183⟩, True.intro⟩, step61184⟩, True.intro⟩, True.intro⟩, step61185⟩, step61186⟩, step61187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61188 : Forces 14 118 12 [1,3,0,9,0,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step61189 : Forces 14 118 12 [1,3,11,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105716 : Forces 14 118 13 [1,3,0,9,11,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105717 : Forces 14 118 13 [1,3,12,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166419 : Forces 14 118 15 [1,3,0,9,11,12,6,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166420 : Forces 14 118 15 [1,3,14,9,11,12,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step185553 : Forces 14 118 18 [1,3,0,9,11,12,6,10,14,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185554 : Forces 14 118 18 [1,3,17,9,11,12,6,10,14,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step185555 : Forces 14 118 18 [1,3,0,9,11,12,6,10,14,17,8,5,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step182576 : Forces 14 118 17 [1,3,0,9,11,12,6,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step185553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176680 : Forces 14 118 16 [1,3,0,9,11,12,6,10,14,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step182576
  decide +kernel

theorem step166421 : Forces 14 118 15 [1,3,0,9,11,12,6,10,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176680
  decide +kernel

theorem step166422 : Forces 14 118 15 [1,3,0,9,11,12,6,10,0,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step145462 : Forces 14 118 14 [1,3,0,9,11,12,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166421⟩, step166422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105718 : Forces 14 118 13 [1,3,0,9,11,12,6,10,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145462
  decide +kernel

theorem step166423 : Forces 14 118 15 [1,3,0,9,11,0,6,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166424 : Forces 14 118 15 [1,3,14,9,11,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step166425 : Forces 14 118 15 [1,3,0,9,11,14,6,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step166426 : Forces 14 118 15 [1,3,0,9,11,0,6,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step145463 : Forces 14 118 14 [1,3,0,9,11,0,6,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166424⟩, True.intro⟩, True.intro⟩, step166425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105719 : Forces 14 118 13 [1,3,0,9,11,0,6,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145463
  decide +kernel

theorem step105720 : Forces 14 118 13 [1,3,0,9,11,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step61190 : Forces 14 118 12 [1,3,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step105716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105717⟩, True.intro⟩, True.intro⟩, step105718⟩, True.intro⟩, True.intro⟩, step105719⟩, step105720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61191 : Forces 14 118 12 [1,3,0,9,0,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948529418c6)] ?_
  decide +kernel

theorem step105721 : Forces 14 118 13 [1,3,0,9,0,0,6,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step105722 : Forces 14 118 13 [1,3,12,9,0,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step105723 : Forces 14 118 13 [1,3,0,9,12,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step166427 : Forces 14 118 15 [1,3,0,9,0,12,6,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166428 : Forces 14 118 15 [1,3,14,9,0,12,6,10,11,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step185556 : Forces 14 118 18 [1,3,0,9,14,12,6,10,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185557 : Forces 14 118 18 [1,3,17,9,14,12,6,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185558 : Forces 14 118 18 [1,3,0,9,14,12,6,10,11,17,8,5,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step182577 : Forces 14 118 17 [1,3,0,9,14,12,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step185556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176681 : Forces 14 118 16 [1,3,0,9,14,12,6,10,11,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step182577
  decide +kernel

theorem step166429 : Forces 14 118 15 [1,3,0,9,14,12,6,10,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176681
  decide +kernel

theorem step166430 : Forces 14 118 15 [1,3,0,9,0,12,6,10,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step145464 : Forces 14 118 14 [1,3,0,9,0,12,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166428⟩, True.intro⟩, step166429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105724 : Forces 14 118 13 [1,3,0,9,0,12,6,10,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145464
  decide +kernel

theorem step105725 : Forces 14 118 13 [1,3,0,9,0,0,6,10,11,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step61192 : Forces 14 118 12 [1,3,0,9,0,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step105721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105722⟩, True.intro⟩, step105723⟩, step105724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105726 : Forces 14 118 13 [1,3,0,9,0,0,6,10,0,11,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step105727 : Forces 14 118 13 [1,3,12,9,0,0,6,10,0,11,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166431 : Forces 14 118 15 [1,3,0,9,12,0,6,10,0,11,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166432 : Forces 14 118 15 [1,3,14,9,12,0,6,10,0,11,8,5,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step166433 : Forces 14 118 15 [1,3,0,9,12,14,6,10,0,11,8,5,2] [] Required := by
  refine collision 4 6 9 13 26 ?_
  decide +kernel

theorem step166434 : Forces 14 118 15 [1,3,0,9,12,0,6,10,14,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step145465 : Forces 14 118 14 [1,3,0,9,12,0,6,10,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step166431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166432⟩, True.intro⟩, True.intro⟩, step166433⟩, True.intro⟩, True.intro⟩, step166434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105728 : Forces 14 118 13 [1,3,0,9,12,0,6,10,0,11,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145465
  decide +kernel

theorem step105729 : Forces 14 118 13 [1,3,0,9,0,12,6,10,0,11,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step105730 : Forces 14 118 13 [1,3,0,9,0,0,6,10,12,11,8,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step61193 : Forces 14 118 12 [1,3,0,9,0,0,6,10,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step105726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105727⟩, True.intro⟩, step105728⟩, step105729⟩, True.intro⟩, True.intro⟩, step105730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32502 : Forces 14 118 11 [1,3,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step61188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61189⟩, True.intro⟩, step61190⟩, step61191⟩, True.intro⟩, True.intro⟩, step61192⟩, step61193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61194 : Forces 14 118 12 [1,3,0,9,0,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step61195 : Forces 14 118 12 [1,3,11,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105731 : Forces 14 118 13 [1,3,0,9,11,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105732 : Forces 14 118 13 [1,3,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166435 : Forces 14 118 15 [1,3,0,9,11,12,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166436 : Forces 14 118 15 [1,3,14,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166437 : Forces 14 118 15 [1,3,0,9,11,12,6,14,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step166438 : Forces 14 118 15 [1,3,0,9,11,12,6,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step145466 : Forces 14 118 14 [1,3,0,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166437⟩, True.intro⟩, step166438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105733 : Forces 14 118 13 [1,3,0,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145466
  decide +kernel

theorem step166439 : Forces 14 118 15 [1,3,0,9,11,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166440 : Forces 14 118 15 [1,3,14,9,11,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step166441 : Forces 14 118 15 [1,3,0,9,11,14,6,12,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step166442 : Forces 14 118 15 [1,3,0,9,11,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step145467 : Forces 14 118 14 [1,3,0,9,11,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166440⟩, True.intro⟩, True.intro⟩, step166441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105734 : Forces 14 118 13 [1,3,0,9,11,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145467
  decide +kernel

theorem step105735 : Forces 14 118 13 [1,3,0,9,11,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step61196 : Forces 14 118 12 [1,3,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step105731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105732⟩, True.intro⟩, True.intro⟩, step105733⟩, True.intro⟩, step105734⟩, True.intro⟩, step105735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105736 : Forces 14 118 13 [1,3,0,9,0,11,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105737 : Forces 14 118 13 [1,3,12,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166443 : Forces 14 118 15 [1,3,0,9,12,11,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166444 : Forces 14 118 15 [1,3,14,9,12,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step182578 : Forces 14 118 17 [1,3,0,9,12,11,6,14,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182579 : Forces 14 118 17 [1,3,16,9,12,11,6,14,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182580 : Forces 14 118 17 [1,3,0,9,12,11,6,14,10,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176682 : Forces 14 118 16 [1,3,0,9,12,11,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166445 : Forces 14 118 15 [1,3,0,9,12,11,6,14,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176682
  decide +kernel

theorem step166446 : Forces 14 118 15 [1,3,0,9,12,11,6,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step145468 : Forces 14 118 14 [1,3,0,9,12,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166445⟩, True.intro⟩, step166446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105738 : Forces 14 118 13 [1,3,0,9,12,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145468
  decide +kernel

theorem step166447 : Forces 14 118 15 [1,3,0,9,0,11,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166448 : Forces 14 118 15 [1,3,14,9,0,11,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step182581 : Forces 14 118 17 [1,3,0,9,14,11,6,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182582 : Forces 14 118 17 [1,3,16,9,14,11,6,12,10,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step182583 : Forces 14 118 17 [1,3,0,9,14,11,6,12,10,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176683 : Forces 14 118 16 [1,3,0,9,14,11,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166449 : Forces 14 118 15 [1,3,0,9,14,11,6,12,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176683
  decide +kernel

theorem step166450 : Forces 14 118 15 [1,3,0,9,0,11,6,12,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step145469 : Forces 14 118 14 [1,3,0,9,0,11,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166448⟩, True.intro⟩, step166449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105739 : Forces 14 118 13 [1,3,0,9,0,11,6,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145469
  decide +kernel

theorem step105740 : Forces 14 118 13 [1,3,0,9,0,11,6,0,10,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step61197 : Forces 14 118 12 [1,3,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step105736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105737⟩, True.intro⟩, step105738⟩, True.intro⟩, True.intro⟩, step105739⟩, True.intro⟩, step105740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105741 : Forces 14 118 13 [1,3,0,9,0,0,6,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step105742 : Forces 14 118 13 [1,3,12,9,0,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step105743 : Forces 14 118 13 [1,3,0,9,12,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step166451 : Forces 14 118 15 [1,3,0,9,0,12,6,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166452 : Forces 14 118 15 [1,3,14,9,0,12,6,11,10,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step182584 : Forces 14 118 17 [1,3,0,9,14,12,6,11,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182585 : Forces 14 118 17 [1,3,16,9,14,12,6,11,10,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step182586 : Forces 14 118 17 [1,3,0,9,14,12,6,11,10,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step176684 : Forces 14 118 16 [1,3,0,9,14,12,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166453 : Forces 14 118 15 [1,3,0,9,14,12,6,11,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176684
  decide +kernel

theorem step166454 : Forces 14 118 15 [1,3,0,9,0,12,6,11,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step145470 : Forces 14 118 14 [1,3,0,9,0,12,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166452⟩, True.intro⟩, step166453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105744 : Forces 14 118 13 [1,3,0,9,0,12,6,11,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step145470
  decide +kernel

theorem step105745 : Forces 14 118 13 [1,3,0,9,0,0,6,11,10,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step61198 : Forces 14 118 12 [1,3,0,9,0,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step105741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105742⟩, True.intro⟩, step105743⟩, step105744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61199 : Forces 14 118 12 [1,3,0,9,0,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step32503 : Forces 14 118 11 [1,3,0,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step61194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61195⟩, True.intro⟩, step61196⟩, step61197⟩, True.intro⟩, step61198⟩, True.intro⟩, step61199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61200 : Forces 14 118 12 [1,3,0,9,0,0,6,0,0,10,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c9a2394834518828c2),(2,p 0x1554941c89e314824418820c2),(2,p 0x4d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step61201 : Forces 14 118 12 [1,3,11,9,0,0,6,0,0,10,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step105746 : Forces 14 118 13 [1,3,0,9,11,0,6,0,0,10,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105747 : Forces 14 118 13 [1,3,12,9,11,0,6,0,0,10,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step105748 : Forces 14 118 13 [1,3,0,9,11,12,6,0,0,10,8,5,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step105749 : Forces 14 118 13 [1,3,0,9,11,0,6,12,0,10,8,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step105750 : Forces 14 118 13 [1,3,0,9,11,0,6,0,12,10,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x2e520e4c831439882c518828c2),(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step61202 : Forces 14 118 12 [1,3,0,9,11,0,6,0,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step105746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105747⟩, True.intro⟩, True.intro⟩, step105748⟩, True.intro⟩, step105749⟩, step105750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61203 : Forces 14 118 12 [1,3,0,9,0,11,6,0,0,10,8,5,2] [] Required := by
  refine priced 10001 [(385,p 0xdaa4a0e21061e394824418820c2),(769,p 0xbaa4a0e21061e314824418820c2),(769,p 0xaa6420e21061e314824318818c2)] ?_
  decide +kernel

theorem step61204 : Forces 14 118 12 [1,3,0,9,0,0,6,11,0,10,8,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step61205 : Forces 14 118 12 [1,3,0,9,0,0,6,0,11,10,8,5,2] [] Required := by
  refine priced 9999 [(566,p 0x54a41c9a239482c518828c2),(189,p 0x54a41c99e39482c418820c2),(283,p 0x4c941c89e294824418820c2),(94,p 0x4c941c89e294824318818c2),(377,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step32504 : Forces 14 118 11 [1,3,0,9,0,0,6,0,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step61200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61201⟩, True.intro⟩, step61202⟩, step61203⟩, True.intro⟩, step61204⟩, step61205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17474 : Forces 14 118 10 [1,3,0,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step32498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32499⟩, True.intro⟩, step32500⟩, step32501⟩, True.intro⟩, step32502⟩, step32503⟩, step32504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
