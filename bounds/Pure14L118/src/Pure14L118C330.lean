import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7946 : Forces 14 118 9 [1,3,8,0,0,0,0,0,5,0,6,7,2] [] Required := by
  refine priced 10000 [(370,p 0x6cc524aa679a58a41842082102),(371,p 0x172d492679e6922106),(740,p 0x5ca52499e7962108),(2593,p 0xa52899e6962108),(741,p 0xa52889e6962108),(2963,p 0x1e6962108)] ?_
  decide +kernel

theorem step30128 : Forces 14 118 11 [1,3,0,8,0,0,0,0,5,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step30129 : Forces 14 118 11 [1,3,10,8,0,0,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step55485 : Forces 14 118 12 [1,3,0,8,10,0,0,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step55486 : Forces 14 118 12 [1,3,11,8,10,0,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step55487 : Forces 14 118 12 [1,3,0,8,10,11,0,0,5,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step95649 : Forces 14 118 13 [1,3,0,8,10,0,11,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95650 : Forces 14 118 13 [1,3,12,8,10,0,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step95651 : Forces 14 118 13 [1,3,0,8,10,12,11,0,5,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step163695 : Forces 14 118 15 [1,3,0,8,10,0,11,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163696 : Forces 14 118 15 [1,3,14,8,10,0,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181486 : Forces 14 118 17 [1,3,0,8,10,14,11,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181487 : Forces 14 118 17 [1,3,16,8,10,14,11,12,5,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step181488 : Forces 14 118 17 [1,3,0,8,10,14,11,12,5,16,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x34518828c2),(2,p 0x24418820c2),(2,p 0x1c318818c2)] ?_
  decide +kernel

theorem step174863 : Forces 14 118 16 [1,3,0,8,10,14,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163697 : Forces 14 118 15 [1,3,0,8,10,14,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174863
  decide +kernel

theorem step163698 : Forces 14 118 15 [1,3,0,8,10,0,11,12,5,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step137752 : Forces 14 118 14 [1,3,0,8,10,0,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163696⟩, True.intro⟩, True.intro⟩, step163697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95652 : Forces 14 118 13 [1,3,0,8,10,0,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137752
  decide +kernel

theorem step95653 : Forces 14 118 13 [1,3,0,8,10,0,11,0,5,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step55488 : Forces 14 118 12 [1,3,0,8,10,0,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95650⟩, True.intro⟩, True.intro⟩, step95651⟩, True.intro⟩, step95652⟩, True.intro⟩, step95653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55489 : Forces 14 118 12 [1,3,0,8,10,0,0,11,5,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b354916a4134c731439882c518828c2),(1,p 0x3c631818c6),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step55490 : Forces 14 118 12 [1,3,0,8,10,0,0,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step30130 : Forces 14 118 11 [1,3,0,8,10,0,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55486⟩, True.intro⟩, True.intro⟩, step55487⟩, step55488⟩, step55489⟩, True.intro⟩, step55490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55491 : Forces 14 118 12 [1,3,0,8,0,10,0,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55492 : Forces 14 118 12 [1,3,11,8,0,10,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95654 : Forces 14 118 13 [1,3,0,8,11,10,0,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step95655 : Forces 14 118 13 [1,3,12,8,11,10,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step95656 : Forces 14 118 13 [1,3,0,8,11,10,12,0,5,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step163699 : Forces 14 118 15 [1,3,0,8,11,10,0,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163700 : Forces 14 118 15 [1,3,14,8,11,10,0,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181489 : Forces 14 118 17 [1,3,0,8,11,10,14,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181490 : Forces 14 118 17 [1,3,16,8,11,10,14,12,5,0,6,7,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step181491 : Forces 14 118 17 [1,3,0,8,11,10,14,12,5,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174864 : Forces 14 118 16 [1,3,0,8,11,10,14,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163701 : Forces 14 118 15 [1,3,0,8,11,10,14,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174864
  decide +kernel

theorem step163702 : Forces 14 118 15 [1,3,0,8,11,10,0,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step137753 : Forces 14 118 14 [1,3,0,8,11,10,0,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163701⟩, True.intro⟩, True.intro⟩, step163702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95657 : Forces 14 118 13 [1,3,0,8,11,10,0,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137753
  decide +kernel

theorem step95658 : Forces 14 118 13 [1,3,0,8,11,10,0,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step55493 : Forces 14 118 12 [1,3,0,8,11,10,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95656⟩, step95657⟩, True.intro⟩, step95658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95659 : Forces 14 118 13 [1,3,0,8,0,10,11,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95660 : Forces 14 118 13 [1,3,12,8,0,10,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163703 : Forces 14 118 15 [1,3,0,8,12,10,11,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163704 : Forces 14 118 15 [1,3,14,8,12,10,11,0,5,0,6,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step163705 : Forces 14 118 15 [1,3,0,8,12,10,11,14,5,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163706 : Forces 14 118 15 [1,3,0,8,12,10,11,0,5,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step137754 : Forces 14 118 14 [1,3,0,8,12,10,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163705⟩, True.intro⟩, step163706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95661 : Forces 14 118 13 [1,3,0,8,12,10,11,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137754
  decide +kernel

theorem step163707 : Forces 14 118 15 [1,3,0,8,0,10,11,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163708 : Forces 14 118 15 [1,3,14,8,0,10,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181492 : Forces 14 118 17 [1,3,0,8,14,10,11,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181493 : Forces 14 118 17 [1,3,16,8,14,10,11,12,5,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step181494 : Forces 14 118 17 [1,3,0,8,14,10,11,12,5,16,6,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step174865 : Forces 14 118 16 [1,3,0,8,14,10,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163709 : Forces 14 118 15 [1,3,0,8,14,10,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174865
  decide +kernel

theorem step163710 : Forces 14 118 15 [1,3,0,8,0,10,11,12,5,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step137755 : Forces 14 118 14 [1,3,0,8,0,10,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163708⟩, True.intro⟩, step163709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95662 : Forces 14 118 13 [1,3,0,8,0,10,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137755
  decide +kernel

theorem step95663 : Forces 14 118 13 [1,3,0,8,0,10,11,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55494 : Forces 14 118 12 [1,3,0,8,0,10,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95660⟩, True.intro⟩, step95661⟩, True.intro⟩, True.intro⟩, step95662⟩, True.intro⟩, step95663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95664 : Forces 14 118 13 [1,3,0,8,0,10,0,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95665 : Forces 14 118 13 [1,3,12,8,0,10,0,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163711 : Forces 14 118 15 [1,3,0,8,12,10,0,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163712 : Forces 14 118 15 [1,3,14,8,12,10,0,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step163713 : Forces 14 118 15 [1,3,0,8,12,10,14,11,5,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163714 : Forces 14 118 15 [1,3,0,8,12,10,0,11,5,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step137756 : Forces 14 118 14 [1,3,0,8,12,10,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163713⟩, True.intro⟩, True.intro⟩, step163714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95666 : Forces 14 118 13 [1,3,0,8,12,10,0,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137756
  decide +kernel

theorem step163715 : Forces 14 118 15 [1,3,0,8,0,10,12,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163716 : Forces 14 118 15 [1,3,14,8,0,10,12,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step163717 : Forces 14 118 15 [1,3,0,8,14,10,12,11,5,0,6,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step163718 : Forces 14 118 15 [1,3,0,8,0,10,12,11,5,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step137757 : Forces 14 118 14 [1,3,0,8,0,10,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163716⟩, True.intro⟩, step163717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95667 : Forces 14 118 13 [1,3,0,8,0,10,12,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137757
  decide +kernel

theorem step95668 : Forces 14 118 13 [1,3,0,8,0,10,0,11,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step55495 : Forces 14 118 12 [1,3,0,8,0,10,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95665⟩, True.intro⟩, step95666⟩, True.intro⟩, step95667⟩, True.intro⟩, True.intro⟩, step95668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55496 : Forces 14 118 12 [1,3,0,8,0,10,0,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step30131 : Forces 14 118 11 [1,3,0,8,0,10,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55492⟩, True.intro⟩, step55493⟩, True.intro⟩, step55494⟩, step55495⟩, True.intro⟩, step55496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55497 : Forces 14 118 12 [1,3,0,8,0,0,10,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55498 : Forces 14 118 12 [1,3,11,8,0,0,10,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95669 : Forces 14 118 13 [1,3,0,8,11,0,10,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95670 : Forces 14 118 13 [1,3,12,8,11,0,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step95671 : Forces 14 118 13 [1,3,0,8,11,12,10,0,5,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step163719 : Forces 14 118 15 [1,3,0,8,11,0,10,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163720 : Forces 14 118 15 [1,3,14,8,11,0,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181495 : Forces 14 118 17 [1,3,0,8,11,14,10,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181496 : Forces 14 118 17 [1,3,16,8,11,14,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step181497 : Forces 14 118 17 [1,3,0,8,11,14,10,12,5,16,6,7,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step174866 : Forces 14 118 16 [1,3,0,8,11,14,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163721 : Forces 14 118 15 [1,3,0,8,11,14,10,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174866
  decide +kernel

theorem step163722 : Forces 14 118 15 [1,3,0,8,11,0,10,12,5,14,6,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step137758 : Forces 14 118 14 [1,3,0,8,11,0,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163720⟩, True.intro⟩, True.intro⟩, step163721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95672 : Forces 14 118 13 [1,3,0,8,11,0,10,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137758
  decide +kernel

theorem step95673 : Forces 14 118 13 [1,3,0,8,11,0,10,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55499 : Forces 14 118 12 [1,3,0,8,11,0,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95670⟩, True.intro⟩, True.intro⟩, step95671⟩, True.intro⟩, step95672⟩, True.intro⟩, step95673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95674 : Forces 14 118 13 [1,3,0,8,0,11,10,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95675 : Forces 14 118 13 [1,3,12,8,0,11,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163723 : Forces 14 118 15 [1,3,0,8,12,11,10,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163724 : Forces 14 118 15 [1,3,14,8,12,11,10,0,5,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x365a924c941c420c),(1,p 0x172949264a0e)] ?_
  decide +kernel

theorem step181498 : Forces 14 118 17 [1,3,0,8,12,11,10,14,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181499 : Forces 14 118 17 [1,3,16,8,12,11,10,14,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181500 : Forces 14 118 17 [1,3,0,8,12,11,10,14,5,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step174867 : Forces 14 118 16 [1,3,0,8,12,11,10,14,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163725 : Forces 14 118 15 [1,3,0,8,12,11,10,14,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174867
  decide +kernel

theorem step163726 : Forces 14 118 15 [1,3,0,8,12,11,10,0,5,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step137759 : Forces 14 118 14 [1,3,0,8,12,11,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163725⟩, True.intro⟩, step163726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95676 : Forces 14 118 13 [1,3,0,8,12,11,10,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137759
  decide +kernel

theorem step163727 : Forces 14 118 15 [1,3,0,8,0,11,10,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163728 : Forces 14 118 15 [1,3,14,8,0,11,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163729 : Forces 14 118 15 [1,3,0,8,14,11,10,12,5,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step163730 : Forces 14 118 15 [1,3,0,8,0,11,10,12,5,14,6,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step137760 : Forces 14 118 14 [1,3,0,8,0,11,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163728⟩, True.intro⟩, step163729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95677 : Forces 14 118 13 [1,3,0,8,0,11,10,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137760
  decide +kernel

theorem step95678 : Forces 14 118 13 [1,3,0,8,0,11,10,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55500 : Forces 14 118 12 [1,3,0,8,0,11,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95675⟩, True.intro⟩, step95676⟩, True.intro⟩, True.intro⟩, step95677⟩, True.intro⟩, step95678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95679 : Forces 14 118 13 [1,3,0,8,0,0,10,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step95680 : Forces 14 118 13 [1,3,12,8,0,0,10,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163731 : Forces 14 118 15 [1,3,0,8,12,0,10,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163732 : Forces 14 118 15 [1,3,14,8,12,0,10,11,5,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step163733 : Forces 14 118 15 [1,3,0,8,12,14,10,11,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step163734 : Forces 14 118 15 [1,3,0,8,12,0,10,11,5,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step137761 : Forces 14 118 14 [1,3,0,8,12,0,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163732⟩, True.intro⟩, True.intro⟩, step163733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95681 : Forces 14 118 13 [1,3,0,8,12,0,10,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137761
  decide +kernel

theorem step163735 : Forces 14 118 15 [1,3,0,8,0,12,10,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163736 : Forces 14 118 15 [1,3,14,8,0,12,10,11,5,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step163737 : Forces 14 118 15 [1,3,0,8,14,12,10,11,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step163738 : Forces 14 118 15 [1,3,0,8,0,12,10,11,5,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step137762 : Forces 14 118 14 [1,3,0,8,0,12,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163736⟩, True.intro⟩, step163737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95682 : Forces 14 118 13 [1,3,0,8,0,12,10,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137762
  decide +kernel

theorem step95683 : Forces 14 118 13 [1,3,0,8,0,0,10,11,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step55501 : Forces 14 118 12 [1,3,0,8,0,0,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95680⟩, True.intro⟩, step95681⟩, step95682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55502 : Forces 14 118 12 [1,3,0,8,0,0,10,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30132 : Forces 14 118 11 [1,3,0,8,0,0,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55498⟩, True.intro⟩, step55499⟩, step55500⟩, True.intro⟩, step55501⟩, True.intro⟩, step55502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30133 : Forces 14 118 11 [1,3,0,8,0,0,0,10,5,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step30134 : Forces 14 118 11 [1,3,0,8,0,0,0,0,5,10,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step16379 : Forces 14 118 10 [1,3,0,8,0,0,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step30128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30129⟩, True.intro⟩, step30130⟩, step30131⟩, step30132⟩, step30133⟩, True.intro⟩, step30134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7947 : Forces 14 118 9 [1,3,0,8,0,0,0,0,5,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step16379
  decide +kernel

theorem step30135 : Forces 14 118 11 [1,3,0,0,8,0,0,0,5,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step30136 : Forces 14 118 11 [1,3,10,0,8,0,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step55503 : Forces 14 118 12 [1,3,0,10,8,0,0,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step55504 : Forces 14 118 12 [1,3,11,10,8,0,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step55505 : Forces 14 118 12 [1,3,0,10,8,11,0,0,5,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step95684 : Forces 14 118 13 [1,3,0,10,8,0,11,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95685 : Forces 14 118 13 [1,3,12,10,8,0,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163739 : Forces 14 118 15 [1,3,0,10,8,12,11,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163740 : Forces 14 118 15 [1,3,14,10,8,12,11,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step163741 : Forces 14 118 15 [1,3,0,10,8,12,11,14,5,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163742 : Forces 14 118 15 [1,3,0,10,8,12,11,0,5,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step137763 : Forces 14 118 14 [1,3,0,10,8,12,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163741⟩, True.intro⟩, step163742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95686 : Forces 14 118 13 [1,3,0,10,8,12,11,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137763
  decide +kernel

theorem step163743 : Forces 14 118 15 [1,3,0,10,8,0,11,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163744 : Forces 14 118 15 [1,3,14,10,8,0,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181501 : Forces 14 118 17 [1,3,0,10,8,14,11,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181502 : Forces 14 118 17 [1,3,16,10,8,14,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 5 5 8 37 ?_
  decide +kernel

theorem step181503 : Forces 14 118 17 [1,3,0,10,8,14,11,12,5,16,6,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step174868 : Forces 14 118 16 [1,3,0,10,8,14,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163745 : Forces 14 118 15 [1,3,0,10,8,14,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174868
  decide +kernel

theorem step163746 : Forces 14 118 15 [1,3,0,10,8,0,11,12,5,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step137764 : Forces 14 118 14 [1,3,0,10,8,0,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163744⟩, True.intro⟩, True.intro⟩, step163745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95687 : Forces 14 118 13 [1,3,0,10,8,0,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137764
  decide +kernel

theorem step95688 : Forces 14 118 13 [1,3,0,10,8,0,11,0,5,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step55506 : Forces 14 118 12 [1,3,0,10,8,0,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95685⟩, True.intro⟩, True.intro⟩, step95686⟩, True.intro⟩, step95687⟩, True.intro⟩, step95688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95689 : Forces 14 118 13 [1,3,0,10,8,0,0,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step95690 : Forces 14 118 13 [1,3,12,10,8,0,0,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163747 : Forces 14 118 15 [1,3,0,10,8,12,0,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163748 : Forces 14 118 15 [1,3,14,10,8,12,0,11,5,0,6,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step163749 : Forces 14 118 15 [1,3,0,10,8,12,14,11,5,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163750 : Forces 14 118 15 [1,3,0,10,8,12,0,11,5,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step137765 : Forces 14 118 14 [1,3,0,10,8,12,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163749⟩, True.intro⟩, True.intro⟩, step163750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95691 : Forces 14 118 13 [1,3,0,10,8,12,0,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137765
  decide +kernel

theorem step163751 : Forces 14 118 15 [1,3,0,10,8,0,12,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163752 : Forces 14 118 15 [1,3,14,10,8,0,12,11,5,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step185207 : Forces 14 118 18 [1,3,0,10,8,14,12,11,5,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186783 : Forces 14 118 20 [1,3,17,10,8,14,12,11,5,0,6,7,2] [19] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e),(2,p 0x6ca5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step186784 : Forces 14 118 20 [1,3,17,10,8,14,12,11,5,19,6,7,2] [] Required := by
  refine collision 4 7 9 13 34 ?_
  decide +kernel

theorem step186505 : Forces 14 118 19 [1,3,17,10,8,14,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step186783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185208 : Forces 14 118 18 [1,3,17,10,8,14,12,11,5,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step186505
  decide +kernel

theorem step185209 : Forces 14 118 18 [1,3,0,10,8,14,12,11,5,17,6,7,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step181504 : Forces 14 118 17 [1,3,0,10,8,14,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step185207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174869 : Forces 14 118 16 [1,3,0,10,8,14,12,11,5,0,6,7,2] [] Required := by
  refine advance 7 9 ?_ step181504
  decide +kernel

theorem step163753 : Forces 14 118 15 [1,3,0,10,8,14,12,11,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174869
  decide +kernel

theorem step163754 : Forces 14 118 15 [1,3,0,10,8,0,12,11,5,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step137766 : Forces 14 118 14 [1,3,0,10,8,0,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163752⟩, True.intro⟩, True.intro⟩, step163753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95692 : Forces 14 118 13 [1,3,0,10,8,0,12,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137766
  decide +kernel

theorem step95693 : Forces 14 118 13 [1,3,0,10,8,0,0,11,5,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step55507 : Forces 14 118 12 [1,3,0,10,8,0,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95690⟩, True.intro⟩, True.intro⟩, step95691⟩, step95692⟩, True.intro⟩, True.intro⟩, step95693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55508 : Forces 14 118 12 [1,3,0,10,8,0,0,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step30137 : Forces 14 118 11 [1,3,0,10,8,0,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55504⟩, True.intro⟩, True.intro⟩, step55505⟩, step55506⟩, step55507⟩, True.intro⟩, step55508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55509 : Forces 14 118 12 [1,3,0,0,8,10,0,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step55510 : Forces 14 118 12 [1,3,11,0,8,10,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95694 : Forces 14 118 13 [1,3,0,11,8,10,0,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step95695 : Forces 14 118 13 [1,3,12,11,8,10,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163755 : Forces 14 118 15 [1,3,0,11,8,10,12,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163756 : Forces 14 118 15 [1,3,14,11,8,10,12,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step163757 : Forces 14 118 15 [1,3,0,11,8,10,12,14,5,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step163758 : Forces 14 118 15 [1,3,0,11,8,10,12,0,5,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step137767 : Forces 14 118 14 [1,3,0,11,8,10,12,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163757⟩, True.intro⟩, step163758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95696 : Forces 14 118 13 [1,3,0,11,8,10,12,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137767
  decide +kernel

theorem step163759 : Forces 14 118 15 [1,3,0,11,8,10,0,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163760 : Forces 14 118 15 [1,3,14,11,8,10,0,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181505 : Forces 14 118 17 [1,3,0,11,8,10,14,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181506 : Forces 14 118 17 [1,3,16,11,8,10,14,12,5,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step181507 : Forces 14 118 17 [1,3,0,11,8,10,14,12,5,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174870 : Forces 14 118 16 [1,3,0,11,8,10,14,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163761 : Forces 14 118 15 [1,3,0,11,8,10,14,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174870
  decide +kernel

theorem step163762 : Forces 14 118 15 [1,3,0,11,8,10,0,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step137768 : Forces 14 118 14 [1,3,0,11,8,10,0,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163761⟩, True.intro⟩, True.intro⟩, step163762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95697 : Forces 14 118 13 [1,3,0,11,8,10,0,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137768
  decide +kernel

theorem step95698 : Forces 14 118 13 [1,3,0,11,8,10,0,0,5,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step55511 : Forces 14 118 12 [1,3,0,11,8,10,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95696⟩, step95697⟩, True.intro⟩, step95698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95699 : Forces 14 118 13 [1,3,0,0,8,10,11,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95700 : Forces 14 118 13 [1,3,12,0,8,10,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163763 : Forces 14 118 15 [1,3,0,12,8,10,11,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163764 : Forces 14 118 15 [1,3,14,12,8,10,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step163765 : Forces 14 118 15 [1,3,0,12,8,10,11,14,5,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163766 : Forces 14 118 15 [1,3,0,12,8,10,11,0,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137769 : Forces 14 118 14 [1,3,0,12,8,10,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163765⟩, True.intro⟩, step163766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95701 : Forces 14 118 13 [1,3,0,12,8,10,11,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137769
  decide +kernel

theorem step163767 : Forces 14 118 15 [1,3,0,0,8,10,11,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163768 : Forces 14 118 15 [1,3,14,0,8,10,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181508 : Forces 14 118 17 [1,3,0,14,8,10,11,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181509 : Forces 14 118 17 [1,3,16,14,8,10,11,12,5,0,6,7,2] [] Required := by
  refine collision 2 5 5 9 38 ?_
  decide +kernel

theorem step181510 : Forces 14 118 17 [1,3,0,14,8,10,11,12,5,16,6,7,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step174871 : Forces 14 118 16 [1,3,0,14,8,10,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163769 : Forces 14 118 15 [1,3,0,14,8,10,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174871
  decide +kernel

theorem step163770 : Forces 14 118 15 [1,3,0,0,8,10,11,12,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137770 : Forces 14 118 14 [1,3,0,0,8,10,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163768⟩, step163769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95702 : Forces 14 118 13 [1,3,0,0,8,10,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137770
  decide +kernel

theorem step95703 : Forces 14 118 13 [1,3,0,0,8,10,11,0,5,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step55512 : Forces 14 118 12 [1,3,0,0,8,10,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95700⟩, step95701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95702⟩, True.intro⟩, step95703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95704 : Forces 14 118 13 [1,3,0,0,8,10,0,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step95705 : Forces 14 118 13 [1,3,12,0,8,10,0,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163771 : Forces 14 118 15 [1,3,0,12,8,10,0,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163772 : Forces 14 118 15 [1,3,14,12,8,10,0,11,5,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step163773 : Forces 14 118 15 [1,3,0,12,8,10,14,11,5,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163774 : Forces 14 118 15 [1,3,0,12,8,10,0,11,5,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step137771 : Forces 14 118 14 [1,3,0,12,8,10,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163773⟩, True.intro⟩, True.intro⟩, step163774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95706 : Forces 14 118 13 [1,3,0,12,8,10,0,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137771
  decide +kernel

theorem step163775 : Forces 14 118 15 [1,3,0,0,8,10,12,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163776 : Forces 14 118 15 [1,3,14,0,8,10,12,11,5,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step163777 : Forces 14 118 15 [1,3,0,14,8,10,12,11,5,0,6,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step163778 : Forces 14 118 15 [1,3,0,0,8,10,12,11,5,14,6,7,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step137772 : Forces 14 118 14 [1,3,0,0,8,10,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163776⟩, step163777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95707 : Forces 14 118 13 [1,3,0,0,8,10,12,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137772
  decide +kernel

theorem step95708 : Forces 14 118 13 [1,3,0,0,8,10,0,11,5,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step55513 : Forces 14 118 12 [1,3,0,0,8,10,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95705⟩, step95706⟩, True.intro⟩, True.intro⟩, step95707⟩, True.intro⟩, True.intro⟩, step95708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55514 : Forces 14 118 12 [1,3,0,0,8,10,0,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step30138 : Forces 14 118 11 [1,3,0,0,8,10,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55510⟩, step55511⟩, True.intro⟩, True.intro⟩, step55512⟩, step55513⟩, True.intro⟩, step55514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55515 : Forces 14 118 12 [1,3,0,0,8,0,10,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55516 : Forces 14 118 12 [1,3,11,0,8,0,10,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95709 : Forces 14 118 13 [1,3,0,11,8,0,10,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95710 : Forces 14 118 13 [1,3,12,11,8,0,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163779 : Forces 14 118 15 [1,3,0,11,8,12,10,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163780 : Forces 14 118 15 [1,3,14,11,8,12,10,0,5,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step163781 : Forces 14 118 15 [1,3,0,11,8,12,10,14,5,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step163782 : Forces 14 118 15 [1,3,0,11,8,12,10,0,5,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step137773 : Forces 14 118 14 [1,3,0,11,8,12,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163781⟩, True.intro⟩, step163782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95711 : Forces 14 118 13 [1,3,0,11,8,12,10,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137773
  decide +kernel

theorem step163783 : Forces 14 118 15 [1,3,0,11,8,0,10,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163784 : Forces 14 118 15 [1,3,14,11,8,0,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163785 : Forces 14 118 15 [1,3,0,11,8,14,10,12,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step163786 : Forces 14 118 15 [1,3,0,11,8,0,10,12,5,14,6,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step137774 : Forces 14 118 14 [1,3,0,11,8,0,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163784⟩, True.intro⟩, True.intro⟩, step163785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95712 : Forces 14 118 13 [1,3,0,11,8,0,10,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137774
  decide +kernel

theorem step95713 : Forces 14 118 13 [1,3,0,11,8,0,10,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55517 : Forces 14 118 12 [1,3,0,11,8,0,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95710⟩, True.intro⟩, True.intro⟩, step95711⟩, True.intro⟩, step95712⟩, True.intro⟩, step95713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95714 : Forces 14 118 13 [1,3,0,0,8,11,10,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95715 : Forces 14 118 13 [1,3,12,0,8,11,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163787 : Forces 14 118 15 [1,3,0,12,8,11,10,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163788 : Forces 14 118 15 [1,3,14,12,8,11,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step163789 : Forces 14 118 15 [1,3,0,12,8,11,10,14,5,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step163790 : Forces 14 118 15 [1,3,0,12,8,11,10,0,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137775 : Forces 14 118 14 [1,3,0,12,8,11,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163789⟩, True.intro⟩, step163790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95716 : Forces 14 118 13 [1,3,0,12,8,11,10,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137775
  decide +kernel

theorem step163791 : Forces 14 118 15 [1,3,0,0,8,11,10,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163792 : Forces 14 118 15 [1,3,14,0,8,11,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163793 : Forces 14 118 15 [1,3,0,14,8,11,10,12,5,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step163794 : Forces 14 118 15 [1,3,0,0,8,11,10,12,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137776 : Forces 14 118 14 [1,3,0,0,8,11,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163792⟩, step163793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95717 : Forces 14 118 13 [1,3,0,0,8,11,10,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137776
  decide +kernel

theorem step95718 : Forces 14 118 13 [1,3,0,0,8,11,10,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step55518 : Forces 14 118 12 [1,3,0,0,8,11,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95715⟩, step95716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95717⟩, True.intro⟩, step95718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95719 : Forces 14 118 13 [1,3,0,0,8,0,10,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step95720 : Forces 14 118 13 [1,3,12,0,8,0,10,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163795 : Forces 14 118 15 [1,3,0,12,8,0,10,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163796 : Forces 14 118 15 [1,3,14,12,8,0,10,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step185210 : Forces 14 118 18 [1,3,0,12,8,14,10,11,5,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185211 : Forces 14 118 18 [1,3,17,12,8,14,10,11,5,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step185212 : Forces 14 118 18 [1,3,0,12,8,14,10,11,5,17,6,7,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step181511 : Forces 14 118 17 [1,3,0,12,8,14,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step185210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174872 : Forces 14 118 16 [1,3,0,12,8,14,10,11,5,0,6,7,2] [] Required := by
  refine advance 7 9 ?_ step181511
  decide +kernel

theorem step163797 : Forces 14 118 15 [1,3,0,12,8,14,10,11,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174872
  decide +kernel

theorem step163798 : Forces 14 118 15 [1,3,0,12,8,0,10,11,5,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step137777 : Forces 14 118 14 [1,3,0,12,8,0,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163796⟩, True.intro⟩, True.intro⟩, step163797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95721 : Forces 14 118 13 [1,3,0,12,8,0,10,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137777
  decide +kernel

theorem step163799 : Forces 14 118 15 [1,3,0,0,8,12,10,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163800 : Forces 14 118 15 [1,3,14,0,8,12,10,11,5,0,6,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step163801 : Forces 14 118 15 [1,3,0,14,8,12,10,11,5,0,6,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step163802 : Forces 14 118 15 [1,3,0,0,8,12,10,11,5,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step137778 : Forces 14 118 14 [1,3,0,0,8,12,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163800⟩, step163801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95722 : Forces 14 118 13 [1,3,0,0,8,12,10,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137778
  decide +kernel

theorem step95723 : Forces 14 118 13 [1,3,0,0,8,0,10,11,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step55519 : Forces 14 118 12 [1,3,0,0,8,0,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95720⟩, step95721⟩, True.intro⟩, step95722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55520 : Forces 14 118 12 [1,3,0,0,8,0,10,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30139 : Forces 14 118 11 [1,3,0,0,8,0,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55516⟩, step55517⟩, True.intro⟩, step55518⟩, True.intro⟩, step55519⟩, True.intro⟩, step55520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30140 : Forces 14 118 11 [1,3,0,0,8,0,0,10,5,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step30141 : Forces 14 118 11 [1,3,0,0,8,0,0,0,5,10,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step16380 : Forces 14 118 10 [1,3,0,0,8,0,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step30135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30136⟩, step30137⟩, True.intro⟩, step30138⟩, step30139⟩, step30140⟩, True.intro⟩, step30141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7948 : Forces 14 118 9 [1,3,0,0,8,0,0,0,5,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step16380
  decide +kernel

end Pure14L118
