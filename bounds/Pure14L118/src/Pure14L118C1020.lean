import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42744 : Forces 14 118 11 [3,1,0,9,0,0,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step42745 : Forces 14 118 11 [3,1,10,9,0,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step81651 : Forces 14 118 12 [3,1,0,9,10,0,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step81652 : Forces 14 118 12 [3,1,11,9,10,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step81653 : Forces 14 118 12 [3,1,0,9,10,11,0,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129839 : Forces 14 118 13 [3,1,0,9,10,0,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129840 : Forces 14 118 13 [3,1,12,9,10,0,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step129841 : Forces 14 118 13 [3,1,0,9,10,12,11,6,8,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e34618828c2)] ?_
  decide +kernel

theorem step129842 : Forces 14 118 13 [3,1,0,9,10,0,11,6,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129843 : Forces 14 118 13 [3,1,0,9,10,0,11,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step81654 : Forces 14 118 12 [3,1,0,9,10,0,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129840⟩, True.intro⟩, True.intro⟩, step129841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129842⟩, step129843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81655 : Forces 14 118 12 [3,1,0,9,10,0,0,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step81656 : Forces 14 118 12 [3,1,0,9,10,0,0,6,8,0,11,5,2] [] Required := by
  refine priced 9999 [(513,p 0x1b35491aa4154c9314418834618830c2),(256,p 0x1b354916a4154c831439882c518828c2),(513,p 0x294a22318c1c318818c2)] ?_
  decide +kernel

theorem step42746 : Forces 14 118 11 [3,1,0,9,10,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81652⟩, True.intro⟩, True.intro⟩, step81653⟩, step81654⟩, True.intro⟩, True.intro⟩, step81655⟩, step81656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81657 : Forces 14 118 12 [3,1,0,9,0,10,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81658 : Forces 14 118 12 [3,1,11,9,0,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x1b5ca52452904c839878c520528c2944),(435,p 0x6d7294914a41320e61a3148),(1304,p 0x6d7294914a4111ce61a2948),(435,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step81659 : Forces 14 118 12 [3,1,0,9,11,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129844 : Forces 14 118 13 [3,1,0,9,0,10,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129845 : Forces 14 118 13 [3,1,12,9,0,10,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step129846 : Forces 14 118 13 [3,1,0,9,12,10,11,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step129847 : Forces 14 118 13 [3,1,0,9,0,10,11,6,8,12,0,5,2] [] Required := by
  refine priced 10002 [(227,p 0xd9ab50d5a46ad02d6726414834618830c2),(228,p 0x366ad42d692239482c518820c2),(909,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129848 : Forces 14 118 13 [3,1,0,9,0,10,11,6,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step81660 : Forces 14 118 12 [3,1,0,9,0,10,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129845⟩, True.intro⟩, step129846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129847⟩, step129848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81661 : Forces 14 118 12 [3,1,0,9,0,10,0,6,8,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step129849 : Forces 14 118 13 [3,1,0,9,0,10,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129850 : Forces 14 118 13 [3,1,12,9,0,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129851 : Forces 14 118 13 [3,1,0,9,12,10,0,6,8,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step129852 : Forces 14 118 13 [3,1,0,9,0,10,12,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129853 : Forces 14 118 13 [3,1,0,9,0,10,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81662 : Forces 14 118 12 [3,1,0,9,0,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step129849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129850⟩, True.intro⟩, step129851⟩, True.intro⟩, step129852⟩, True.intro⟩, True.intro⟩, step129853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42747 : Forces 14 118 11 [3,1,0,9,0,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81658⟩, True.intro⟩, step81659⟩, True.intro⟩, step81660⟩, True.intro⟩, True.intro⟩, step81661⟩, step81662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81663 : Forces 14 118 12 [3,1,0,9,0,0,10,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81664 : Forces 14 118 12 [3,1,11,9,0,0,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step129854 : Forces 14 118 13 [3,1,0,9,11,0,10,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129855 : Forces 14 118 13 [3,1,12,9,11,0,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129856 : Forces 14 118 13 [3,1,0,9,11,12,10,6,8,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0xdaa529224418818c2)] ?_
  decide +kernel

theorem step129857 : Forces 14 118 13 [3,1,0,9,11,0,10,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step159070 : Forces 14 118 14 [3,1,0,9,11,0,10,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159071 : Forces 14 118 14 [3,1,13,9,11,0,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159072 : Forces 14 118 14 [3,1,0,9,11,13,10,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step159073 : Forces 14 118 14 [3,1,0,9,11,0,10,6,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129858 : Forces 14 118 13 [3,1,0,9,11,0,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step159070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159071⟩, True.intro⟩, True.intro⟩, step159072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81665 : Forces 14 118 12 [3,1,0,9,11,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129855⟩, True.intro⟩, True.intro⟩, step129856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129857⟩, step129858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129859 : Forces 14 118 13 [3,1,0,9,0,11,10,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129860 : Forces 14 118 13 [3,1,12,9,0,11,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129861 : Forces 14 118 13 [3,1,0,9,12,11,10,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step129862 : Forces 14 118 13 [3,1,0,9,0,11,10,6,8,12,0,5,2] [] Required := by
  refine priced 10002 [(227,p 0xd9ab50d5a46ad02d6726414834618830c2),(228,p 0x366ad42d692239482c518820c2),(909,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step159074 : Forces 14 118 14 [3,1,0,9,0,11,10,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159075 : Forces 14 118 14 [3,1,13,9,0,11,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159076 : Forces 14 118 14 [3,1,0,9,13,11,10,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step159077 : Forces 14 118 14 [3,1,0,9,0,11,10,6,8,13,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step129863 : Forces 14 118 13 [3,1,0,9,0,11,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step159074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159075⟩, True.intro⟩, step159076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81666 : Forces 14 118 12 [3,1,0,9,0,11,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129860⟩, True.intro⟩, step129861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129862⟩, step129863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81667 : Forces 14 118 12 [3,1,0,9,0,0,10,6,8,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step81668 : Forces 14 118 12 [3,1,0,9,0,0,10,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42748 : Forces 14 118 11 [3,1,0,9,0,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81664⟩, True.intro⟩, step81665⟩, step81666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81667⟩, step81668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42749 : Forces 14 118 11 [3,1,0,9,0,0,0,6,8,10,0,5,2] [] Required := by
  refine priced 10002 [(62,p 0x6cd5a86ad235682eaa6414834618828c2),(63,p 0x6cd5a86ad235682aaa2394834518828c2),(625,p 0x6cd5a86ad22d682a9a2394834518828c2),(63,p 0x6cd5a86ad22d682a9a239482c518828c2),(312,p 0x1b316a2689a294824418820c2)] ?_
  decide +kernel

theorem step81669 : Forces 14 118 12 [3,1,0,9,0,0,0,6,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step81670 : Forces 14 118 12 [3,1,11,9,0,0,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129864 : Forces 14 118 13 [3,1,0,9,11,0,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step129865 : Forces 14 118 13 [3,1,12,9,11,0,0,6,8,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x366a922d482a99062873103186),(2,p 0x1b294914a4134473143188),(2,p 0xa52889e318a)] ?_
  decide +kernel

theorem step129866 : Forces 14 118 13 [3,1,0,9,11,12,0,6,8,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step159078 : Forces 14 118 14 [3,1,0,9,11,0,12,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159079 : Forces 14 118 14 [3,1,13,9,11,0,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184688 : Forces 14 118 17 [3,1,0,9,11,13,12,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184689 : Forces 14 118 17 [3,1,16,9,11,13,12,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184690 : Forces 14 118 17 [3,1,0,9,11,13,12,6,8,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step180373 : Forces 14 118 16 [3,1,0,9,11,13,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step184688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172848 : Forces 14 118 15 [3,1,0,9,11,13,12,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180373
  decide +kernel

theorem step159080 : Forces 14 118 14 [3,1,0,9,11,13,12,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step172848
  decide +kernel

theorem step159081 : Forces 14 118 14 [3,1,0,9,11,0,12,6,8,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129867 : Forces 14 118 13 [3,1,0,9,11,0,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step159078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159079⟩, True.intro⟩, True.intro⟩, step159080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129868 : Forces 14 118 13 [3,1,0,9,11,0,0,6,8,12,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step81671 : Forces 14 118 12 [3,1,0,9,11,0,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step129864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129865⟩, True.intro⟩, True.intro⟩, step129866⟩, step129867⟩, True.intro⟩, True.intro⟩, step129868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129869 : Forces 14 118 13 [3,1,0,9,0,11,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129870 : Forces 14 118 13 [3,1,12,9,0,11,0,6,8,0,10,5,2] [] Required := by
  refine priced 10002 [(667,p 0x1b294914a41320e61e3148),(1333,p 0xc94a4911ce61a3148),(667,p 0x5294447398314a)] ?_
  decide +kernel

theorem step159082 : Forces 14 118 14 [3,1,0,9,12,11,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159083 : Forces 14 118 14 [3,1,13,9,12,11,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184691 : Forces 14 118 17 [3,1,0,9,12,11,13,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184692 : Forces 14 118 17 [3,1,16,9,12,11,13,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184693 : Forces 14 118 17 [3,1,0,9,12,11,13,6,8,16,10,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step180374 : Forces 14 118 16 [3,1,0,9,12,11,13,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step184691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172849 : Forces 14 118 15 [3,1,0,9,12,11,13,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180374
  decide +kernel

theorem step159084 : Forces 14 118 14 [3,1,0,9,12,11,13,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step172849
  decide +kernel

theorem step159085 : Forces 14 118 14 [3,1,0,9,12,11,0,6,8,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step129871 : Forces 14 118 13 [3,1,0,9,12,11,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step159082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159084⟩, True.intro⟩, True.intro⟩, step159085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159086 : Forces 14 118 14 [3,1,0,9,0,11,12,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159087 : Forces 14 118 14 [3,1,13,9,0,11,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184694 : Forces 14 118 17 [3,1,0,9,13,11,12,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184695 : Forces 14 118 17 [3,1,16,9,13,11,12,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184696 : Forces 14 118 17 [3,1,0,9,13,11,12,6,8,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step180375 : Forces 14 118 16 [3,1,0,9,13,11,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step184694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172850 : Forces 14 118 15 [3,1,0,9,13,11,12,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180375
  decide +kernel

theorem step159088 : Forces 14 118 14 [3,1,0,9,13,11,12,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step172850
  decide +kernel

theorem step159089 : Forces 14 118 14 [3,1,0,9,0,11,12,6,8,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step129872 : Forces 14 118 13 [3,1,0,9,0,11,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step159086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159087⟩, True.intro⟩, step159088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129873 : Forces 14 118 13 [3,1,0,9,0,11,0,6,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81672 : Forces 14 118 12 [3,1,0,9,0,11,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step129869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129870⟩, True.intro⟩, step129871⟩, True.intro⟩, step129872⟩, True.intro⟩, True.intro⟩, step129873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81673 : Forces 14 118 12 [3,1,0,9,0,0,11,6,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step81674 : Forces 14 118 12 [3,1,0,9,0,0,0,6,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step42750 : Forces 14 118 11 [3,1,0,9,0,0,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step81669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81670⟩, True.intro⟩, step81671⟩, step81672⟩, step81673⟩, True.intro⟩, True.intro⟩, step81674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22585 : Forces 14 118 10 [3,1,0,9,0,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42745⟩, True.intro⟩, step42746⟩, step42747⟩, step42748⟩, True.intro⟩, True.intro⟩, step42749⟩, step42750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42751 : Forces 14 118 11 [3,1,0,0,9,0,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step42752 : Forces 14 118 11 [3,1,10,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step81675 : Forces 14 118 12 [3,1,0,10,9,0,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step81676 : Forces 14 118 12 [3,1,11,10,9,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step81677 : Forces 14 118 12 [3,1,0,10,9,11,0,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939439c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129874 : Forces 14 118 13 [3,1,0,10,9,0,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129875 : Forces 14 118 13 [3,1,12,10,9,0,11,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step129876 : Forces 14 118 13 [3,1,0,10,9,12,11,6,8,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e34618828c2)] ?_
  decide +kernel

theorem step129877 : Forces 14 118 13 [3,1,0,10,9,0,11,6,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129878 : Forces 14 118 13 [3,1,0,10,9,0,11,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step81678 : Forces 14 118 12 [3,1,0,10,9,0,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129875⟩, True.intro⟩, True.intro⟩, step129876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129877⟩, step129878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81679 : Forces 14 118 12 [3,1,0,10,9,0,0,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step81680 : Forces 14 118 12 [3,1,0,10,9,0,0,6,8,0,11,5,2] [] Required := by
  refine priced 9999 [(513,p 0x1b35491aa4154c9314418834618830c2),(256,p 0x1b354916a4154c831439882c518828c2),(513,p 0x294a22318c1c318818c2)] ?_
  decide +kernel

theorem step42753 : Forces 14 118 11 [3,1,0,10,9,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81676⟩, True.intro⟩, True.intro⟩, step81677⟩, step81678⟩, True.intro⟩, True.intro⟩, step81679⟩, step81680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42754 : Forces 14 118 11 [3,1,0,0,9,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step81681 : Forces 14 118 12 [3,1,0,0,9,0,10,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81682 : Forces 14 118 12 [3,1,11,0,9,0,10,6,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x36d96a48a520528e4c831468a41852082902),(477,p 0xd94a5073182108),(476,p 0xb94a5073182108),(476,p 0xb94a5063182108),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step129879 : Forces 14 118 13 [3,1,0,11,9,0,10,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129880 : Forces 14 118 13 [3,1,12,11,9,0,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step129881 : Forces 14 118 13 [3,1,0,11,9,12,10,6,8,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0xdaa529224418818c2)] ?_
  decide +kernel

theorem step129882 : Forces 14 118 13 [3,1,0,11,9,0,10,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step129883 : Forces 14 118 13 [3,1,0,11,9,0,10,6,8,0,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e4c931439882c518828c2),(417,p 0x294a1e318a1c318818c2),(417,p 0xa528318c1c318818c2)] ?_
  decide +kernel

theorem step81683 : Forces 14 118 12 [3,1,0,11,9,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129880⟩, True.intro⟩, True.intro⟩, step129881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129882⟩, step129883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81684 : Forces 14 118 12 [3,1,0,0,9,11,10,6,8,0,0,5,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step81685 : Forces 14 118 12 [3,1,0,0,9,0,10,6,8,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81686 : Forces 14 118 12 [3,1,0,0,9,0,10,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42755 : Forces 14 118 11 [3,1,0,0,9,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81682⟩, step81683⟩, True.intro⟩, step81684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81685⟩, step81686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42756 : Forces 14 118 11 [3,1,0,0,9,0,0,6,8,10,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42757 : Forces 14 118 11 [3,1,0,0,9,0,0,6,8,0,10,5,2] [] Required := by
  refine priced 10004 [(111,p 0x366a9235482e992629134618830c2),(222,p 0x366a9235482e992629134618828c2),(111,p 0x366a9235482a992628f34618828c2),(223,p 0x366a9235482a992628f2c518828c2),(1000,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step22586 : Forces 14 118 10 [3,1,0,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42752⟩, step42753⟩, True.intro⟩, step42754⟩, step42755⟩, True.intro⟩, True.intro⟩, step42756⟩, step42757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42758 : Forces 14 118 11 [3,1,0,0,0,9,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42759 : Forces 14 118 11 [3,1,10,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step81687 : Forces 14 118 12 [3,1,0,10,0,9,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81688 : Forces 14 118 12 [3,1,11,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x1b5ca52452904c839878c520528c2944),(435,p 0x6d7294914a41320e61a3148),(1304,p 0x6d7294914a4111ce61a2948),(435,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step81689 : Forces 14 118 12 [3,1,0,10,11,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x36d9aa48d520a94730939441c834618830c2),(351,p 0x36d9aa48d520a92730939439c834618830c2),(526,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129884 : Forces 14 118 13 [3,1,0,10,0,9,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129885 : Forces 14 118 13 [3,1,12,10,0,9,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step129886 : Forces 14 118 13 [3,1,0,10,12,9,11,6,8,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0xdaa529224418818c2)] ?_
  decide +kernel

theorem step129887 : Forces 14 118 13 [3,1,0,10,0,9,11,6,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step129888 : Forces 14 118 13 [3,1,0,10,0,9,11,6,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step81690 : Forces 14 118 12 [3,1,0,10,0,9,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129885⟩, True.intro⟩, step129886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129887⟩, step129888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81691 : Forces 14 118 12 [3,1,0,10,0,9,0,6,8,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step129889 : Forces 14 118 13 [3,1,0,10,0,9,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129890 : Forces 14 118 13 [3,1,12,10,0,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129891 : Forces 14 118 13 [3,1,0,10,12,9,0,6,8,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step129892 : Forces 14 118 13 [3,1,0,10,0,9,12,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129893 : Forces 14 118 13 [3,1,0,10,0,9,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81692 : Forces 14 118 12 [3,1,0,10,0,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step129889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129890⟩, True.intro⟩, step129891⟩, True.intro⟩, step129892⟩, True.intro⟩, True.intro⟩, step129893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42760 : Forces 14 118 11 [3,1,0,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81688⟩, True.intro⟩, step81689⟩, True.intro⟩, step81690⟩, True.intro⟩, True.intro⟩, step81691⟩, step81692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42761 : Forces 14 118 11 [3,1,0,0,10,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step42762 : Forces 14 118 11 [3,1,0,0,0,9,10,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x6db35491aa40b51c528c4d134618830c2),(555,p 0x1b6ca52452903cd24418820c2),(278,p 0x1b64a52452903cd24418820c2),(556,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step42763 : Forces 14 118 11 [3,1,0,0,0,9,0,6,8,10,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step81693 : Forces 14 118 12 [3,1,0,0,0,9,0,6,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step81694 : Forces 14 118 12 [3,1,11,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129894 : Forces 14 118 13 [3,1,0,11,0,9,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129895 : Forces 14 118 13 [3,1,12,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step159090 : Forces 14 118 14 [3,1,0,11,12,9,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159091 : Forces 14 118 14 [3,1,13,11,12,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184697 : Forces 14 118 17 [3,1,0,11,12,9,13,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184698 : Forces 14 118 17 [3,1,16,11,12,9,13,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184699 : Forces 14 118 17 [3,1,0,11,12,9,13,6,8,16,10,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step180376 : Forces 14 118 16 [3,1,0,11,12,9,13,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step184697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172851 : Forces 14 118 15 [3,1,0,11,12,9,13,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180376
  decide +kernel

theorem step159092 : Forces 14 118 14 [3,1,0,11,12,9,13,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step172851
  decide +kernel

theorem step159093 : Forces 14 118 14 [3,1,0,11,12,9,0,6,8,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step129896 : Forces 14 118 13 [3,1,0,11,12,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step159090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159092⟩, True.intro⟩, True.intro⟩, step159093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159094 : Forces 14 118 14 [3,1,0,11,0,9,12,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159095 : Forces 14 118 14 [3,1,13,11,0,9,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184700 : Forces 14 118 17 [3,1,0,11,13,9,12,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184701 : Forces 14 118 17 [3,1,16,11,13,9,12,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184702 : Forces 14 118 17 [3,1,0,11,13,9,12,6,8,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step180377 : Forces 14 118 16 [3,1,0,11,13,9,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step184700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172852 : Forces 14 118 15 [3,1,0,11,13,9,12,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180377
  decide +kernel

theorem step159096 : Forces 14 118 14 [3,1,0,11,13,9,12,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step172852
  decide +kernel

theorem step159097 : Forces 14 118 14 [3,1,0,11,0,9,12,6,8,13,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step129897 : Forces 14 118 13 [3,1,0,11,0,9,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step159094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159095⟩, True.intro⟩, step159096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129898 : Forces 14 118 13 [3,1,0,11,0,9,0,6,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81695 : Forces 14 118 12 [3,1,0,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step129894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129895⟩, True.intro⟩, step129896⟩, True.intro⟩, step129897⟩, True.intro⟩, True.intro⟩, step129898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129899 : Forces 14 118 13 [3,1,0,0,11,9,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step129900 : Forces 14 118 13 [3,1,12,0,11,9,0,6,8,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step129901 : Forces 14 118 13 [3,1,0,12,11,9,0,6,8,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step129902 : Forces 14 118 13 [3,1,0,0,11,9,12,6,8,0,10,5,2] [] Required := by
  refine priced 10006 [(556,p 0x6cd5246a90294714a31134618830c2),(555,p 0xb94a48b1c318818c2),(556,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step129903 : Forces 14 118 13 [3,1,0,0,11,9,0,6,8,12,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step81696 : Forces 14 118 12 [3,1,0,0,11,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step129899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129900⟩, step129901⟩, True.intro⟩, True.intro⟩, step129902⟩, True.intro⟩, True.intro⟩, step129903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81697 : Forces 14 118 12 [3,1,0,0,0,9,11,6,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step81698 : Forces 14 118 12 [3,1,0,0,0,9,0,6,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42764 : Forces 14 118 11 [3,1,0,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step81693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81694⟩, step81695⟩, step81696⟩, True.intro⟩, step81697⟩, True.intro⟩, True.intro⟩, step81698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22587 : Forces 14 118 10 [3,1,0,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42759⟩, step42760⟩, step42761⟩, True.intro⟩, step42762⟩, True.intro⟩, True.intro⟩, step42763⟩, step42764⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
