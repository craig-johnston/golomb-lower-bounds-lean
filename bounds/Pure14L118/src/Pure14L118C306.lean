import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29609 : Forces 14 118 11 [1,3,0,9,0,0,0,5,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step29610 : Forces 14 118 11 [1,3,10,9,0,0,0,5,7,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0xdae529229482689a2948),(1428,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step54676 : Forces 14 118 12 [1,3,0,9,10,0,0,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step54677 : Forces 14 118 12 [1,3,11,9,10,0,0,5,7,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step54678 : Forces 14 118 12 [1,3,0,9,10,11,0,5,7,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step137065 : Forces 14 118 14 [1,3,0,9,10,0,11,5,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137066 : Forces 14 118 14 [1,3,13,9,10,0,11,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step137067 : Forces 14 118 14 [1,3,0,9,10,13,11,5,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step137068 : Forces 14 118 14 [1,3,0,9,10,0,11,5,7,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step137069 : Forces 14 118 14 [1,3,0,9,10,0,11,5,7,0,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94644 : Forces 14 118 13 [1,3,0,9,10,0,11,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step137065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137066⟩, True.intro⟩, True.intro⟩, step137067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137068⟩, step137069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54679 : Forces 14 118 12 [1,3,0,9,10,0,11,5,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step94644
  decide +kernel

theorem step54680 : Forces 14 118 12 [1,3,0,9,10,0,0,5,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step54681 : Forces 14 118 12 [1,3,0,9,10,0,0,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step29611 : Forces 14 118 11 [1,3,0,9,10,0,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54677⟩, True.intro⟩, True.intro⟩, step54678⟩, step54679⟩, True.intro⟩, True.intro⟩, step54680⟩, step54681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54682 : Forces 14 118 12 [1,3,0,9,0,10,0,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step54683 : Forces 14 118 12 [1,3,11,9,0,10,0,5,7,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6d7294914a41320e61a3148),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step54684 : Forces 14 118 12 [1,3,0,9,11,10,0,5,7,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step137070 : Forces 14 118 14 [1,3,0,9,0,10,11,5,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step137071 : Forces 14 118 14 [1,3,13,9,0,10,11,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step137072 : Forces 14 118 14 [1,3,0,9,13,10,11,5,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step137073 : Forces 14 118 14 [1,3,0,9,0,10,11,5,7,13,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xd9ab50d5a46ad02d6726414834618830c2),(1,p 0xd9ab50d5a46ad02d6726414834518828c2),(1,p 0x6cd5a86ad2356826414834518828c2),(3,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step137074 : Forces 14 118 14 [1,3,0,9,0,10,11,5,7,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94645 : Forces 14 118 13 [1,3,0,9,0,10,11,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step137070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137071⟩, True.intro⟩, step137072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137073⟩, step137074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54685 : Forces 14 118 12 [1,3,0,9,0,10,11,5,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step94645
  decide +kernel

theorem step54686 : Forces 14 118 12 [1,3,0,9,0,10,0,5,7,11,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad435691ab41528e626414834618830c2),(139,p 0x366ad435691ab41528e622394834618830c2),(277,p 0x1b356a16b49324e61a314824418820c2),(278,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step137075 : Forces 14 118 14 [1,3,0,9,0,10,0,5,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137076 : Forces 14 118 14 [1,3,13,9,0,10,0,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163223 : Forces 14 118 15 [1,3,0,9,13,10,0,5,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163224 : Forces 14 118 15 [1,3,14,9,13,10,0,5,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163225 : Forces 14 118 15 [1,3,0,9,13,10,14,5,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step163226 : Forces 14 118 15 [1,3,0,9,13,10,0,5,7,14,11,6,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step137077 : Forces 14 118 14 [1,3,0,9,13,10,0,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step163223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163225⟩, True.intro⟩, True.intro⟩, step163226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163227 : Forces 14 118 15 [1,3,0,9,0,10,13,5,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163228 : Forces 14 118 15 [1,3,14,9,0,10,13,5,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163229 : Forces 14 118 15 [1,3,0,9,14,10,13,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step163230 : Forces 14 118 15 [1,3,0,9,0,10,13,5,7,14,11,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step137078 : Forces 14 118 14 [1,3,0,9,0,10,13,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step163227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163228⟩, True.intro⟩, step163229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137079 : Forces 14 118 14 [1,3,0,9,0,10,0,5,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step94646 : Forces 14 118 13 [1,3,0,9,0,10,0,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step137075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137076⟩, True.intro⟩, step137077⟩, True.intro⟩, step137078⟩, True.intro⟩, True.intro⟩, step137079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54687 : Forces 14 118 12 [1,3,0,9,0,10,0,5,7,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step94646
  decide +kernel

theorem step29612 : Forces 14 118 11 [1,3,0,9,0,10,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54683⟩, True.intro⟩, step54684⟩, True.intro⟩, step54685⟩, True.intro⟩, True.intro⟩, step54686⟩, step54687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54688 : Forces 14 118 12 [1,3,0,9,0,0,10,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step54689 : Forces 14 118 12 [1,3,11,9,0,0,10,5,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step137080 : Forces 14 118 14 [1,3,0,9,11,0,10,5,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137081 : Forces 14 118 14 [1,3,13,9,11,0,10,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step163231 : Forces 14 118 15 [1,3,0,9,11,13,10,5,7,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step163232 : Forces 14 118 15 [1,3,14,9,11,13,10,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step163233 : Forces 14 118 15 [1,3,0,9,11,13,10,5,7,14,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034518828c2)] ?_
  decide +kernel

theorem step163234 : Forces 14 118 15 [1,3,0,9,11,13,10,5,7,0,14,6,2] [] Required := by
  refine collision 6 9 10 13 22 ?_
  decide +kernel

theorem step137082 : Forces 14 118 14 [1,3,0,9,11,13,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step163231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163233⟩, step163234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137083 : Forces 14 118 14 [1,3,0,9,11,0,10,5,7,13,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step163235 : Forces 14 118 15 [1,3,0,9,11,0,10,5,7,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163236 : Forces 14 118 15 [1,3,14,9,11,0,10,5,7,0,13,6,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step181367 : Forces 14 118 17 [1,3,0,9,11,14,10,5,7,0,13,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181368 : Forces 14 118 17 [1,3,16,9,11,14,10,5,7,0,13,6,2] [] Required := by
  refine collision 1 3 10 12 19 ?_
  decide +kernel

theorem step181369 : Forces 14 118 17 [1,3,0,9,11,14,10,5,7,16,13,6,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step174727 : Forces 14 118 16 [1,3,0,9,11,14,10,5,7,0,13,6,2] [] Required := by
  refine splitGap ?_ step181367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163237 : Forces 14 118 15 [1,3,0,9,11,14,10,5,7,0,13,6,2] [] Required := by
  refine advance 6 8 ?_ step174727
  decide +kernel

theorem step163238 : Forces 14 118 15 [1,3,0,9,11,0,10,5,7,14,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step137084 : Forces 14 118 14 [1,3,0,9,11,0,10,5,7,0,13,6,2] [] Required := by
  refine splitGap ?_ step163235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163236⟩, True.intro⟩, True.intro⟩, step163237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94647 : Forces 14 118 13 [1,3,0,9,11,0,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step137080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137081⟩, True.intro⟩, True.intro⟩, step137082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137083⟩, step137084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54690 : Forces 14 118 12 [1,3,0,9,11,0,10,5,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step94647
  decide +kernel

theorem step137085 : Forces 14 118 14 [1,3,0,9,0,11,10,5,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step137086 : Forces 14 118 14 [1,3,13,9,0,11,10,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step137087 : Forces 14 118 14 [1,3,0,9,13,11,10,5,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step137088 : Forces 14 118 14 [1,3,0,9,0,11,10,5,7,13,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xd9ab50d5a46ad02d6726414834618830c2),(1,p 0xd9ab50d5a46ad02d6726414834518828c2),(1,p 0x6cd5a86ad2356826414834518828c2),(3,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step137089 : Forces 14 118 14 [1,3,0,9,0,11,10,5,7,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94648 : Forces 14 118 13 [1,3,0,9,0,11,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step137085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137086⟩, True.intro⟩, step137087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137088⟩, step137089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54691 : Forces 14 118 12 [1,3,0,9,0,11,10,5,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step94648
  decide +kernel

theorem step54692 : Forces 14 118 12 [1,3,0,9,0,0,10,5,7,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step137090 : Forces 14 118 14 [1,3,0,9,0,0,10,5,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step137091 : Forces 14 118 14 [1,3,13,9,0,0,10,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137092 : Forces 14 118 14 [1,3,0,9,13,0,10,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step163239 : Forces 14 118 15 [1,3,0,9,0,13,10,5,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163240 : Forces 14 118 15 [1,3,14,9,0,13,10,5,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163241 : Forces 14 118 15 [1,3,0,9,14,13,10,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step163242 : Forces 14 118 15 [1,3,0,9,0,13,10,5,7,14,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step137093 : Forces 14 118 14 [1,3,0,9,0,13,10,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step163239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163240⟩, True.intro⟩, step163241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137094 : Forces 14 118 14 [1,3,0,9,0,0,10,5,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step94649 : Forces 14 118 13 [1,3,0,9,0,0,10,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step137090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137091⟩, True.intro⟩, step137092⟩, step137093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54693 : Forces 14 118 12 [1,3,0,9,0,0,10,5,7,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step94649
  decide +kernel

theorem step29613 : Forces 14 118 11 [1,3,0,9,0,0,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54689⟩, True.intro⟩, step54690⟩, step54691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54692⟩, step54693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29614 : Forces 14 118 11 [1,3,0,9,0,0,0,5,7,10,0,6,2] [] Required := by
  refine priced 10002 [(313,p 0x6cd5a86ad235682aaa2414834618830c2),(156,p 0x6cd5a86ad235682aaa2414834518828c2),(312,p 0x6cd5a86ad22d682a9a231482c518828c2),(313,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step54694 : Forces 14 118 12 [1,3,0,9,0,0,0,5,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step54695 : Forces 14 118 12 [1,3,11,9,0,0,0,5,7,0,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x2e529229482679a2948),(1,p 0x1529492269a2948),(1,p 0x152949226962948)] ?_
  decide +kernel

theorem step137095 : Forces 14 118 14 [1,3,0,9,11,0,0,5,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step137096 : Forces 14 118 14 [1,3,13,9,11,0,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step163243 : Forces 14 118 15 [1,3,0,9,11,13,0,5,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163244 : Forces 14 118 15 [1,3,14,9,11,13,0,5,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174728 : Forces 14 118 16 [1,3,0,9,11,13,14,5,7,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174729 : Forces 14 118 16 [1,3,15,9,11,13,14,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174730 : Forces 14 118 16 [1,3,0,9,11,13,14,5,7,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step163245 : Forces 14 118 15 [1,3,0,9,11,13,14,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step174728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163246 : Forces 14 118 15 [1,3,0,9,11,13,0,5,7,14,10,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step137097 : Forces 14 118 14 [1,3,0,9,11,13,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step163243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163245⟩, True.intro⟩, True.intro⟩, step163246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137098 : Forces 14 118 14 [1,3,0,9,11,0,13,5,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step137099 : Forces 14 118 14 [1,3,0,9,11,0,0,5,7,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step94650 : Forces 14 118 13 [1,3,0,9,11,0,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step137095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137096⟩, True.intro⟩, True.intro⟩, step137097⟩, step137098⟩, True.intro⟩, True.intro⟩, step137099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54696 : Forces 14 118 12 [1,3,0,9,11,0,0,5,7,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step94650
  decide +kernel

theorem step137100 : Forces 14 118 14 [1,3,0,9,0,11,0,5,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137101 : Forces 14 118 14 [1,3,13,9,0,11,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step163247 : Forces 14 118 15 [1,3,0,9,13,11,0,5,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163248 : Forces 14 118 15 [1,3,14,9,13,11,0,5,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174731 : Forces 14 118 16 [1,3,0,9,13,11,14,5,7,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174732 : Forces 14 118 16 [1,3,15,9,13,11,14,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174733 : Forces 14 118 16 [1,3,0,9,13,11,14,5,7,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step163249 : Forces 14 118 15 [1,3,0,9,13,11,14,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step174731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163250 : Forces 14 118 15 [1,3,0,9,13,11,0,5,7,14,10,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step137102 : Forces 14 118 14 [1,3,0,9,13,11,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step163247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163249⟩, True.intro⟩, True.intro⟩, step163250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137103 : Forces 14 118 14 [1,3,0,9,0,11,13,5,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step137104 : Forces 14 118 14 [1,3,0,9,0,11,0,5,7,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step94651 : Forces 14 118 13 [1,3,0,9,0,11,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step137100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137101⟩, True.intro⟩, step137102⟩, True.intro⟩, step137103⟩, True.intro⟩, True.intro⟩, step137104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54697 : Forces 14 118 12 [1,3,0,9,0,11,0,5,7,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step94651
  decide +kernel

theorem step54698 : Forces 14 118 12 [1,3,0,9,0,0,11,5,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step54699 : Forces 14 118 12 [1,3,0,9,0,0,0,5,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step29615 : Forces 14 118 11 [1,3,0,9,0,0,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step54694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54695⟩, True.intro⟩, step54696⟩, step54697⟩, step54698⟩, True.intro⟩, True.intro⟩, step54699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15928 : Forces 14 118 10 [1,3,0,9,0,0,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step29609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29610⟩, True.intro⟩, step29611⟩, step29612⟩, step29613⟩, True.intro⟩, True.intro⟩, step29614⟩, step29615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29616 : Forces 14 118 11 [1,3,0,0,9,0,0,5,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step29617 : Forces 14 118 11 [1,3,10,0,9,0,0,5,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step54700 : Forces 14 118 12 [1,3,0,10,9,0,0,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step54701 : Forces 14 118 12 [1,3,11,10,9,0,0,5,7,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step54702 : Forces 14 118 12 [1,3,0,10,9,11,0,5,7,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step137105 : Forces 14 118 14 [1,3,0,10,9,0,11,5,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137106 : Forces 14 118 14 [1,3,13,10,9,0,11,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step163251 : Forces 14 118 15 [1,3,0,10,9,13,11,5,7,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step163252 : Forces 14 118 15 [1,3,14,10,9,13,11,5,7,0,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step163253 : Forces 14 118 15 [1,3,0,10,9,13,11,5,7,14,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034518828c2)] ?_
  decide +kernel

theorem step163254 : Forces 14 118 15 [1,3,0,10,9,13,11,5,7,0,14,6,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step137107 : Forces 14 118 14 [1,3,0,10,9,13,11,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step163251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163253⟩, step163254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137108 : Forces 14 118 14 [1,3,0,10,9,0,11,5,7,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step137109 : Forces 14 118 14 [1,3,0,10,9,0,11,5,7,0,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94652 : Forces 14 118 13 [1,3,0,10,9,0,11,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step137105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137106⟩, True.intro⟩, True.intro⟩, step137107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137108⟩, step137109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54703 : Forces 14 118 12 [1,3,0,10,9,0,11,5,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step94652
  decide +kernel

theorem step54704 : Forces 14 118 12 [1,3,0,10,9,0,0,5,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step54705 : Forces 14 118 12 [1,3,0,10,9,0,0,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step29618 : Forces 14 118 11 [1,3,0,10,9,0,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54701⟩, True.intro⟩, True.intro⟩, step54702⟩, step54703⟩, True.intro⟩, True.intro⟩, step54704⟩, step54705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54706 : Forces 14 118 12 [1,3,0,0,9,10,0,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step54707 : Forces 14 118 12 [1,3,11,0,9,10,0,5,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step54708 : Forces 14 118 12 [1,3,0,11,9,10,0,5,7,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step54709 : Forces 14 118 12 [1,3,0,0,9,10,11,5,7,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step54710 : Forces 14 118 12 [1,3,0,0,9,10,0,5,7,11,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step54711 : Forces 14 118 12 [1,3,0,0,9,10,0,5,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step29619 : Forces 14 118 11 [1,3,0,0,9,10,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54707⟩, step54708⟩, True.intro⟩, True.intro⟩, step54709⟩, True.intro⟩, True.intro⟩, step54710⟩, step54711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54712 : Forces 14 118 12 [1,3,0,0,9,0,10,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step54713 : Forces 14 118 12 [1,3,11,0,9,0,10,5,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step137110 : Forces 14 118 14 [1,3,0,11,9,0,10,5,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137111 : Forces 14 118 14 [1,3,13,11,9,0,10,5,7,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x36d96a48a520528e4c83143188),(1,p 0x6d529491e318a),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step137112 : Forces 14 118 14 [1,3,0,11,9,13,10,5,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step137113 : Forces 14 118 14 [1,3,0,11,9,0,10,5,7,13,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step163255 : Forces 14 118 15 [1,3,0,11,9,0,10,5,7,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163256 : Forces 14 118 15 [1,3,14,11,9,0,10,5,7,0,13,6,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step181370 : Forces 14 118 17 [1,3,0,11,9,14,10,5,7,0,13,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181371 : Forces 14 118 17 [1,3,16,11,9,14,10,5,7,0,13,6,2] [] Required := by
  refine collision 1 3 10 12 19 ?_
  decide +kernel

theorem step181372 : Forces 14 118 17 [1,3,0,11,9,14,10,5,7,16,13,6,2] [] Required := by
  refine collision 5 8 9 11 29 ?_
  decide +kernel

theorem step174734 : Forces 14 118 16 [1,3,0,11,9,14,10,5,7,0,13,6,2] [] Required := by
  refine splitGap ?_ step181370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163257 : Forces 14 118 15 [1,3,0,11,9,14,10,5,7,0,13,6,2] [] Required := by
  refine advance 6 8 ?_ step174734
  decide +kernel

theorem step163258 : Forces 14 118 15 [1,3,0,11,9,0,10,5,7,14,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step137114 : Forces 14 118 14 [1,3,0,11,9,0,10,5,7,0,13,6,2] [] Required := by
  refine splitGap ?_ step163255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163256⟩, True.intro⟩, True.intro⟩, step163257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94653 : Forces 14 118 13 [1,3,0,11,9,0,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step137110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137111⟩, True.intro⟩, True.intro⟩, step137112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137113⟩, step137114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54714 : Forces 14 118 12 [1,3,0,11,9,0,10,5,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step94653
  decide +kernel

theorem step54715 : Forces 14 118 12 [1,3,0,0,9,11,10,5,7,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step54716 : Forces 14 118 12 [1,3,0,0,9,0,10,5,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a18b48b5a0992628d2c518828c2)] ?_
  decide +kernel

theorem step54717 : Forces 14 118 12 [1,3,0,0,9,0,10,5,7,0,11,6,2] [] Required := by
  refine priced 4998 [(222,p 0x1b35491aa40b51c992628f2c518828c2),(889,p 0x54a52478c628b1c318818c2),(111,p 0x294a0c630b1c318818c2),(778,p 0x2108)] ?_
  decide +kernel

theorem step29620 : Forces 14 118 11 [1,3,0,0,9,0,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54713⟩, step54714⟩, True.intro⟩, step54715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54716⟩, step54717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29621 : Forces 14 118 11 [1,3,0,0,9,0,0,5,7,10,0,6,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step54718 : Forces 14 118 12 [1,3,0,0,9,0,0,5,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step54719 : Forces 14 118 12 [1,3,11,0,9,0,0,5,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step137115 : Forces 14 118 14 [1,3,0,11,9,0,0,5,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step137116 : Forces 14 118 14 [1,3,13,11,9,0,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step163259 : Forces 14 118 15 [1,3,0,11,9,13,0,5,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163260 : Forces 14 118 15 [1,3,14,11,9,13,0,5,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174735 : Forces 14 118 16 [1,3,0,11,9,13,14,5,7,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174736 : Forces 14 118 16 [1,3,15,11,9,13,14,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174737 : Forces 14 118 16 [1,3,0,11,9,13,14,5,7,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step163261 : Forces 14 118 15 [1,3,0,11,9,13,14,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step174735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163262 : Forces 14 118 15 [1,3,0,11,9,13,0,5,7,14,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step137117 : Forces 14 118 14 [1,3,0,11,9,13,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step163259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163261⟩, True.intro⟩, True.intro⟩, step163262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137118 : Forces 14 118 14 [1,3,0,11,9,0,13,5,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step137119 : Forces 14 118 14 [1,3,0,11,9,0,0,5,7,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step94654 : Forces 14 118 13 [1,3,0,11,9,0,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step137115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137116⟩, True.intro⟩, True.intro⟩, step137117⟩, step137118⟩, True.intro⟩, True.intro⟩, step137119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54720 : Forces 14 118 12 [1,3,0,11,9,0,0,5,7,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step94654
  decide +kernel

theorem step137120 : Forces 14 118 14 [1,3,0,0,9,11,0,5,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step137121 : Forces 14 118 14 [1,3,13,0,9,11,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step163263 : Forces 14 118 15 [1,3,0,13,9,11,0,5,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163264 : Forces 14 118 15 [1,3,14,13,9,11,0,5,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174738 : Forces 14 118 16 [1,3,0,13,9,11,14,5,7,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174739 : Forces 14 118 16 [1,3,15,13,9,11,14,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174740 : Forces 14 118 16 [1,3,0,13,9,11,14,5,7,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step163265 : Forces 14 118 15 [1,3,0,13,9,11,14,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step174738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163266 : Forces 14 118 15 [1,3,0,13,9,11,0,5,7,14,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step137122 : Forces 14 118 14 [1,3,0,13,9,11,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step163263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163265⟩, True.intro⟩, True.intro⟩, step163266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137123 : Forces 14 118 14 [1,3,0,0,9,11,13,5,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step137124 : Forces 14 118 14 [1,3,0,0,9,11,0,5,7,13,10,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step94655 : Forces 14 118 13 [1,3,0,0,9,11,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step137120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137121⟩, step137122⟩, True.intro⟩, True.intro⟩, step137123⟩, True.intro⟩, True.intro⟩, step137124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54721 : Forces 14 118 12 [1,3,0,0,9,11,0,5,7,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step94655
  decide +kernel

theorem step54722 : Forces 14 118 12 [1,3,0,0,9,0,11,5,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step54723 : Forces 14 118 12 [1,3,0,0,9,0,0,5,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step29622 : Forces 14 118 11 [1,3,0,0,9,0,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step54718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54719⟩, step54720⟩, True.intro⟩, step54721⟩, step54722⟩, True.intro⟩, True.intro⟩, step54723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15929 : Forces 14 118 10 [1,3,0,0,9,0,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step29616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29617⟩, step29618⟩, True.intro⟩, step29619⟩, step29620⟩, True.intro⟩, True.intro⟩, step29621⟩, step29622⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
