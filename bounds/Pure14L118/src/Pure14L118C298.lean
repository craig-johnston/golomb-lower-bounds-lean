import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29469 : Forces 14 118 11 [1,3,0,7,0,0,0,5,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step29470 : Forces 14 118 11 [1,3,10,7,0,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(405,p 0x6cd5a8b96941544f18a40a51852882942),(541,p 0x6cd5a8a94941544f18a40a51852882942),(135,p 0xd9ab51529282689e3148),(405,p 0xd9ab51529282689a2948),(271,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step54280 : Forces 14 118 12 [1,3,0,7,10,0,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54281 : Forces 14 118 12 [1,3,11,7,10,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step94153 : Forces 14 118 13 [1,3,0,7,10,11,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94154 : Forces 14 118 13 [1,3,12,7,10,11,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94155 : Forces 14 118 13 [1,3,0,7,10,11,12,5,0,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step94156 : Forces 14 118 13 [1,3,0,7,10,11,0,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step94157 : Forces 14 118 13 [1,3,0,7,10,11,0,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step54282 : Forces 14 118 12 [1,3,0,7,10,11,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94155⟩, True.intro⟩, step94156⟩, True.intro⟩, step94157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94158 : Forces 14 118 13 [1,3,0,7,10,0,11,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94159 : Forces 14 118 13 [1,3,12,7,10,0,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step136736 : Forces 14 118 14 [1,3,0,7,10,12,11,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136737 : Forces 14 118 14 [1,3,13,7,10,12,11,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step136738 : Forces 14 118 14 [1,3,0,7,10,12,11,5,13,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step136739 : Forces 14 118 14 [1,3,0,7,10,12,11,5,0,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step94160 : Forces 14 118 13 [1,3,0,7,10,12,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136738⟩, True.intro⟩, step136739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94161 : Forces 14 118 13 [1,3,0,7,10,0,11,5,12,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step136740 : Forces 14 118 14 [1,3,0,7,10,0,11,5,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136741 : Forces 14 118 14 [1,3,13,7,10,0,11,5,0,9,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136742 : Forces 14 118 14 [1,3,0,7,10,13,11,5,0,9,12,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step136743 : Forces 14 118 14 [1,3,0,7,10,0,11,5,13,9,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94162 : Forces 14 118 13 [1,3,0,7,10,0,11,5,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step136740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136741⟩, True.intro⟩, True.intro⟩, step136742⟩, True.intro⟩, True.intro⟩, step136743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54283 : Forces 14 118 12 [1,3,0,7,10,0,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94159⟩, True.intro⟩, True.intro⟩, step94160⟩, True.intro⟩, True.intro⟩, step94161⟩, True.intro⟩, step94162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54284 : Forces 14 118 12 [1,3,0,7,10,0,0,5,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step54285 : Forces 14 118 12 [1,3,0,7,10,0,0,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step29471 : Forces 14 118 11 [1,3,0,7,10,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54281⟩, True.intro⟩, True.intro⟩, step54282⟩, step54283⟩, True.intro⟩, step54284⟩, True.intro⟩, step54285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54286 : Forces 14 118 12 [1,3,0,7,0,10,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54287 : Forces 14 118 12 [1,3,11,7,0,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad454a4a0990730f18a40a51852882942),(1429,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step94163 : Forces 14 118 13 [1,3,0,7,11,10,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94164 : Forces 14 118 13 [1,3,12,7,11,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step136744 : Forces 14 118 14 [1,3,0,7,11,10,12,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136745 : Forces 14 118 14 [1,3,13,7,11,10,12,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step136746 : Forces 14 118 14 [1,3,0,7,11,10,12,5,13,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step136747 : Forces 14 118 14 [1,3,0,7,11,10,12,5,0,9,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94165 : Forces 14 118 13 [1,3,0,7,11,10,12,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136746⟩, True.intro⟩, step136747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94166 : Forces 14 118 13 [1,3,0,7,11,10,0,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step94167 : Forces 14 118 13 [1,3,0,7,11,10,0,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54288 : Forces 14 118 12 [1,3,0,7,11,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94165⟩, True.intro⟩, step94166⟩, True.intro⟩, step94167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94168 : Forces 14 118 13 [1,3,0,7,0,10,11,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94169 : Forces 14 118 13 [1,3,12,7,0,10,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step136748 : Forces 14 118 14 [1,3,0,7,12,10,11,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136749 : Forces 14 118 14 [1,3,13,7,12,10,11,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step136750 : Forces 14 118 14 [1,3,0,7,12,10,11,5,13,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step136751 : Forces 14 118 14 [1,3,0,7,12,10,11,5,0,9,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94170 : Forces 14 118 13 [1,3,0,7,12,10,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136750⟩, True.intro⟩, step136751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94171 : Forces 14 118 13 [1,3,0,7,0,10,11,5,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step94172 : Forces 14 118 13 [1,3,0,7,0,10,11,5,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step54289 : Forces 14 118 12 [1,3,0,7,0,10,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94169⟩, True.intro⟩, step94170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94171⟩, True.intro⟩, step94172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54290 : Forces 14 118 12 [1,3,0,7,0,10,0,5,11,9,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41728e626414834618830c2),(1,p 0x366ad435691ab41528e626414834618830c2),(2,p 0xd9ab51320e61a314824418820c2),(1,p 0xd98b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step94173 : Forces 14 118 13 [1,3,0,7,0,10,0,5,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94174 : Forces 14 118 13 [1,3,12,7,0,10,0,5,0,9,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step94175 : Forces 14 118 13 [1,3,0,7,12,10,0,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94176 : Forces 14 118 13 [1,3,0,7,0,10,12,5,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step94177 : Forces 14 118 13 [1,3,0,7,0,10,0,5,12,9,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54291 : Forces 14 118 12 [1,3,0,7,0,10,0,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step94173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94174⟩, True.intro⟩, step94175⟩, True.intro⟩, step94176⟩, True.intro⟩, step94177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29472 : Forces 14 118 11 [1,3,0,7,0,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54287⟩, True.intro⟩, step54288⟩, True.intro⟩, step54289⟩, True.intro⟩, step54290⟩, True.intro⟩, step54291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54292 : Forces 14 118 12 [1,3,0,7,0,0,10,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54293 : Forces 14 118 12 [1,3,11,7,0,0,10,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step94178 : Forces 14 118 13 [1,3,0,7,11,0,10,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94179 : Forces 14 118 13 [1,3,12,7,11,0,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step136752 : Forces 14 118 14 [1,3,0,7,11,12,10,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136753 : Forces 14 118 14 [1,3,13,7,11,12,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step136754 : Forces 14 118 14 [1,3,0,7,11,12,10,5,13,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step136755 : Forces 14 118 14 [1,3,0,7,11,12,10,5,0,9,13,6,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step94180 : Forces 14 118 13 [1,3,0,7,11,12,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136754⟩, True.intro⟩, step136755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94181 : Forces 14 118 13 [1,3,0,7,11,0,10,5,12,9,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step94182 : Forces 14 118 13 [1,3,0,7,11,0,10,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54294 : Forces 14 118 12 [1,3,0,7,11,0,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94179⟩, True.intro⟩, True.intro⟩, step94180⟩, True.intro⟩, True.intro⟩, step94181⟩, True.intro⟩, step94182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94183 : Forces 14 118 13 [1,3,0,7,0,11,10,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94184 : Forces 14 118 13 [1,3,12,7,0,11,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step136756 : Forces 14 118 14 [1,3,0,7,12,11,10,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136757 : Forces 14 118 14 [1,3,13,7,12,11,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step136758 : Forces 14 118 14 [1,3,0,7,12,11,10,5,13,9,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad02c518828c2),(278,p 0x366ad42c518828c2)] ?_
  decide +kernel

theorem step136759 : Forces 14 118 14 [1,3,0,7,12,11,10,5,0,9,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94185 : Forces 14 118 13 [1,3,0,7,12,11,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136758⟩, True.intro⟩, step136759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94186 : Forces 14 118 13 [1,3,0,7,0,11,10,5,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step94187 : Forces 14 118 13 [1,3,0,7,0,11,10,5,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step54295 : Forces 14 118 12 [1,3,0,7,0,11,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94184⟩, True.intro⟩, step94185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94186⟩, True.intro⟩, step94187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54296 : Forces 14 118 12 [1,3,0,7,0,0,10,5,11,9,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step94188 : Forces 14 118 13 [1,3,0,7,0,0,10,5,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step94189 : Forces 14 118 13 [1,3,12,7,0,0,10,5,0,9,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step94190 : Forces 14 118 13 [1,3,0,7,12,0,10,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step136760 : Forces 14 118 14 [1,3,0,7,0,12,10,5,0,9,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136761 : Forces 14 118 14 [1,3,13,7,0,12,10,5,0,9,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136762 : Forces 14 118 14 [1,3,0,7,13,12,10,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step136763 : Forces 14 118 14 [1,3,0,7,0,12,10,5,13,9,11,6,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step94191 : Forces 14 118 13 [1,3,0,7,0,12,10,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step136760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136761⟩, True.intro⟩, step136762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94192 : Forces 14 118 13 [1,3,0,7,0,0,10,5,12,9,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54297 : Forces 14 118 12 [1,3,0,7,0,0,10,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step94188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94189⟩, True.intro⟩, step94190⟩, step94191⟩, True.intro⟩, True.intro⟩, step94192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29473 : Forces 14 118 11 [1,3,0,7,0,0,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54293⟩, True.intro⟩, step54294⟩, step54295⟩, True.intro⟩, True.intro⟩, step54296⟩, True.intro⟩, step54297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29474 : Forces 14 118 11 [1,3,0,7,0,0,0,5,10,9,0,6,2] [] Required := by
  refine priced 10002 [(313,p 0x6cd5a86ad235682aaa2414834618830c2),(156,p 0x6cd5a86ad235682aaa2414834518828c2),(312,p 0x6cd5a86ad22d682a9a231482c518828c2),(313,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step54298 : Forces 14 118 12 [1,3,0,7,0,0,0,5,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step54299 : Forces 14 118 12 [1,3,11,7,0,0,0,5,0,9,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step54300 : Forces 14 118 12 [1,3,0,7,11,0,0,5,0,9,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step94193 : Forces 14 118 13 [1,3,0,7,0,11,0,5,0,9,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94194 : Forces 14 118 13 [1,3,12,7,0,11,0,5,0,9,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step94195 : Forces 14 118 13 [1,3,0,7,12,11,0,5,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step94196 : Forces 14 118 13 [1,3,0,7,0,11,12,5,0,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step94197 : Forces 14 118 13 [1,3,0,7,0,11,0,5,12,9,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54301 : Forces 14 118 12 [1,3,0,7,0,11,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step94193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94194⟩, True.intro⟩, step94195⟩, True.intro⟩, step94196⟩, True.intro⟩, step94197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54302 : Forces 14 118 12 [1,3,0,7,0,0,11,5,0,9,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step54303 : Forces 14 118 12 [1,3,0,7,0,0,0,5,11,9,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step29475 : Forces 14 118 11 [1,3,0,7,0,0,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step54298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54299⟩, True.intro⟩, step54300⟩, step54301⟩, step54302⟩, True.intro⟩, step54303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15900 : Forces 14 118 10 [1,3,0,7,0,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step29469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29470⟩, True.intro⟩, step29471⟩, step29472⟩, step29473⟩, True.intro⟩, step29474⟩, True.intro⟩, step29475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29476 : Forces 14 118 11 [1,3,0,7,0,0,0,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step29477 : Forces 14 118 11 [1,3,10,7,0,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step29478 : Forces 14 118 11 [1,3,0,7,10,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step54304 : Forces 14 118 12 [1,3,0,7,0,10,0,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54305 : Forces 14 118 12 [1,3,11,7,0,10,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step94198 : Forces 14 118 13 [1,3,0,7,11,10,0,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94199 : Forces 14 118 13 [1,3,12,7,11,10,0,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step94200 : Forces 14 118 13 [1,3,0,7,11,10,12,5,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94201 : Forces 14 118 13 [1,3,0,7,11,10,0,5,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step94202 : Forces 14 118 13 [1,3,0,7,11,10,0,5,0,12,9,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step54306 : Forces 14 118 12 [1,3,0,7,11,10,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step94198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94200⟩, True.intro⟩, step94201⟩, step94202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94203 : Forces 14 118 13 [1,3,0,7,0,10,11,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94204 : Forces 14 118 13 [1,3,12,7,0,10,11,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136764 : Forces 14 118 14 [1,3,0,7,12,10,11,5,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step136765 : Forces 14 118 14 [1,3,13,7,12,10,11,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136766 : Forces 14 118 14 [1,3,0,7,12,10,11,5,13,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step136767 : Forces 14 118 14 [1,3,0,7,12,10,11,5,0,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step94205 : Forces 14 118 13 [1,3,0,7,12,10,11,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step136764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136766⟩, step136767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94206 : Forces 14 118 13 [1,3,0,7,0,10,11,5,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step94207 : Forces 14 118 13 [1,3,0,7,0,10,11,5,0,12,9,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step54307 : Forces 14 118 12 [1,3,0,7,0,10,11,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step94203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94204⟩, True.intro⟩, step94205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94206⟩, step94207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94208 : Forces 14 118 13 [1,3,0,7,0,10,0,5,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94209 : Forces 14 118 13 [1,3,12,7,0,10,0,5,11,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136768 : Forces 14 118 14 [1,3,0,7,12,10,0,5,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step136769 : Forces 14 118 14 [1,3,13,7,12,10,0,5,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136770 : Forces 14 118 14 [1,3,0,7,12,10,13,5,11,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step136771 : Forces 14 118 14 [1,3,0,7,12,10,0,5,11,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step94210 : Forces 14 118 13 [1,3,0,7,12,10,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step136768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136770⟩, True.intro⟩, True.intro⟩, step136771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94211 : Forces 14 118 13 [1,3,0,7,0,10,12,5,11,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94212 : Forces 14 118 13 [1,3,0,7,0,10,0,5,11,12,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54308 : Forces 14 118 12 [1,3,0,7,0,10,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step94208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94209⟩, True.intro⟩, step94210⟩, True.intro⟩, step94211⟩, True.intro⟩, True.intro⟩, step94212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94213 : Forces 14 118 13 [1,3,0,7,0,10,0,5,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94214 : Forces 14 118 13 [1,3,12,7,0,10,0,5,0,11,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136772 : Forces 14 118 14 [1,3,0,7,12,10,0,5,0,11,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step136773 : Forces 14 118 14 [1,3,13,7,12,10,0,5,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136774 : Forces 14 118 14 [1,3,0,7,12,10,13,5,0,11,9,6,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step136775 : Forces 14 118 14 [1,3,0,7,12,10,0,5,13,11,9,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step94215 : Forces 14 118 13 [1,3,0,7,12,10,0,5,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step136772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136774⟩, True.intro⟩, step136775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94216 : Forces 14 118 13 [1,3,0,7,0,10,12,5,0,11,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94217 : Forces 14 118 13 [1,3,0,7,0,10,0,5,12,11,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54309 : Forces 14 118 12 [1,3,0,7,0,10,0,5,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step94213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94214⟩, True.intro⟩, step94215⟩, True.intro⟩, step94216⟩, True.intro⟩, step94217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29479 : Forces 14 118 11 [1,3,0,7,0,10,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step54304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54305⟩, True.intro⟩, step54306⟩, True.intro⟩, step54307⟩, True.intro⟩, step54308⟩, step54309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29480 : Forces 14 118 11 [1,3,0,7,0,0,10,5,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step29481 : Forces 14 118 11 [1,3,0,7,0,0,0,5,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step54310 : Forces 14 118 12 [1,3,0,7,0,0,0,5,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step54311 : Forces 14 118 12 [1,3,11,7,0,0,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step94218 : Forces 14 118 13 [1,3,0,7,11,0,0,5,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step94219 : Forces 14 118 13 [1,3,12,7,11,0,0,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136776 : Forces 14 118 14 [1,3,0,7,11,12,0,5,0,10,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step136777 : Forces 14 118 14 [1,3,13,7,11,12,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136778 : Forces 14 118 14 [1,3,0,7,11,12,13,5,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step136779 : Forces 14 118 14 [1,3,0,7,11,12,0,5,13,10,9,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step94220 : Forces 14 118 13 [1,3,0,7,11,12,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step136776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136778⟩, True.intro⟩, step136779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94221 : Forces 14 118 13 [1,3,0,7,11,0,12,5,0,10,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94222 : Forces 14 118 13 [1,3,0,7,11,0,0,5,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54312 : Forces 14 118 12 [1,3,0,7,11,0,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step94218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94219⟩, True.intro⟩, True.intro⟩, step94220⟩, step94221⟩, True.intro⟩, step94222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94223 : Forces 14 118 13 [1,3,0,7,0,11,0,5,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94224 : Forces 14 118 13 [1,3,12,7,0,11,0,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step94225 : Forces 14 118 13 [1,3,0,7,12,11,0,5,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step94226 : Forces 14 118 13 [1,3,0,7,0,11,12,5,0,10,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94227 : Forces 14 118 13 [1,3,0,7,0,11,0,5,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54313 : Forces 14 118 12 [1,3,0,7,0,11,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step94223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94224⟩, True.intro⟩, step94225⟩, True.intro⟩, step94226⟩, True.intro⟩, step94227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94228 : Forces 14 118 13 [1,3,0,7,0,0,11,5,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step94229 : Forces 14 118 13 [1,3,12,7,0,0,11,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step94230 : Forces 14 118 13 [1,3,0,7,12,0,11,5,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step94231 : Forces 14 118 13 [1,3,0,7,0,12,11,5,0,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step94232 : Forces 14 118 13 [1,3,0,7,0,0,11,5,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54314 : Forces 14 118 12 [1,3,0,7,0,0,11,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step94228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94229⟩, True.intro⟩, step94230⟩, step94231⟩, True.intro⟩, True.intro⟩, step94232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54315 : Forces 14 118 12 [1,3,0,7,0,0,0,5,11,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step29482 : Forces 14 118 11 [1,3,0,7,0,0,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step54310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54311⟩, True.intro⟩, step54312⟩, step54313⟩, step54314⟩, True.intro⟩, step54315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15901 : Forces 14 118 10 [1,3,0,7,0,0,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step29476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29477⟩, True.intro⟩, step29478⟩, step29479⟩, step29480⟩, True.intro⟩, step29481⟩, step29482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15902 : Forces 14 118 10 [1,3,0,0,7,0,0,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step29483 : Forces 14 118 11 [1,3,9,0,7,0,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step29484 : Forces 14 118 11 [1,3,9,10,7,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step54316 : Forces 14 118 12 [1,3,9,0,7,10,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step54317 : Forces 14 118 12 [1,3,9,11,7,10,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step54318 : Forces 14 118 12 [1,3,9,0,7,10,11,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1b6d5292814938949868a41852082902),(1364,p 0x6d54c94a02108),(454,p 0x5d54c94a02108)] ?_
  decide +kernel

theorem step54319 : Forces 14 118 12 [1,3,9,0,7,10,0,5,11,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step163096 : Forces 14 118 15 [1,3,9,0,7,10,0,5,0,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step163097 : Forces 14 118 15 [1,3,9,14,7,10,0,5,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step163098 : Forces 14 118 15 [1,3,9,0,7,10,14,5,0,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8a94940949c68a41852082902),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step174629 : Forces 14 118 16 [1,3,9,0,7,10,0,5,14,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174630 : Forces 14 118 16 [1,3,9,15,7,10,0,5,14,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step174631 : Forces 14 118 16 [1,3,9,0,7,10,15,5,14,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step181323 : Forces 14 118 17 [1,3,9,0,7,10,0,5,14,11,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step181324 : Forces 14 118 17 [1,3,9,16,7,10,0,5,14,11,15,6,2] [] Required := by
  refine collision 3 5 10 13 23 ?_
  decide +kernel

theorem step181325 : Forces 14 118 17 [1,3,9,0,7,10,16,5,14,11,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step174632 : Forces 14 118 16 [1,3,9,0,7,10,0,5,14,11,15,6,2] [] Required := by
  refine splitGap ?_ step181323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181324⟩, True.intro⟩, True.intro⟩, step181325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163099 : Forces 14 118 15 [1,3,9,0,7,10,0,5,14,11,0,6,2] [] Required := by
  refine splitGap ?_ step174629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174630⟩, True.intro⟩, True.intro⟩, step174631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174633 : Forces 14 118 16 [1,3,9,0,7,10,0,5,0,11,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174634 : Forces 14 118 16 [1,3,9,15,7,10,0,5,0,11,14,6,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step174635 : Forces 14 118 16 [1,3,9,0,7,10,15,5,0,11,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step174636 : Forces 14 118 16 [1,3,9,0,7,10,0,5,15,11,14,6,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step163100 : Forces 14 118 15 [1,3,9,0,7,10,0,5,0,11,14,6,2] [] Required := by
  refine splitGap ?_ step174633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174634⟩, True.intro⟩, True.intro⟩, step174635⟩, True.intro⟩, step174636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136780 : Forces 14 118 14 [1,3,9,0,7,10,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step163096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163097⟩, True.intro⟩, True.intro⟩, step163098⟩, True.intro⟩, step163099⟩, True.intro⟩, step163100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94233 : Forces 14 118 13 [1,3,9,0,7,10,0,5,0,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step136780
  decide +kernel

theorem step54320 : Forces 14 118 12 [1,3,9,0,7,10,0,5,0,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step94233
  decide +kernel

theorem step54321 : Forces 14 118 12 [1,3,9,0,7,10,0,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step29485 : Forces 14 118 11 [1,3,9,0,7,10,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54317⟩, True.intro⟩, True.intro⟩, step54318⟩, True.intro⟩, step54319⟩, step54320⟩, step54321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29486 : Forces 14 118 11 [1,3,9,0,7,0,10,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(541,p 0x6db5ca4a0524e44831468a41852082902),(540,p 0x6db54a4a04a4e44831468a41852082902),(270,p 0xdaa99294063182108),(2163,p 0x175494a4318c)] ?_
  decide +kernel

theorem step29487 : Forces 14 118 11 [1,3,9,0,7,0,0,5,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step54322 : Forces 14 118 12 [1,3,9,0,7,0,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step54323 : Forces 14 118 12 [1,3,9,11,7,0,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step163101 : Forces 14 118 15 [1,3,9,0,7,11,0,5,0,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step163102 : Forces 14 118 15 [1,3,9,14,7,11,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step174637 : Forces 14 118 16 [1,3,9,0,7,11,14,5,0,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174638 : Forces 14 118 16 [1,3,9,15,7,11,14,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step174639 : Forces 14 118 16 [1,3,9,0,7,11,14,5,15,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step174640 : Forces 14 118 16 [1,3,9,0,7,11,14,5,0,10,15,6,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step163103 : Forces 14 118 15 [1,3,9,0,7,11,14,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step174637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174639⟩, True.intro⟩, step174640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174641 : Forces 14 118 16 [1,3,9,0,7,11,0,5,14,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174642 : Forces 14 118 16 [1,3,9,15,7,11,0,5,14,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step181326 : Forces 14 118 17 [1,3,9,0,7,11,15,5,14,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181327 : Forces 14 118 17 [1,3,9,16,7,11,15,5,14,10,0,6,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step181328 : Forces 14 118 17 [1,3,9,0,7,11,15,5,14,10,16,6,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step174643 : Forces 14 118 16 [1,3,9,0,7,11,15,5,14,10,0,6,2] [] Required := by
  refine splitGap ?_ step181326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181329 : Forces 14 118 17 [1,3,9,0,7,11,0,5,14,10,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step181330 : Forces 14 118 17 [1,3,9,16,7,11,0,5,14,10,15,6,2] [] Required := by
  refine collision 3 5 10 13 23 ?_
  decide +kernel

theorem step181331 : Forces 14 118 17 [1,3,9,0,7,11,16,5,14,10,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step174644 : Forces 14 118 16 [1,3,9,0,7,11,0,5,14,10,15,6,2] [] Required := by
  refine splitGap ?_ step181329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181330⟩, True.intro⟩, True.intro⟩, step181331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163104 : Forces 14 118 15 [1,3,9,0,7,11,0,5,14,10,0,6,2] [] Required := by
  refine splitGap ?_ step174641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174642⟩, True.intro⟩, True.intro⟩, step174643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174645 : Forces 14 118 16 [1,3,9,0,7,11,0,5,0,10,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174646 : Forces 14 118 16 [1,3,9,15,7,11,0,5,0,10,14,6,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step174647 : Forces 14 118 16 [1,3,9,0,7,11,15,5,0,10,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step174648 : Forces 14 118 16 [1,3,9,0,7,11,0,5,15,10,14,6,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step163105 : Forces 14 118 15 [1,3,9,0,7,11,0,5,0,10,14,6,2] [] Required := by
  refine splitGap ?_ step174645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174646⟩, True.intro⟩, True.intro⟩, step174647⟩, True.intro⟩, step174648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136781 : Forces 14 118 14 [1,3,9,0,7,11,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step163101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163102⟩, True.intro⟩, True.intro⟩, step163103⟩, True.intro⟩, step163104⟩, True.intro⟩, step163105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94234 : Forces 14 118 13 [1,3,9,0,7,11,0,5,0,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step136781
  decide +kernel

theorem step54324 : Forces 14 118 12 [1,3,9,0,7,11,0,5,0,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step94234
  decide +kernel

theorem step54325 : Forces 14 118 12 [1,3,9,0,7,0,11,5,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step54326 : Forces 14 118 12 [1,3,9,0,7,0,0,5,11,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad63c63182108)] ?_
  decide +kernel

theorem step54327 : Forces 14 118 12 [1,3,9,0,7,0,0,5,0,10,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step29488 : Forces 14 118 11 [1,3,9,0,7,0,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54323⟩, True.intro⟩, step54324⟩, step54325⟩, True.intro⟩, step54326⟩, True.intro⟩, step54327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29489 : Forces 14 118 11 [1,3,9,0,7,0,0,5,0,0,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0x36b94941344731468a41852082902),(834,p 0x2e99294113c63142108),(833,p 0x2a99294113463142108),(833,p 0xaa64a503c63182108)] ?_
  decide +kernel

theorem step15903 : Forces 14 118 10 [1,3,9,0,7,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29484⟩, True.intro⟩, step29485⟩, step29486⟩, True.intro⟩, step29487⟩, step29488⟩, step29489⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
