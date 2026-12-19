import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31707 : Forces 14 118 11 [1,3,0,6,0,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step31708 : Forces 14 118 11 [1,3,10,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step58452 : Forces 14 118 12 [1,3,0,6,10,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step58453 : Forces 14 118 12 [1,3,11,6,10,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100196 : Forces 14 118 13 [1,3,0,6,10,11,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100197 : Forces 14 118 13 [1,3,12,6,10,11,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100198 : Forces 14 118 13 [1,3,0,6,10,11,12,9,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step100199 : Forces 14 118 13 [1,3,0,6,10,11,0,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step100200 : Forces 14 118 13 [1,3,0,6,10,11,0,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step58454 : Forces 14 118 12 [1,3,0,6,10,11,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100198⟩, True.intro⟩, step100199⟩, step100200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100201 : Forces 14 118 13 [1,3,0,6,10,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100202 : Forces 14 118 13 [1,3,12,6,10,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165378 : Forces 14 118 15 [1,3,0,6,10,12,11,9,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165379 : Forces 14 118 15 [1,3,14,6,10,12,11,9,0,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step165380 : Forces 14 118 15 [1,3,0,6,10,12,11,9,14,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step165381 : Forces 14 118 15 [1,3,0,6,10,12,11,9,0,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step140901 : Forces 14 118 14 [1,3,0,6,10,12,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165380⟩, step165381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100203 : Forces 14 118 13 [1,3,0,6,10,12,11,9,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140901
  decide +kernel

theorem step165382 : Forces 14 118 15 [1,3,0,6,10,0,11,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165383 : Forces 14 118 15 [1,3,14,6,10,0,11,9,12,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step185421 : Forces 14 118 18 [1,3,0,6,10,14,11,9,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185422 : Forces 14 118 18 [1,3,17,6,10,14,11,9,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185423 : Forces 14 118 18 [1,3,0,6,10,14,11,9,12,17,8,5,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step182034 : Forces 14 118 17 [1,3,0,6,10,14,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step185421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175888 : Forces 14 118 16 [1,3,0,6,10,14,11,9,12,0,8,5,2] [] Required := by
  refine advance 3 5 ?_ step182034
  decide +kernel

theorem step165384 : Forces 14 118 15 [1,3,0,6,10,14,11,9,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175888
  decide +kernel

theorem step165385 : Forces 14 118 15 [1,3,0,6,10,0,11,9,12,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140902 : Forces 14 118 14 [1,3,0,6,10,0,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165383⟩, True.intro⟩, True.intro⟩, step165384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100204 : Forces 14 118 13 [1,3,0,6,10,0,11,9,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140902
  decide +kernel

theorem step100205 : Forces 14 118 13 [1,3,0,6,10,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step58455 : Forces 14 118 12 [1,3,0,6,10,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100202⟩, True.intro⟩, True.intro⟩, step100203⟩, True.intro⟩, True.intro⟩, step100204⟩, step100205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100206 : Forces 14 118 13 [1,3,0,6,10,0,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step100207 : Forces 14 118 13 [1,3,12,6,10,0,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165386 : Forces 14 118 15 [1,3,0,6,10,12,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165387 : Forces 14 118 15 [1,3,14,6,10,12,0,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step185424 : Forces 14 118 18 [1,3,0,6,10,12,14,9,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185425 : Forces 14 118 18 [1,3,17,6,10,12,14,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185426 : Forces 14 118 18 [1,3,0,6,10,12,14,9,11,17,8,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step182035 : Forces 14 118 17 [1,3,0,6,10,12,14,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step185424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175889 : Forces 14 118 16 [1,3,0,6,10,12,14,9,11,0,8,5,2] [] Required := by
  refine advance 3 5 ?_ step182035
  decide +kernel

theorem step165388 : Forces 14 118 15 [1,3,0,6,10,12,14,9,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175889
  decide +kernel

theorem step165389 : Forces 14 118 15 [1,3,0,6,10,12,0,9,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step140903 : Forces 14 118 14 [1,3,0,6,10,12,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165388⟩, True.intro⟩, True.intro⟩, step165389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100208 : Forces 14 118 13 [1,3,0,6,10,12,0,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140903
  decide +kernel

theorem step165390 : Forces 14 118 15 [1,3,0,6,10,0,12,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165391 : Forces 14 118 15 [1,3,14,6,10,0,12,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step185427 : Forces 14 118 18 [1,3,0,6,10,14,12,9,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185428 : Forces 14 118 18 [1,3,17,6,10,14,12,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185429 : Forces 14 118 18 [1,3,0,6,10,14,12,9,11,17,8,5,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step182036 : Forces 14 118 17 [1,3,0,6,10,14,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step185427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175890 : Forces 14 118 16 [1,3,0,6,10,14,12,9,11,0,8,5,2] [] Required := by
  refine advance 3 5 ?_ step182036
  decide +kernel

theorem step165392 : Forces 14 118 15 [1,3,0,6,10,14,12,9,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175890
  decide +kernel

theorem step165393 : Forces 14 118 15 [1,3,0,6,10,0,12,9,11,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140904 : Forces 14 118 14 [1,3,0,6,10,0,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165391⟩, True.intro⟩, True.intro⟩, step165392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100209 : Forces 14 118 13 [1,3,0,6,10,0,12,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140904
  decide +kernel

theorem step100210 : Forces 14 118 13 [1,3,0,6,10,0,0,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step58456 : Forces 14 118 12 [1,3,0,6,10,0,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step100206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100207⟩, True.intro⟩, True.intro⟩, step100208⟩, step100209⟩, True.intro⟩, True.intro⟩, step100210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58457 : Forces 14 118 12 [1,3,0,6,10,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31709 : Forces 14 118 11 [1,3,0,6,10,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step58452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58453⟩, True.intro⟩, True.intro⟩, step58454⟩, step58455⟩, True.intro⟩, step58456⟩, step58457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58458 : Forces 14 118 12 [1,3,0,6,0,10,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step58459 : Forces 14 118 12 [1,3,11,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100211 : Forces 14 118 13 [1,3,0,6,11,10,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100212 : Forces 14 118 13 [1,3,12,6,11,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100213 : Forces 14 118 13 [1,3,0,6,11,10,12,9,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step100214 : Forces 14 118 13 [1,3,0,6,11,10,0,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step100215 : Forces 14 118 13 [1,3,0,6,11,10,0,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step58460 : Forces 14 118 12 [1,3,0,6,11,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100213⟩, True.intro⟩, step100214⟩, step100215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100216 : Forces 14 118 13 [1,3,0,6,0,10,11,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100217 : Forces 14 118 13 [1,3,12,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165394 : Forces 14 118 15 [1,3,0,6,12,10,11,9,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165395 : Forces 14 118 15 [1,3,14,6,12,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step182037 : Forces 14 118 17 [1,3,0,6,12,10,11,9,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182038 : Forces 14 118 17 [1,3,16,6,12,10,11,9,14,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step182039 : Forces 14 118 17 [1,3,0,6,12,10,11,9,14,16,8,5,2] [] Required := by
  refine collision 5 8 8 10 30 ?_
  decide +kernel

theorem step175891 : Forces 14 118 16 [1,3,0,6,12,10,11,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165396 : Forces 14 118 15 [1,3,0,6,12,10,11,9,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175891
  decide +kernel

theorem step165397 : Forces 14 118 15 [1,3,0,6,12,10,11,9,0,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step140905 : Forces 14 118 14 [1,3,0,6,12,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165396⟩, step165397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100218 : Forces 14 118 13 [1,3,0,6,12,10,11,9,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140905
  decide +kernel

theorem step100219 : Forces 14 118 13 [1,3,0,6,0,10,11,9,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100220 : Forces 14 118 13 [1,3,0,6,0,10,11,9,0,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step58461 : Forces 14 118 12 [1,3,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100217⟩, True.intro⟩, step100218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100219⟩, step100220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100221 : Forces 14 118 13 [1,3,0,6,0,10,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step100222 : Forces 14 118 13 [1,3,12,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165398 : Forces 14 118 15 [1,3,0,6,12,10,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165399 : Forces 14 118 15 [1,3,14,6,12,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step182040 : Forces 14 118 17 [1,3,0,6,12,10,14,9,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182041 : Forces 14 118 17 [1,3,16,6,12,10,14,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182042 : Forces 14 118 17 [1,3,0,6,12,10,14,9,11,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step175892 : Forces 14 118 16 [1,3,0,6,12,10,14,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165400 : Forces 14 118 15 [1,3,0,6,12,10,14,9,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175892
  decide +kernel

theorem step165401 : Forces 14 118 15 [1,3,0,6,12,10,0,9,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step140906 : Forces 14 118 14 [1,3,0,6,12,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165400⟩, True.intro⟩, True.intro⟩, step165401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100223 : Forces 14 118 13 [1,3,0,6,12,10,0,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140906
  decide +kernel

theorem step165402 : Forces 14 118 15 [1,3,0,6,0,10,12,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165403 : Forces 14 118 15 [1,3,14,6,0,10,12,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step165404 : Forces 14 118 15 [1,3,0,6,14,10,12,9,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165405 : Forces 14 118 15 [1,3,0,6,0,10,12,9,11,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step140907 : Forces 14 118 14 [1,3,0,6,0,10,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165403⟩, True.intro⟩, step165404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100224 : Forces 14 118 13 [1,3,0,6,0,10,12,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140907
  decide +kernel

theorem step100225 : Forces 14 118 13 [1,3,0,6,0,10,0,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step58462 : Forces 14 118 12 [1,3,0,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step100221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100222⟩, True.intro⟩, step100223⟩, True.intro⟩, step100224⟩, True.intro⟩, True.intro⟩, step100225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58463 : Forces 14 118 12 [1,3,0,6,0,10,0,9,0,11,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0xb94941320e61e314824418820c2),(834,p 0xa9294111ce61a314824418820c2),(2500,p 0x12948739c294a)] ?_
  decide +kernel

theorem step31710 : Forces 14 118 11 [1,3,0,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step58458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58459⟩, True.intro⟩, step58460⟩, True.intro⟩, step58461⟩, True.intro⟩, step58462⟩, step58463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58464 : Forces 14 118 12 [1,3,0,6,0,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step58465 : Forces 14 118 12 [1,3,11,6,0,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100226 : Forces 14 118 13 [1,3,0,6,11,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100227 : Forces 14 118 13 [1,3,12,6,11,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165406 : Forces 14 118 15 [1,3,0,6,11,12,10,9,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165407 : Forces 14 118 15 [1,3,14,6,11,12,10,9,0,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step165408 : Forces 14 118 15 [1,3,0,6,11,12,10,9,14,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step165409 : Forces 14 118 15 [1,3,0,6,11,12,10,9,0,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140908 : Forces 14 118 14 [1,3,0,6,11,12,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165408⟩, step165409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100228 : Forces 14 118 13 [1,3,0,6,11,12,10,9,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140908
  decide +kernel

theorem step165410 : Forces 14 118 15 [1,3,0,6,11,0,10,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165411 : Forces 14 118 15 [1,3,14,6,11,0,10,9,12,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165412 : Forces 14 118 15 [1,3,0,6,11,14,10,9,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step182043 : Forces 14 118 17 [1,3,0,6,11,0,10,9,12,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step182044 : Forces 14 118 17 [1,3,16,6,11,0,10,9,12,14,8,5,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step182045 : Forces 14 118 17 [1,3,0,6,11,16,10,9,12,14,8,5,2] [] Required := by
  refine collision 4 6 9 12 27 ?_
  decide +kernel

theorem step175893 : Forces 14 118 16 [1,3,0,6,11,0,10,9,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step182043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182044⟩, True.intro⟩, True.intro⟩, step182045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165413 : Forces 14 118 15 [1,3,0,6,11,0,10,9,12,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175893
  decide +kernel

theorem step140909 : Forces 14 118 14 [1,3,0,6,11,0,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165411⟩, True.intro⟩, True.intro⟩, step165412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100229 : Forces 14 118 13 [1,3,0,6,11,0,10,9,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140909
  decide +kernel

theorem step165414 : Forces 14 118 15 [1,3,0,6,11,0,10,9,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step165415 : Forces 14 118 15 [1,3,14,6,11,0,10,9,0,12,8,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step165416 : Forces 14 118 15 [1,3,0,6,11,14,10,9,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 12 25 ?_
  decide +kernel

theorem step165417 : Forces 14 118 15 [1,3,0,6,11,0,10,9,14,12,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140910 : Forces 14 118 14 [1,3,0,6,11,0,10,9,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step165414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165415⟩, True.intro⟩, True.intro⟩, step165416⟩, True.intro⟩, True.intro⟩, step165417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100230 : Forces 14 118 13 [1,3,0,6,11,0,10,9,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140910
  decide +kernel

theorem step58466 : Forces 14 118 12 [1,3,0,6,11,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100227⟩, True.intro⟩, True.intro⟩, step100228⟩, True.intro⟩, True.intro⟩, step100229⟩, step100230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100231 : Forces 14 118 13 [1,3,0,6,0,11,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100232 : Forces 14 118 13 [1,3,12,6,0,11,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165418 : Forces 14 118 15 [1,3,0,6,12,11,10,9,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165419 : Forces 14 118 15 [1,3,14,6,12,11,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step165420 : Forces 14 118 15 [1,3,0,6,12,11,10,9,14,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step165421 : Forces 14 118 15 [1,3,0,6,12,11,10,9,0,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140911 : Forces 14 118 14 [1,3,0,6,12,11,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165420⟩, step165421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100233 : Forces 14 118 13 [1,3,0,6,12,11,10,9,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140911
  decide +kernel

theorem step100234 : Forces 14 118 13 [1,3,0,6,0,11,10,9,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100235 : Forces 14 118 13 [1,3,0,6,0,11,10,9,0,12,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a5025271a314824418820c2),(3333,p 0x94a4294a)] ?_
  decide +kernel

theorem step58467 : Forces 14 118 12 [1,3,0,6,0,11,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100232⟩, True.intro⟩, step100233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100234⟩, step100235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100236 : Forces 14 118 13 [1,3,0,6,0,0,10,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step100237 : Forces 14 118 13 [1,3,12,6,0,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165422 : Forces 14 118 15 [1,3,0,6,12,0,10,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165423 : Forces 14 118 15 [1,3,14,6,12,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step182046 : Forces 14 118 17 [1,3,0,6,12,14,10,9,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182047 : Forces 14 118 17 [1,3,16,6,12,14,10,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182048 : Forces 14 118 17 [1,3,0,6,12,14,10,9,11,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step175894 : Forces 14 118 16 [1,3,0,6,12,14,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165424 : Forces 14 118 15 [1,3,0,6,12,14,10,9,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175894
  decide +kernel

theorem step165425 : Forces 14 118 15 [1,3,0,6,12,0,10,9,11,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step140912 : Forces 14 118 14 [1,3,0,6,12,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165423⟩, True.intro⟩, True.intro⟩, step165424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100238 : Forces 14 118 13 [1,3,0,6,12,0,10,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140912
  decide +kernel

theorem step165426 : Forces 14 118 15 [1,3,0,6,0,12,10,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165427 : Forces 14 118 15 [1,3,14,6,0,12,10,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step165428 : Forces 14 118 15 [1,3,0,6,14,12,10,9,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165429 : Forces 14 118 15 [1,3,0,6,0,12,10,9,11,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step140913 : Forces 14 118 14 [1,3,0,6,0,12,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165427⟩, True.intro⟩, step165428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100239 : Forces 14 118 13 [1,3,0,6,0,12,10,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140913
  decide +kernel

theorem step100240 : Forces 14 118 13 [1,3,0,6,0,0,10,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step58468 : Forces 14 118 12 [1,3,0,6,0,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step100236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100237⟩, True.intro⟩, step100238⟩, step100239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58469 : Forces 14 118 12 [1,3,0,6,0,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step31711 : Forces 14 118 11 [1,3,0,6,0,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step58464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58465⟩, True.intro⟩, step58466⟩, step58467⟩, True.intro⟩, True.intro⟩, step58468⟩, step58469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58470 : Forces 14 118 12 [1,3,0,6,0,0,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step58471 : Forces 14 118 12 [1,3,11,6,0,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100241 : Forces 14 118 13 [1,3,0,6,11,0,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step100242 : Forces 14 118 13 [1,3,12,6,11,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165430 : Forces 14 118 15 [1,3,0,6,11,12,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165431 : Forces 14 118 15 [1,3,14,6,11,12,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step165432 : Forces 14 118 15 [1,3,0,6,11,12,14,9,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step165433 : Forces 14 118 15 [1,3,0,6,11,12,0,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140914 : Forces 14 118 14 [1,3,0,6,11,12,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165432⟩, True.intro⟩, True.intro⟩, step165433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100243 : Forces 14 118 13 [1,3,0,6,11,12,0,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140914
  decide +kernel

theorem step165434 : Forces 14 118 15 [1,3,0,6,11,0,12,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165435 : Forces 14 118 15 [1,3,14,6,11,0,12,9,10,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165436 : Forces 14 118 15 [1,3,0,6,11,14,12,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165437 : Forces 14 118 15 [1,3,0,6,11,0,12,9,10,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140915 : Forces 14 118 14 [1,3,0,6,11,0,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165435⟩, True.intro⟩, True.intro⟩, step165436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100244 : Forces 14 118 13 [1,3,0,6,11,0,12,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140915
  decide +kernel

theorem step100245 : Forces 14 118 13 [1,3,0,6,11,0,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step58472 : Forces 14 118 12 [1,3,0,6,11,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step100241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100242⟩, True.intro⟩, True.intro⟩, step100243⟩, step100244⟩, True.intro⟩, True.intro⟩, step100245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100246 : Forces 14 118 13 [1,3,0,6,0,11,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step100247 : Forces 14 118 13 [1,3,12,6,0,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165438 : Forces 14 118 15 [1,3,0,6,12,11,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165439 : Forces 14 118 15 [1,3,14,6,12,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step165440 : Forces 14 118 15 [1,3,0,6,12,11,14,9,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step165441 : Forces 14 118 15 [1,3,0,6,12,11,0,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140916 : Forces 14 118 14 [1,3,0,6,12,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165440⟩, True.intro⟩, True.intro⟩, step165441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100248 : Forces 14 118 13 [1,3,0,6,12,11,0,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140916
  decide +kernel

theorem step165442 : Forces 14 118 15 [1,3,0,6,0,11,12,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165443 : Forces 14 118 15 [1,3,14,6,0,11,12,9,10,0,8,5,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step165444 : Forces 14 118 15 [1,3,0,6,14,11,12,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165445 : Forces 14 118 15 [1,3,0,6,0,11,12,9,10,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step140917 : Forces 14 118 14 [1,3,0,6,0,11,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165443⟩, True.intro⟩, step165444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100249 : Forces 14 118 13 [1,3,0,6,0,11,12,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140917
  decide +kernel

theorem step100250 : Forces 14 118 13 [1,3,0,6,0,11,0,9,10,12,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58473 : Forces 14 118 12 [1,3,0,6,0,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step100246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100247⟩, True.intro⟩, step100248⟩, True.intro⟩, step100249⟩, True.intro⟩, True.intro⟩, step100250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100251 : Forces 14 118 13 [1,3,0,6,0,0,11,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step100252 : Forces 14 118 13 [1,3,12,6,0,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165446 : Forces 14 118 15 [1,3,0,6,12,0,11,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165447 : Forces 14 118 15 [1,3,14,6,12,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step182049 : Forces 14 118 17 [1,3,0,6,12,14,11,9,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182050 : Forces 14 118 17 [1,3,16,6,12,14,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182051 : Forces 14 118 17 [1,3,0,6,12,14,11,9,10,16,8,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step175895 : Forces 14 118 16 [1,3,0,6,12,14,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165448 : Forces 14 118 15 [1,3,0,6,12,14,11,9,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175895
  decide +kernel

theorem step165449 : Forces 14 118 15 [1,3,0,6,12,0,11,9,10,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140918 : Forces 14 118 14 [1,3,0,6,12,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165447⟩, True.intro⟩, True.intro⟩, step165448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100253 : Forces 14 118 13 [1,3,0,6,12,0,11,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140918
  decide +kernel

theorem step165450 : Forces 14 118 15 [1,3,0,6,0,12,11,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165451 : Forces 14 118 15 [1,3,14,6,0,12,11,9,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step165452 : Forces 14 118 15 [1,3,0,6,14,12,11,9,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step165453 : Forces 14 118 15 [1,3,0,6,0,12,11,9,10,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step140919 : Forces 14 118 14 [1,3,0,6,0,12,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165451⟩, True.intro⟩, step165452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100254 : Forces 14 118 13 [1,3,0,6,0,12,11,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140919
  decide +kernel

theorem step100255 : Forces 14 118 13 [1,3,0,6,0,0,11,9,10,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step58474 : Forces 14 118 12 [1,3,0,6,0,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step100251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100252⟩, True.intro⟩, step100253⟩, step100254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58475 : Forces 14 118 12 [1,3,0,6,0,0,0,9,10,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31712 : Forces 14 118 11 [1,3,0,6,0,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step58470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58471⟩, True.intro⟩, step58472⟩, step58473⟩, step58474⟩, True.intro⟩, True.intro⟩, step58475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31713 : Forces 14 118 11 [1,3,0,6,0,0,0,9,0,10,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1525282279a294824418820c2),(5000,p 0x94a479a294a)] ?_
  decide +kernel

theorem step17309 : Forces 14 118 10 [1,3,0,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step31707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31708⟩, True.intro⟩, step31709⟩, step31710⟩, step31711⟩, True.intro⟩, step31712⟩, step31713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
