import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5698 : Forces 15 137 11 [1,3,0,9,0,0,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a9a2394834518828c2),(2,p 0x1d5d729282689e314824418820c2),(2,p 0x5d55494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step5699 : Forces 15 137 11 [1,3,10,9,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step13032 : Forces 15 137 12 [1,3,0,9,10,0,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac9694154c8314398834518828c2),(2,p 0xeaeb949413447314318824418820c2),(2,p 0x5d55494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step13033 : Forces 15 137 12 [1,3,11,9,10,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23460 : Forces 15 137 13 [1,3,0,9,10,11,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d64b4a0a92730839439c834518828c2),(2,p 0x3abae52504c839839ca24418820c2),(2,p 0x1755525282239cc1c318818c2)] ?_
  decide +kernel

theorem step23461 : Forces 15 137 13 [1,3,12,9,10,11,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23462 : Forces 15 137 13 [1,3,0,9,10,11,12,6,0,0,0,8,5,2] [] Required := by
  refine priced 10004 [(164,p 0x1d75d2d2814938a4984a4a34618830c2),(328,p 0xebac96940a49c4a4c34518828c2),(164,p 0xebab94940a49c4a4c2c518828c2),(109,p 0xeb2b94940a49c4a4c2c518828c2),(55,p 0xeb2b94940a49c4a4c24418820c2),(328,p 0x75754a4a04a4e24418820c2),(163,p 0x2a4a52)] ?_
  decide +kernel

theorem step36730 : Forces 15 137 15 [1,3,0,9,10,11,0,6,12,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36731 : Forces 15 137 15 [1,3,14,9,10,11,0,6,12,0,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step36732 : Forces 15 137 15 [1,3,0,9,10,11,14,6,12,0,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ae98a48b520528e34518828c2),(1,p 0x1d5ca524529024418820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step41198 : Forces 15 137 17 [1,3,0,9,10,11,0,6,12,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41199 : Forces 15 137 17 [1,3,16,9,10,11,0,6,12,14,0,8,5,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step41200 : Forces 15 137 17 [1,3,0,9,10,11,16,6,12,14,0,8,5,2] [] Required := by
  refine priced 9997 [(278,p 0xe9cb50e5a462d034618830c2),(555,p 0xe9cb50c5a45ad034618830c2)] ?_
  decide +kernel

theorem step41201 : Forces 15 137 17 [1,3,0,9,10,11,0,6,12,14,16,8,5,2] [] Required := by
  refine collision 3 6 9 11 30 ?_
  decide +kernel

theorem step39497 : Forces 15 137 16 [1,3,0,9,10,11,0,6,12,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36733 : Forces 15 137 15 [1,3,0,9,10,11,0,6,12,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39497
  decide +kernel

theorem step36734 : Forces 15 137 15 [1,3,0,9,10,11,0,6,12,0,14,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step31951 : Forces 15 137 14 [1,3,0,9,10,11,0,6,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36732⟩, True.intro⟩, True.intro⟩, step36733⟩, step36734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23463 : Forces 15 137 13 [1,3,0,9,10,11,0,6,12,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31951
  decide +kernel

theorem step23464 : Forces 15 137 13 [1,3,0,9,10,11,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step23465 : Forces 15 137 13 [1,3,0,9,10,11,0,6,0,0,12,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d64b4a0a92730839439c834518828c2),(527,p 0x1d5ca4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step13034 : Forces 15 137 12 [1,3,0,9,10,11,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23462⟩, True.intro⟩, step23463⟩, step23464⟩, step23465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13035 : Forces 15 137 12 [1,3,0,9,10,0,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 40 [(3,p 0x75d5cb4a0524e4c831441882c518828c2),(1,p 0x75954a4a04a4e44731431882c518828c2),(4,p 0xbaa992940631818c6)] ?_
  decide +kernel

theorem step23466 : Forces 15 137 13 [1,3,0,9,10,0,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step23467 : Forces 15 137 13 [1,3,12,9,10,0,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36735 : Forces 15 137 15 [1,3,0,9,10,12,0,6,11,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36736 : Forces 15 137 15 [1,3,14,9,10,12,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step36737 : Forces 15 137 15 [1,3,0,9,10,12,14,6,11,0,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step36738 : Forces 15 137 15 [1,3,0,9,10,12,0,6,11,14,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36739 : Forces 15 137 15 [1,3,0,9,10,12,0,6,11,0,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step31952 : Forces 15 137 14 [1,3,0,9,10,12,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36737⟩, True.intro⟩, True.intro⟩, step36738⟩, step36739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23468 : Forces 15 137 13 [1,3,0,9,10,12,0,6,11,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31952
  decide +kernel

theorem step23469 : Forces 15 137 13 [1,3,0,9,10,0,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50631818c6)] ?_
  decide +kernel

theorem step36740 : Forces 15 137 15 [1,3,0,9,10,0,0,6,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step36741 : Forces 15 137 15 [1,3,14,9,10,0,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step41202 : Forces 15 137 17 [1,3,0,9,10,14,0,6,11,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41203 : Forces 15 137 17 [1,3,16,9,10,14,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step41204 : Forces 15 137 17 [1,3,0,9,10,14,16,6,11,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step41205 : Forces 15 137 17 [1,3,0,9,10,14,0,6,11,12,16,8,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step39498 : Forces 15 137 16 [1,3,0,9,10,14,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36742 : Forces 15 137 15 [1,3,0,9,10,14,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39498
  decide +kernel

theorem step36743 : Forces 15 137 15 [1,3,0,9,10,0,14,6,11,12,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad04c831439882c518828c2),(834,p 0xb5ac318c1c318818c2),(1666,p 0x318c)] ?_
  decide +kernel

theorem step36744 : Forces 15 137 15 [1,3,0,9,10,0,0,6,11,12,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step31953 : Forces 15 137 14 [1,3,0,9,10,0,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36741⟩, True.intro⟩, True.intro⟩, step36742⟩, step36743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23470 : Forces 15 137 13 [1,3,0,9,10,0,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31953
  decide +kernel

theorem step23471 : Forces 15 137 13 [1,3,0,9,10,0,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 9996 [(222,p 0x1d39491ca417549314498834618830c2),(222,p 0x1d314916a4154c831439882c518828c2),(889,p 0x17294914a413446314318824418820c2)] ?_
  decide +kernel

theorem step13036 : Forces 15 137 12 [1,3,0,9,10,0,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23467⟩, True.intro⟩, True.intro⟩, step23468⟩, step23469⟩, True.intro⟩, True.intro⟩, step23470⟩, step23471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23472 : Forces 15 137 13 [1,3,0,9,10,0,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23473 : Forces 15 137 13 [1,3,12,9,10,0,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36745 : Forces 15 137 15 [1,3,0,9,10,12,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36746 : Forces 15 137 15 [1,3,14,9,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36747 : Forces 15 137 15 [1,3,0,9,10,12,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step36748 : Forces 15 137 15 [1,3,0,9,10,12,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36749 : Forces 15 137 15 [1,3,0,9,10,12,0,6,0,11,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step31954 : Forces 15 137 14 [1,3,0,9,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36747⟩, True.intro⟩, step36748⟩, True.intro⟩, step36749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23474 : Forces 15 137 13 [1,3,0,9,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31954
  decide +kernel

theorem step23475 : Forces 15 137 13 [1,3,0,9,10,0,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step36750 : Forces 15 137 15 [1,3,0,9,10,0,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step36751 : Forces 15 137 15 [1,3,14,9,10,0,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step41206 : Forces 15 137 17 [1,3,0,9,10,14,0,6,12,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41207 : Forces 15 137 17 [1,3,16,9,10,14,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step42270 : Forces 15 137 18 [1,3,0,9,10,14,16,6,12,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42271 : Forces 15 137 18 [1,3,17,9,10,14,16,6,12,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step42272 : Forces 15 137 18 [1,3,0,9,10,14,16,6,12,11,17,8,5,2] [] Required := by
  refine collision 5 7 10 13 30 ?_
  decide +kernel

theorem step41208 : Forces 15 137 17 [1,3,0,9,10,14,16,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41209 : Forces 15 137 17 [1,3,0,9,10,14,0,6,12,11,16,8,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step39499 : Forces 15 137 16 [1,3,0,9,10,14,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36752 : Forces 15 137 15 [1,3,0,9,10,14,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39499
  decide +kernel

theorem step36753 : Forces 15 137 15 [1,3,0,9,10,0,14,6,12,11,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad04c831439882c518828c2),(834,p 0xb5ac318c1c318818c2),(1666,p 0x318c)] ?_
  decide +kernel

theorem step36754 : Forces 15 137 15 [1,3,0,9,10,0,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step31955 : Forces 15 137 14 [1,3,0,9,10,0,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36751⟩, True.intro⟩, True.intro⟩, step36752⟩, step36753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23476 : Forces 15 137 13 [1,3,0,9,10,0,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31955
  decide +kernel

theorem step23477 : Forces 15 137 13 [1,3,0,9,10,0,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step13037 : Forces 15 137 12 [1,3,0,9,10,0,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step23472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23473⟩, True.intro⟩, True.intro⟩, step23474⟩, step23475⟩, True.intro⟩, step23476⟩, True.intro⟩, step23477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13038 : Forces 15 137 12 [1,3,0,9,10,0,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step5700 : Forces 15 137 11 [1,3,0,9,10,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13033⟩, True.intro⟩, True.intro⟩, step13034⟩, step13035⟩, True.intro⟩, step13036⟩, step13037⟩, step13038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13039 : Forces 15 137 12 [1,3,0,9,0,10,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13040 : Forces 15 137 12 [1,3,11,9,0,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23478 : Forces 15 137 13 [1,3,0,9,11,10,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d64b4a0a92730839439c834518828c2),(2,p 0x3abae52504c839839ca24418820c2),(2,p 0x1755525282239cc1c318818c2)] ?_
  decide +kernel

theorem step23479 : Forces 15 137 13 [1,3,12,9,11,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23480 : Forces 15 137 13 [1,3,0,9,11,10,12,6,0,0,0,8,5,2] [] Required := by
  refine priced 10004 [(164,p 0x1d75d2d2814938a4984a4a34618830c2),(328,p 0xebac96940a49c4a4c34518828c2),(164,p 0xebab94940a49c4a4c2c518828c2),(109,p 0xeb2b94940a49c4a4c2c518828c2),(55,p 0xeb2b94940a49c4a4c24418820c2),(328,p 0x75754a4a04a4e24418820c2),(163,p 0x2a4a52)] ?_
  decide +kernel

theorem step36755 : Forces 15 137 15 [1,3,0,9,11,10,0,6,12,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36756 : Forces 15 137 15 [1,3,14,9,11,10,0,6,12,0,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step36757 : Forces 15 137 15 [1,3,0,9,11,10,14,6,12,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step41210 : Forces 15 137 17 [1,3,0,9,11,10,0,6,12,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41211 : Forces 15 137 17 [1,3,16,9,11,10,0,6,12,14,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step41212 : Forces 15 137 17 [1,3,0,9,11,10,16,6,12,14,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step41213 : Forces 15 137 17 [1,3,0,9,11,10,0,6,12,14,16,8,5,2] [] Required := by
  refine collision 3 6 9 11 30 ?_
  decide +kernel

theorem step39500 : Forces 15 137 16 [1,3,0,9,11,10,0,6,12,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36758 : Forces 15 137 15 [1,3,0,9,11,10,0,6,12,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39500
  decide +kernel

theorem step36759 : Forces 15 137 15 [1,3,0,9,11,10,0,6,12,0,14,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step31956 : Forces 15 137 14 [1,3,0,9,11,10,0,6,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36757⟩, True.intro⟩, True.intro⟩, step36758⟩, step36759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23481 : Forces 15 137 13 [1,3,0,9,11,10,0,6,12,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31956
  decide +kernel

theorem step23482 : Forces 15 137 13 [1,3,0,9,11,10,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step23483 : Forces 15 137 13 [1,3,0,9,11,10,0,6,0,0,12,8,5,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step13041 : Forces 15 137 12 [1,3,0,9,11,10,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23480⟩, True.intro⟩, step23481⟩, step23482⟩, step23483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13042 : Forces 15 137 12 [1,3,0,9,0,10,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3abaa525025271e314824418820c2),(1666,p 0x175494a4294a)] ?_
  decide +kernel

theorem step13043 : Forces 15 137 12 [1,3,0,9,0,10,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a41528e626414834618830c2),(833,p 0x757294914a41320e61a314824418820c2),(417,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step23484 : Forces 15 137 13 [1,3,0,9,0,10,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23485 : Forces 15 137 13 [1,3,12,9,0,10,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36760 : Forces 15 137 15 [1,3,0,9,12,10,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36761 : Forces 15 137 15 [1,3,14,9,12,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36762 : Forces 15 137 15 [1,3,0,9,12,10,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step36763 : Forces 15 137 15 [1,3,0,9,12,10,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36764 : Forces 15 137 15 [1,3,0,9,12,10,0,6,0,11,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step31957 : Forces 15 137 14 [1,3,0,9,12,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36762⟩, True.intro⟩, step36763⟩, True.intro⟩, step36764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23486 : Forces 15 137 13 [1,3,0,9,12,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31957
  decide +kernel

theorem step23487 : Forces 15 137 13 [1,3,0,9,0,10,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a72d45ca4a0524e25262239482c518828c2),(953,p 0x1d316a2a525025271a314824418820c2),(1428,p 0x94a4294a)] ?_
  decide +kernel

theorem step36765 : Forces 15 137 15 [1,3,0,9,0,10,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36766 : Forces 15 137 15 [1,3,14,9,0,10,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step36767 : Forces 15 137 15 [1,3,0,9,14,10,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step36768 : Forces 15 137 15 [1,3,0,9,0,10,14,6,12,11,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step36769 : Forces 15 137 15 [1,3,0,9,0,10,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step31958 : Forces 15 137 14 [1,3,0,9,0,10,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36766⟩, True.intro⟩, step36767⟩, True.intro⟩, step36768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23488 : Forces 15 137 13 [1,3,0,9,0,10,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31958
  decide +kernel

theorem step23489 : Forces 15 137 13 [1,3,0,9,0,10,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13044 : Forces 15 137 12 [1,3,0,9,0,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step23484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23485⟩, True.intro⟩, step23486⟩, True.intro⟩, step23487⟩, True.intro⟩, step23488⟩, True.intro⟩, step23489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13045 : Forces 15 137 12 [1,3,0,9,0,10,0,6,0,0,11,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x32a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step5701 : Forces 15 137 11 [1,3,0,9,0,10,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13040⟩, True.intro⟩, step13041⟩, True.intro⟩, step13042⟩, True.intro⟩, step13043⟩, step13044⟩, step13045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5702 : Forces 15 137 11 [1,3,0,9,0,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(222,p 0xebac96940a49c9a239482c518828c2),(445,p 0xebab94940a49c9a239482c518828c2),(222,p 0xeb2a94940949c89e314824418820c2),(222,p 0xeaea94940949c89e314824418820c2),(222,p 0xeaea94940949c89a294824418820c2),(445,p 0x55325281a294a)] ?_
  decide +kernel

theorem step13046 : Forces 15 137 12 [1,3,0,9,0,0,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a9a2394834518828c2),(2,p 0xeae5a9229482689e314824418820c2),(2,p 0x1754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step13047 : Forces 15 137 12 [1,3,11,9,0,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23490 : Forces 15 137 13 [1,3,0,9,11,0,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step23491 : Forces 15 137 13 [1,3,12,9,11,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36770 : Forces 15 137 15 [1,3,0,9,11,12,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36771 : Forces 15 137 15 [1,3,14,9,11,12,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step36772 : Forces 15 137 15 [1,3,0,9,11,12,14,6,10,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step42273 : Forces 15 137 18 [1,3,0,9,11,12,0,6,10,14,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step42274 : Forces 15 137 18 [1,3,17,9,11,12,0,6,10,14,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step42275 : Forces 15 137 18 [1,3,0,9,11,12,17,6,10,14,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step42276 : Forces 15 137 18 [1,3,0,9,11,12,0,6,10,14,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 32 ?_
  decide +kernel

theorem step41214 : Forces 15 137 17 [1,3,0,9,11,12,0,6,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step42273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39501 : Forces 15 137 16 [1,3,0,9,11,12,0,6,10,14,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step41214
  decide +kernel

theorem step36773 : Forces 15 137 15 [1,3,0,9,11,12,0,6,10,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39501
  decide +kernel

theorem step36774 : Forces 15 137 15 [1,3,0,9,11,12,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9ca48c520a92730939441c834618830c2),(833,p 0x2e529229482641cc24418820c2),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step31959 : Forces 15 137 14 [1,3,0,9,11,12,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36772⟩, True.intro⟩, True.intro⟩, step36773⟩, step36774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23492 : Forces 15 137 13 [1,3,0,9,11,12,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31959
  decide +kernel

theorem step23493 : Forces 15 137 13 [1,3,0,9,11,0,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50631818c6)] ?_
  decide +kernel

theorem step36775 : Forces 15 137 15 [1,3,0,9,11,0,0,6,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step36776 : Forces 15 137 15 [1,3,14,9,11,0,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a99062873103186),(2,p 0x1d2d6a16b4934473143188),(2,p 0xb5ac89e318a)] ?_
  decide +kernel

theorem step42277 : Forces 15 137 18 [1,3,0,9,11,14,0,6,10,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step42278 : Forces 15 137 18 [1,3,17,9,11,14,0,6,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step42486 : Forces 15 137 19 [1,3,0,9,11,14,17,6,10,12,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42487 : Forces 15 137 19 [1,3,18,9,11,14,17,6,10,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step42488 : Forces 15 137 19 [1,3,0,9,11,14,17,6,10,12,18,8,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step42279 : Forces 15 137 18 [1,3,0,9,11,14,17,6,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42280 : Forces 15 137 18 [1,3,0,9,11,14,0,6,10,12,17,8,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step41215 : Forces 15 137 17 [1,3,0,9,11,14,0,6,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39502 : Forces 15 137 16 [1,3,0,9,11,14,0,6,10,12,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step41215
  decide +kernel

theorem step36777 : Forces 15 137 15 [1,3,0,9,11,14,0,6,10,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39502
  decide +kernel

theorem step36778 : Forces 15 137 15 [1,3,0,9,11,0,14,6,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step36779 : Forces 15 137 15 [1,3,0,9,11,0,0,6,10,12,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31960 : Forces 15 137 14 [1,3,0,9,11,0,0,6,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36776⟩, True.intro⟩, True.intro⟩, step36777⟩, step36778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23494 : Forces 15 137 13 [1,3,0,9,11,0,0,6,10,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31960
  decide +kernel

theorem step23495 : Forces 15 137 13 [1,3,0,9,11,0,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step13048 : Forces 15 137 12 [1,3,0,9,11,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23491⟩, True.intro⟩, True.intro⟩, step23492⟩, step23493⟩, True.intro⟩, True.intro⟩, step23494⟩, step23495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13049 : Forces 15 137 12 [1,3,0,9,0,11,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a41528e626414834618830c2),(833,p 0x757294914a41320e61a314824418820c2),(417,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step13050 : Forces 15 137 12 [1,3,0,9,0,0,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x75d314916a40a51c9a231482c518828c2),(794,p 0x3ab94a48a52089e314824418820c2),(159,p 0x3ab94a48a52079a294824418820c2),(952,p 0x294a1a294a)] ?_
  decide +kernel

theorem step23496 : Forces 15 137 13 [1,3,0,9,0,0,0,6,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step23497 : Forces 15 137 13 [1,3,12,9,0,0,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23498 : Forces 15 137 13 [1,3,0,9,12,0,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step23499 : Forces 15 137 13 [1,3,0,9,0,12,0,6,10,11,0,8,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3a72d439691cb41728e626414834618830c2),(1191,p 0xe96b51320e61a314824418820c2),(714,p 0x739c294a),(952,p 0x294a)] ?_
  decide +kernel

theorem step23500 : Forces 15 137 13 [1,3,0,9,0,0,12,6,10,11,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x74b5a889a294824418820c2),(1,p 0xb5ac69629481c318818c2),(1,p 0x5ad634529418c6),(3,p 0x2d6b1a294a),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step23501 : Forces 15 137 13 [1,3,0,9,0,0,0,6,10,11,12,8,5,2] [] Required := by
  refine collision 7 10 10 14 27 ?_
  decide +kernel

theorem step13051 : Forces 15 137 12 [1,3,0,9,0,0,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step23496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23497⟩, True.intro⟩, step23498⟩, step23499⟩, step23500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13052 : Forces 15 137 12 [1,3,0,9,0,0,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 9996 [(123,p 0x3a729239482eaa6414834618830c2),(124,p 0x3a62922d482a9a231482c518828c2),(247,p 0x325a9229482689e314824418820c2),(741,p 0x2e5a9229482689e314824418820c2),(246,p 0x2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step5703 : Forces 15 137 11 [1,3,0,9,0,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13047⟩, True.intro⟩, step13048⟩, step13049⟩, step13050⟩, True.intro⟩, True.intro⟩, step13051⟩, step13052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13053 : Forces 15 137 12 [1,3,0,9,0,0,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step13054 : Forces 15 137 12 [1,3,11,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23502 : Forces 15 137 13 [1,3,0,9,11,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23503 : Forces 15 137 13 [1,3,12,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36780 : Forces 15 137 15 [1,3,0,9,11,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36781 : Forces 15 137 15 [1,3,14,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step36782 : Forces 15 137 15 [1,3,0,9,11,12,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step36783 : Forces 15 137 15 [1,3,0,9,11,12,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step36784 : Forces 15 137 15 [1,3,0,9,11,12,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 32 ?_
  decide +kernel

theorem step31961 : Forces 15 137 14 [1,3,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36782⟩, True.intro⟩, step36783⟩, True.intro⟩, step36784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23504 : Forces 15 137 13 [1,3,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31961
  decide +kernel

theorem step23505 : Forces 15 137 13 [1,3,0,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d45cb4a0524e4c831439882c518828c2),(555,p 0x3a6ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step36785 : Forces 15 137 15 [1,3,0,9,11,0,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step36786 : Forces 15 137 15 [1,3,14,9,11,0,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step41216 : Forces 15 137 17 [1,3,0,9,11,14,0,6,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41217 : Forces 15 137 17 [1,3,16,9,11,14,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step41218 : Forces 15 137 17 [1,3,0,9,11,14,16,6,12,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41219 : Forces 15 137 17 [1,3,0,9,11,14,0,6,12,10,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 34 ?_
  decide +kernel

theorem step39503 : Forces 15 137 16 [1,3,0,9,11,14,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36787 : Forces 15 137 15 [1,3,0,9,11,14,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39503
  decide +kernel

theorem step36788 : Forces 15 137 15 [1,3,0,9,11,0,14,6,12,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step36789 : Forces 15 137 15 [1,3,0,9,11,0,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31962 : Forces 15 137 14 [1,3,0,9,11,0,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36786⟩, True.intro⟩, True.intro⟩, step36787⟩, step36788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23506 : Forces 15 137 13 [1,3,0,9,11,0,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31962
  decide +kernel

theorem step23507 : Forces 15 137 13 [1,3,0,9,11,0,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step13055 : Forces 15 137 12 [1,3,0,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step23502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23503⟩, True.intro⟩, True.intro⟩, step23504⟩, step23505⟩, True.intro⟩, step23506⟩, True.intro⟩, step23507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23508 : Forces 15 137 13 [1,3,0,9,0,11,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23509 : Forces 15 137 13 [1,3,12,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36790 : Forces 15 137 15 [1,3,0,9,12,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36791 : Forces 15 137 15 [1,3,14,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step36792 : Forces 15 137 15 [1,3,0,9,12,11,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step41220 : Forces 15 137 17 [1,3,0,9,12,11,0,6,14,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41221 : Forces 15 137 17 [1,3,16,9,12,11,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step42281 : Forces 15 137 18 [1,3,0,9,12,11,16,6,14,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42282 : Forces 15 137 18 [1,3,17,9,12,11,16,6,14,10,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step42283 : Forces 15 137 18 [1,3,0,9,12,11,16,6,14,10,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 32 ?_
  decide +kernel

theorem step41222 : Forces 15 137 17 [1,3,0,9,12,11,16,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41223 : Forces 15 137 17 [1,3,0,9,12,11,0,6,14,10,16,8,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step39504 : Forces 15 137 16 [1,3,0,9,12,11,0,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36793 : Forces 15 137 15 [1,3,0,9,12,11,0,6,14,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39504
  decide +kernel

theorem step36794 : Forces 15 137 15 [1,3,0,9,12,11,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 32 ?_
  decide +kernel

theorem step31963 : Forces 15 137 14 [1,3,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36792⟩, True.intro⟩, step36793⟩, True.intro⟩, step36794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23510 : Forces 15 137 13 [1,3,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31963
  decide +kernel

theorem step23511 : Forces 15 137 13 [1,3,0,9,0,11,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a72d45ca4a0524e25262239482c518828c2),(953,p 0x1d316a2a525025271a314824418820c2),(1428,p 0x94a4294a)] ?_
  decide +kernel

theorem step36795 : Forces 15 137 15 [1,3,0,9,0,11,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36796 : Forces 15 137 15 [1,3,14,9,0,11,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step41224 : Forces 15 137 17 [1,3,0,9,14,11,0,6,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41225 : Forces 15 137 17 [1,3,16,9,14,11,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step41226 : Forces 15 137 17 [1,3,0,9,14,11,16,6,12,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41227 : Forces 15 137 17 [1,3,0,9,14,11,0,6,12,10,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 34 ?_
  decide +kernel

theorem step39505 : Forces 15 137 16 [1,3,0,9,14,11,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36797 : Forces 15 137 15 [1,3,0,9,14,11,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39505
  decide +kernel

theorem step36798 : Forces 15 137 15 [1,3,0,9,0,11,14,6,12,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step36799 : Forces 15 137 15 [1,3,0,9,0,11,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31964 : Forces 15 137 14 [1,3,0,9,0,11,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36796⟩, True.intro⟩, step36797⟩, True.intro⟩, step36798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23512 : Forces 15 137 13 [1,3,0,9,0,11,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31964
  decide +kernel

theorem step23513 : Forces 15 137 13 [1,3,0,9,0,11,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13056 : Forces 15 137 12 [1,3,0,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step23508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23509⟩, True.intro⟩, step23510⟩, True.intro⟩, step23511⟩, True.intro⟩, step23512⟩, True.intro⟩, step23513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13057 : Forces 15 137 12 [1,3,0,9,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x74e5a8b96940a49c9a239482c518828c2),(334,p 0x74e5a8b94940a49c9a239482c518828c2),(333,p 0x74c5a8a94940949c89a314824418820c2),(333,p 0x74b5a8a94940949c89a294824418820c2),(1000,p 0x25291a294a)] ?_
  decide +kernel

theorem step23514 : Forces 15 137 13 [1,3,0,9,0,0,0,6,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step23515 : Forces 15 137 13 [1,3,12,9,0,0,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23516 : Forces 15 137 13 [1,3,0,9,12,0,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step36800 : Forces 15 137 15 [1,3,0,9,0,12,0,6,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36801 : Forces 15 137 15 [1,3,14,9,0,12,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step41228 : Forces 15 137 17 [1,3,0,9,14,12,0,6,11,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41229 : Forces 15 137 17 [1,3,16,9,14,12,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2641cc),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step42489 : Forces 15 137 19 [1,3,0,9,14,12,16,6,11,10,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42490 : Forces 15 137 19 [1,3,18,9,14,12,16,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step42491 : Forces 15 137 19 [1,3,0,9,14,12,16,6,11,10,18,8,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step42284 : Forces 15 137 18 [1,3,0,9,14,12,16,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41230 : Forces 15 137 17 [1,3,0,9,14,12,16,6,11,10,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step42284
  decide +kernel

theorem step41231 : Forces 15 137 17 [1,3,0,9,14,12,0,6,11,10,16,8,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step39506 : Forces 15 137 16 [1,3,0,9,14,12,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36802 : Forces 15 137 15 [1,3,0,9,14,12,0,6,11,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39506
  decide +kernel

theorem step36803 : Forces 15 137 15 [1,3,0,9,0,12,14,6,11,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step36804 : Forces 15 137 15 [1,3,0,9,0,12,0,6,11,10,14,8,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step31965 : Forces 15 137 14 [1,3,0,9,0,12,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36801⟩, True.intro⟩, step36802⟩, True.intro⟩, step36803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23517 : Forces 15 137 13 [1,3,0,9,0,12,0,6,11,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31965
  decide +kernel

theorem step23518 : Forces 15 137 13 [1,3,0,9,0,0,12,6,11,10,0,8,5,2] [] Required := by
  refine priced 10002 [(556,p 0x1d396a18b48b5a09a239482c518828c2),(740,p 0x74b5a889a294824418820c2),(185,p 0xb5ac69629481c318818c2),(1852,p 0x1a294a)] ?_
  decide +kernel

theorem step23519 : Forces 15 137 13 [1,3,0,9,0,0,0,6,11,10,12,8,5,2] [] Required := by
  refine collision 7 10 10 14 27 ?_
  decide +kernel

theorem step13058 : Forces 15 137 12 [1,3,0,9,0,0,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step23514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23515⟩, True.intro⟩, step23516⟩, step23517⟩, step23518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13059 : Forces 15 137 12 [1,3,0,9,0,0,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step5704 : Forces 15 137 11 [1,3,0,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step13053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13054⟩, True.intro⟩, step13055⟩, step13056⟩, step13057⟩, True.intro⟩, step13058⟩, True.intro⟩, step13059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5705 : Forces 15 137 11 [1,3,0,9,0,0,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6d729282689e314824418820c2),(1,p 0x5d325282279a29481c318818c2)] ?_
  decide +kernel

theorem step2492 : Forces 15 137 10 [1,3,0,9,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step5698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5699⟩, True.intro⟩, step5700⟩, step5701⟩, step5702⟩, True.intro⟩, step5703⟩, step5704⟩, step5705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
