import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2663 : Forces 15 137 10 [1,3,0,9,0,0,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167592d282a9a2394834518828c2),(1,p 0x3a73165d729282689e314824418820c2)] ?_
  decide +kernel

theorem step6514 : Forces 15 137 11 [1,3,0,0,9,0,0,8,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a990628f34518828c2),(2,p 0x3a73165d729282688e628d24418820c2),(2,p 0x731855525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6515 : Forces 15 137 11 [1,3,10,0,9,0,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x1d398b3ab9694154c831468a41852082902),(5,p 0x1d398b36b9694134c831468a41852082902),(1,p 0x1d398b2ea9294113c63142108),(3,p 0x25291e318c)] ?_
  decide +kernel

theorem step6516 : Forces 15 137 11 [1,3,0,10,9,0,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac9694154c8314398834518828c2),(1,p 0x1d398b2eb949413447314318824418820c2)] ?_
  decide +kernel

theorem step15272 : Forces 15 137 12 [1,3,0,0,9,10,0,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step15273 : Forces 15 137 12 [1,3,11,0,9,10,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d5cb4a0992730839468a41852082902),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step15274 : Forces 15 137 12 [1,3,0,11,9,10,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0a92730839439c834518828c2),(1,p 0x74e62cbae52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step15275 : Forces 15 137 12 [1,3,0,0,9,10,11,8,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step15276 : Forces 15 137 12 [1,3,0,0,9,10,0,8,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step15277 : Forces 15 137 12 [1,3,0,0,9,10,0,8,0,11,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628c96941524e610728f34518828c2),(1,p 0xe9cc58e628c96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step15278 : Forces 15 137 12 [1,3,0,0,9,10,0,8,0,0,6,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ac96941324e610728f2c518828c2),(834,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step6517 : Forces 15 137 11 [1,3,0,0,9,10,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15273⟩, step15274⟩, True.intro⟩, True.intro⟩, step15275⟩, True.intro⟩, step15276⟩, step15277⟩, True.intro⟩, step15278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6518 : Forces 15 137 11 [1,3,0,0,9,0,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x1d398b3ab96940a49c992628f2c518828c2),(334,p 0x1d398b3ab96940a49c990628d2c518828c2),(333,p 0x1d398b36b96940949c990628d2c518828c2),(222,p 0x1d398b2ea92940949c88e628b24318818c2),(111,p 0x12948631818c6)] ?_
  decide +kernel

theorem step15279 : Forces 15 137 12 [1,3,0,0,9,0,0,8,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step15280 : Forces 15 137 12 [1,3,11,0,9,0,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d2d4916a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step15281 : Forces 15 137 12 [1,3,0,11,9,0,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a4154c8314398834518828c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step27085 : Forces 15 137 13 [1,3,0,0,9,11,0,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34483 : Forces 15 137 14 [1,3,12,0,9,11,0,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34484 : Forces 15 137 14 [1,3,12,13,9,11,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38201 : Forces 15 137 15 [1,3,12,0,9,11,13,8,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38202 : Forces 15 137 15 [1,3,12,14,9,11,13,8,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e),(2,p 0x3a73165cb5245290),(2,p 0x398c2a5292)] ?_
  decide +kernel

theorem step38203 : Forces 15 137 15 [1,3,12,0,9,11,13,8,10,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38204 : Forces 15 137 15 [1,3,12,0,9,11,13,8,10,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34485 : Forces 15 137 14 [1,3,12,0,9,11,13,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38203⟩, True.intro⟩, step38204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34486 : Forces 15 137 14 [1,3,12,0,9,11,0,8,10,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34487 : Forces 15 137 14 [1,3,12,0,9,11,0,8,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27086 : Forces 15 137 13 [1,3,12,0,9,11,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34484⟩, True.intro⟩, True.intro⟩, step34485⟩, True.intro⟩, True.intro⟩, step34486⟩, True.intro⟩, step34487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27087 : Forces 15 137 13 [1,3,0,12,9,11,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step27088 : Forces 15 137 13 [1,3,0,0,9,11,12,8,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step27089 : Forces 15 137 13 [1,3,0,0,9,11,0,8,10,12,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step27090 : Forces 15 137 13 [1,3,0,0,9,11,0,8,10,0,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step15282 : Forces 15 137 12 [1,3,0,0,9,11,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27086⟩, step27087⟩, True.intro⟩, True.intro⟩, step27088⟩, True.intro⟩, True.intro⟩, step27089⟩, True.intro⟩, step27090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27091 : Forces 15 137 13 [1,3,0,0,9,0,11,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step27092 : Forces 15 137 13 [1,3,12,0,9,0,11,8,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(526,p 0x74e62ce96a48b520528e4c831468a41852082902),(527,p 0x3a73166cb5245a904c831468a41852082902),(175,p 0x74e62cb94a4911cc5162106)] ?_
  decide +kernel

theorem step27093 : Forces 15 137 13 [1,3,0,12,9,0,11,8,10,0,6,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e62ce98a48b520528e4c931439882c518828c2),(159,p 0x3a731664b52452904c831439882c518828c2),(238,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step34488 : Forces 15 137 14 [1,3,0,0,9,12,11,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38205 : Forces 15 137 15 [1,3,13,0,9,12,11,8,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38206 : Forces 15 137 15 [1,3,13,14,9,12,11,8,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step38207 : Forces 15 137 15 [1,3,13,0,9,12,11,8,10,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step38208 : Forces 15 137 15 [1,3,13,0,9,12,11,8,10,0,6,14,5,2] [] Required := by
  refine collision 4 6 11 14 21 ?_
  decide +kernel

theorem step34489 : Forces 15 137 14 [1,3,13,0,9,12,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38207⟩, True.intro⟩, step38208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34490 : Forces 15 137 14 [1,3,0,13,9,12,11,8,10,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34491 : Forces 15 137 14 [1,3,0,0,9,12,11,8,10,13,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step34492 : Forces 15 137 14 [1,3,0,0,9,12,11,8,10,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step27094 : Forces 15 137 13 [1,3,0,0,9,12,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34489⟩, step34490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34491⟩, True.intro⟩, step34492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27095 : Forces 15 137 13 [1,3,0,0,9,0,11,8,10,12,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step27096 : Forces 15 137 13 [1,3,0,0,9,0,11,8,10,0,6,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step15283 : Forces 15 137 12 [1,3,0,0,9,0,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27092⟩, step27093⟩, True.intro⟩, step27094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27095⟩, True.intro⟩, step27096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15284 : Forces 15 137 12 [1,3,0,0,9,0,0,8,10,11,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62c731439892ea92628f34618830c2),(91,p 0x74e62c731431892e992628f34618830c2),(91,p 0x74e62c731431892a990628f34518828c2),(363,p 0x3a7316398a26990628d2c518828c2),(91,p 0x1d398b2688e628d24418820c2),(273,p 0x1d398b2688e628b24418820c2),(91,p 0x1d398b2688e628b24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step15285 : Forces 15 137 12 [1,3,0,0,9,0,0,8,10,0,6,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step6519 : Forces 15 137 11 [1,3,0,0,9,0,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15280⟩, step15281⟩, True.intro⟩, step15282⟩, step15283⟩, True.intro⟩, True.intro⟩, step15284⟩, True.intro⟩, step15285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6520 : Forces 15 137 11 [1,3,0,0,9,0,0,8,0,10,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1d398b1cc5192d282a990628f34518828c2),(1,p 0x1d398b1cc5192d282a990628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step6521 : Forces 15 137 11 [1,3,0,0,9,0,0,8,0,0,6,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7592d2826990628f2c518828c2),(834,p 0x5d325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step2664 : Forces 15 137 10 [1,3,0,0,9,0,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6515⟩, step6516⟩, True.intro⟩, step6517⟩, step6518⟩, True.intro⟩, step6519⟩, step6520⟩, True.intro⟩, step6521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6522 : Forces 15 137 11 [1,3,0,0,0,9,0,8,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a49cc44f34518828c2),(2,p 0x3a73165d729282641cc3cd24418820c2),(2,p 0x731855525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step6523 : Forces 15 137 11 [1,3,10,0,0,9,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 10001 [(435,p 0x1d398b3ab96941324e62268a41852082902),(435,p 0x1d398b36b96941324e62268a41852082902),(434,p 0x1d398b2eb94941320e61e58841842082102),(435,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step6524 : Forces 15 137 11 [1,3,0,10,0,9,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac96941524e622394834518828c2),(1,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step15286 : Forces 15 137 12 [1,3,0,0,10,9,0,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step27097 : Forces 15 137 13 [1,3,11,0,10,9,0,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step27098 : Forces 15 137 13 [1,3,11,12,10,9,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step34493 : Forces 15 137 14 [1,3,11,0,10,9,12,8,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34494 : Forces 15 137 14 [1,3,11,13,10,9,12,8,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c),(2,p 0xe9cc5975ca4a04a4e),(2,p 0xe630aaa4a50)] ?_
  decide +kernel

theorem step34495 : Forces 15 137 14 [1,3,11,0,10,9,12,8,13,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34496 : Forces 15 137 14 [1,3,11,0,10,9,12,8,0,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34497 : Forces 15 137 14 [1,3,11,0,10,9,12,8,0,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step27099 : Forces 15 137 13 [1,3,11,0,10,9,12,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34495⟩, step34496⟩, True.intro⟩, step34497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34498 : Forces 15 137 14 [1,3,11,0,10,9,0,8,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34499 : Forces 15 137 14 [1,3,11,13,10,9,0,8,12,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41934 : Forces 15 137 17 [1,3,11,0,10,9,13,8,12,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41935 : Forces 15 137 17 [1,3,11,16,10,9,13,8,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step41936 : Forces 15 137 17 [1,3,11,0,10,9,13,8,12,16,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step41937 : Forces 15 137 17 [1,3,11,0,10,9,13,8,12,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step40199 : Forces 15 137 16 [1,3,11,0,10,9,13,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41936⟩, True.intro⟩, step41937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38209 : Forces 15 137 15 [1,3,11,0,10,9,13,8,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40199
  decide +kernel

theorem step34500 : Forces 15 137 14 [1,3,11,0,10,9,13,8,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38209
  decide +kernel

theorem step34501 : Forces 15 137 14 [1,3,11,0,10,9,0,8,12,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34502 : Forces 15 137 14 [1,3,11,0,10,9,0,8,12,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step27100 : Forces 15 137 13 [1,3,11,0,10,9,0,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34499⟩, True.intro⟩, True.intro⟩, step34500⟩, True.intro⟩, True.intro⟩, step34501⟩, True.intro⟩, step34502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27101 : Forces 15 137 13 [1,3,11,0,10,9,0,8,0,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step27102 : Forces 15 137 13 [1,3,11,0,10,9,0,8,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15287 : Forces 15 137 12 [1,3,11,0,10,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27098⟩, True.intro⟩, True.intro⟩, step27099⟩, True.intro⟩, step27100⟩, step27101⟩, True.intro⟩, step27102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15288 : Forces 15 137 12 [1,3,0,11,10,9,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0a92730839439c834518828c2),(1,p 0x74e62cbae52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step15289 : Forces 15 137 12 [1,3,0,0,10,9,11,8,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step15290 : Forces 15 137 12 [1,3,0,0,10,9,0,8,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step15291 : Forces 15 137 12 [1,3,0,0,10,9,0,8,0,11,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628c96941524e610728f34518828c2),(1,p 0xe9cc58e628c96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step15292 : Forces 15 137 12 [1,3,0,0,10,9,0,8,0,0,6,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ac96941324e610728f2c518828c2),(834,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step6525 : Forces 15 137 11 [1,3,0,0,10,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15287⟩, step15288⟩, True.intro⟩, True.intro⟩, step15289⟩, True.intro⟩, step15290⟩, step15291⟩, True.intro⟩, step15292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15293 : Forces 15 137 12 [1,3,0,0,0,9,10,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c44f34518828c2),(2,p 0xe9cc5975ca4a04a4e3cd24418820c2),(2,p 0xe630aaa4a503491c318818c2)] ?_
  decide +kernel

theorem step27103 : Forces 15 137 13 [1,3,11,0,0,9,10,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step27104 : Forces 15 137 13 [1,3,11,12,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step34503 : Forces 15 137 14 [1,3,11,0,12,9,10,8,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34504 : Forces 15 137 14 [1,3,11,13,12,9,10,8,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step34505 : Forces 15 137 14 [1,3,11,0,12,9,10,8,13,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step34506 : Forces 15 137 14 [1,3,11,0,12,9,10,8,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34507 : Forces 15 137 14 [1,3,11,0,12,9,10,8,0,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step27105 : Forces 15 137 13 [1,3,11,0,12,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34505⟩, step34506⟩, True.intro⟩, step34507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27106 : Forces 15 137 13 [1,3,11,0,0,9,10,8,12,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27107 : Forces 15 137 13 [1,3,11,0,0,9,10,8,0,12,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step27108 : Forces 15 137 13 [1,3,11,0,0,9,10,8,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15294 : Forces 15 137 12 [1,3,11,0,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27104⟩, step27105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27106⟩, step27107⟩, True.intro⟩, step27108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15295 : Forces 15 137 12 [1,3,0,11,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0524e252622394834518828c2),(1,p 0x74e62cbae525025271e314824418820c2)] ?_
  decide +kernel

theorem step27109 : Forces 15 137 13 [1,3,0,0,11,9,10,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step34508 : Forces 15 137 14 [1,3,12,0,11,9,10,8,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34509 : Forces 15 137 14 [1,3,12,13,11,9,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c),(2,p 0xe9cc5975ca4a04a4e),(2,p 0xe630aaa4a50)] ?_
  decide +kernel

theorem step34510 : Forces 15 137 14 [1,3,12,0,11,9,10,8,13,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x74e62cc96a48b52068a41842082102)] ?_
  decide +kernel

theorem step34511 : Forces 15 137 14 [1,3,12,0,11,9,10,8,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34512 : Forces 15 137 14 [1,3,12,0,11,9,10,8,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27110 : Forces 15 137 13 [1,3,12,0,11,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34510⟩, step34511⟩, True.intro⟩, step34512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27111 : Forces 15 137 13 [1,3,0,12,11,9,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x3a731675d2d2816938a4984a4a34618830c2),(91,p 0x3a73167592d281693894984a4a34618830c2),(91,p 0x1d398b3ac96940a49c4a4c34518828c2),(363,p 0x1d398b3ab96940949c4a4c2c518828c2),(91,p 0xe9cc5975ca4a04a4e24418820c2),(273,p 0xe9cc5975c94a04a4e24418820c2),(91,p 0xe9cc5975c94a04a4e24318818c2)] ?_
  decide +kernel

theorem step27112 : Forces 15 137 13 [1,3,0,0,11,9,10,8,12,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step27113 : Forces 15 137 13 [1,3,0,0,11,9,10,8,0,12,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step27114 : Forces 15 137 13 [1,3,0,0,11,9,10,8,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15296 : Forces 15 137 12 [1,3,0,0,11,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27110⟩, step27111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27112⟩, step27113⟩, True.intro⟩, step27114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15297 : Forces 15 137 12 [1,3,0,0,0,9,10,8,11,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step15298 : Forces 15 137 12 [1,3,0,0,0,9,10,8,0,11,6,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(172,p 0xe9cc58e628b96940a49c4a4c44d2c418820c2)] ?_
  decide +kernel

theorem step15299 : Forces 15 137 12 [1,3,0,0,0,9,10,8,0,0,6,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step6526 : Forces 15 137 11 [1,3,0,0,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15294⟩, step15295⟩, step15296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15297⟩, step15298⟩, True.intro⟩, step15299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15300 : Forces 15 137 12 [1,3,0,0,0,9,0,8,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step27115 : Forces 15 137 13 [1,3,11,0,0,9,0,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27116 : Forces 15 137 13 [1,3,11,12,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a9273111ca40c51852882942),(1,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step34513 : Forces 15 137 14 [1,3,11,0,12,9,0,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34514 : Forces 15 137 14 [1,3,11,13,12,9,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34515 : Forces 15 137 14 [1,3,11,0,12,9,13,8,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step34516 : Forces 15 137 14 [1,3,11,0,12,9,0,8,10,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34517 : Forces 15 137 14 [1,3,11,0,12,9,0,8,10,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step27117 : Forces 15 137 13 [1,3,11,0,12,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34514⟩, True.intro⟩, True.intro⟩, step34515⟩, True.intro⟩, True.intro⟩, step34516⟩, True.intro⟩, step34517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27118 : Forces 15 137 13 [1,3,11,0,0,9,12,8,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27119 : Forces 15 137 13 [1,3,11,0,0,9,0,8,10,12,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step27120 : Forces 15 137 13 [1,3,11,0,0,9,0,8,10,0,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step15301 : Forces 15 137 12 [1,3,11,0,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27116⟩, step27117⟩, True.intro⟩, step27118⟩, True.intro⟩, True.intro⟩, step27119⟩, True.intro⟩, step27120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15302 : Forces 15 137 12 [1,3,0,11,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step27121 : Forces 15 137 13 [1,3,0,0,11,9,0,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34518 : Forces 15 137 14 [1,3,12,0,11,9,0,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34519 : Forces 15 137 14 [1,3,12,13,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34520 : Forces 15 137 14 [1,3,12,0,11,9,13,8,10,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x74e62cc96a48b52068a41842082102)] ?_
  decide +kernel

theorem step34521 : Forces 15 137 14 [1,3,12,0,11,9,0,8,10,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34522 : Forces 15 137 14 [1,3,12,0,11,9,0,8,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27122 : Forces 15 137 13 [1,3,12,0,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34519⟩, True.intro⟩, True.intro⟩, step34520⟩, True.intro⟩, True.intro⟩, step34521⟩, True.intro⟩, step34522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27123 : Forces 15 137 13 [1,3,0,12,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step27124 : Forces 15 137 13 [1,3,0,0,11,9,12,8,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step27125 : Forces 15 137 13 [1,3,0,0,11,9,0,8,10,12,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step27126 : Forces 15 137 13 [1,3,0,0,11,9,0,8,10,0,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step15303 : Forces 15 137 12 [1,3,0,0,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27122⟩, step27123⟩, True.intro⟩, True.intro⟩, step27124⟩, True.intro⟩, True.intro⟩, step27125⟩, True.intro⟩, step27126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15304 : Forces 15 137 12 [1,3,0,0,0,9,11,8,10,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15305 : Forces 15 137 12 [1,3,0,0,0,9,0,8,10,11,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62c731439892e51cc4cf34618830c2),(91,p 0x74e62c731431892e49cc4cf34618830c2),(91,p 0x74e62c731431892a49cc44f34518828c2),(363,p 0x3a7316398a2649cc44d2c518828c2),(91,p 0x1d398b2641cc3cd24418820c2),(273,p 0x1d398b2641cc3cb24418820c2),(91,p 0x1d398b2641cc3cb24318818c2)] ?_
  decide +kernel

theorem step15306 : Forces 15 137 12 [1,3,0,0,0,9,0,8,10,0,6,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step6527 : Forces 15 137 11 [1,3,0,0,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15301⟩, step15302⟩, step15303⟩, True.intro⟩, step15304⟩, True.intro⟩, True.intro⟩, step15305⟩, True.intro⟩, step15306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6528 : Forces 15 137 11 [1,3,0,0,0,9,0,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a49cc44d2c518828c2)] ?_
  decide +kernel

theorem step6529 : Forces 15 137 11 [1,3,0,0,0,9,0,8,0,0,6,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x75729282641cc3cd24418820c2),(1111,p 0x5d729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step2665 : Forces 15 137 10 [1,3,0,0,0,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6523⟩, step6524⟩, step6525⟩, True.intro⟩, step6526⟩, True.intro⟩, step6527⟩, step6528⟩, True.intro⟩, step6529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2666 : Forces 15 137 10 [1,3,0,0,0,0,9,8,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3a73167572d2814939344f2c518828c2),(666,p 0x3a73165d7292812939144b24418820c2)] ?_
  decide +kernel

end Pure15L137
