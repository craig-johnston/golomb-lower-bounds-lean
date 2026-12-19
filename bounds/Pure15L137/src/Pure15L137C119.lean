import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5130 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,8,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a7316398a32baa49cc44f34518828c2),(2,p 0x1d398b2eaa641cc3cd24418820c2),(2,p 0x398c2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11597 : Forces 15 137 12 [1,3,10,0,0,6,0,0,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195d524e62278c41852082902),(2,p 0xe9cc59755320e61e68841842082102),(2,p 0x1cc6154d11ce61a2108)] ?_
  decide +kernel

theorem step11598 : Forces 15 137 12 [1,3,10,11,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc58e628caea9273111ca40c51852882942),(1,p 0x7318553447398314a)] ?_
  decide +kernel

theorem step11599 : Forces 15 137 12 [1,3,10,0,11,6,0,0,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step11600 : Forces 15 137 12 [1,3,10,0,0,6,11,0,0,8,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step21476 : Forces 15 137 13 [1,3,10,0,0,6,0,11,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step21477 : Forces 15 137 13 [1,3,10,12,0,6,0,11,0,8,9,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(435,p 0x74e62cb94941120e61a3148),(869,p 0x74c62ca94941120e61a2948)] ?_
  decide +kernel

theorem step21478 : Forces 15 137 13 [1,3,10,0,12,6,0,11,0,8,9,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62c731464b4a0a92730839478c41862083102),(2308,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step21479 : Forces 15 137 13 [1,3,10,0,0,6,12,11,0,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step21480 : Forces 15 137 13 [1,3,10,0,0,6,0,11,12,8,9,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21481 : Forces 15 137 13 [1,3,10,0,0,6,0,11,0,8,9,12,5,2] [] Required := by
  refine collision 9 11 11 13 17 ?_
  decide +kernel

theorem step11601 : Forces 15 137 12 [1,3,10,0,0,6,0,11,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step21476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21477⟩, step21478⟩, True.intro⟩, step21479⟩, True.intro⟩, step21480⟩, True.intro⟩, True.intro⟩, step21481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11602 : Forces 15 137 12 [1,3,10,0,0,6,0,0,11,8,9,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0xe9cc58e62873125d728e62278c41862083102),(323,p 0x74e62c631455320e61e58841842082102),(322,p 0x44739c294a)] ?_
  decide +kernel

theorem step11603 : Forces 15 137 12 [1,3,10,0,0,6,0,0,0,8,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e62278c41852082902),(2,p 0x1755320e61e68841842082102),(2,p 0x154d11ce61a2108)] ?_
  decide +kernel

theorem step5131 : Forces 15 137 11 [1,3,10,0,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step11597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11598⟩, step11599⟩, True.intro⟩, step11600⟩, step11601⟩, step11602⟩, True.intro⟩, True.intro⟩, step11603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5132 : Forces 15 137 11 [1,3,0,10,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x1d398b1cc5195d524e622394834518828c2),(370,p 0x1d398b18c51755320e61e314824418820c2),(370,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step5133 : Forces 15 137 11 [1,3,0,0,10,6,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 10005 [(163,p 0x1d398b1cc51d5d728e612728f34618830c2),(20,p 0x1d398b1cc51d5d524e610728f34618830c2),(671,p 0x1d398b1cc5195d524e610728f34518828c2),(244,p 0x74c62caa288e73091c318818c2),(122,p 0x318c2689e39cc1c318818c2)] ?_
  decide +kernel

theorem step11604 : Forces 15 137 12 [1,3,0,0,0,6,10,0,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step11605 : Forces 15 137 12 [1,3,11,0,0,6,10,0,0,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6132108162108)] ?_
  decide +kernel

theorem step11606 : Forces 15 137 12 [1,3,0,11,0,6,10,0,0,8,9,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11607 : Forces 15 137 12 [1,3,0,0,11,6,10,0,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step21482 : Forces 15 137 13 [1,3,0,0,0,6,10,11,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(2,p 0x3a73165ca4a04a4e3cd24418820c2),(2,p 0x398c2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21483 : Forces 15 137 13 [1,3,12,0,0,6,10,11,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step21484 : Forces 15 137 13 [1,3,0,12,0,6,10,11,0,8,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step21485 : Forces 15 137 13 [1,3,0,0,12,6,10,11,0,8,9,0,5,2] [] Required := by
  refine priced 9999 [(217,p 0x74e62c731474b4a05a4e2d2612929134618830c2),(435,p 0x3a7316398a325a50292712930f34518828c2),(290,p 0x1d398b1cc517292812938d24418820c2),(435,p 0x318c1294891c318818c2)] ?_
  decide +kernel

theorem step21486 : Forces 15 137 13 [1,3,0,0,0,6,10,11,12,8,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e628631244f34518828c2),(2,p 0x3a73163cd24418820c2),(2,p 0x73183491c318818c2)] ?_
  decide +kernel

theorem step21487 : Forces 15 137 13 [1,3,0,0,0,6,10,11,0,8,9,12,5,2] [] Required := by
  refine collision 9 11 11 13 17 ?_
  decide +kernel

theorem step11608 : Forces 15 137 12 [1,3,0,0,0,6,10,11,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step21482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21483⟩, step21484⟩, step21485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21486⟩, True.intro⟩, True.intro⟩, step21487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11609 : Forces 15 137 12 [1,3,0,0,0,6,10,0,11,8,9,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11610 : Forces 15 137 12 [1,3,0,0,0,6,10,0,0,8,9,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5134 : Forces 15 137 11 [1,3,0,0,0,6,10,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step11604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11605⟩, step11606⟩, step11607⟩, True.intro⟩, True.intro⟩, step11608⟩, step11609⟩, True.intro⟩, True.intro⟩, step11610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11611 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d282a49cc44f34518828c2),(2,p 0xe9cc59729282641cc3cd24418820c2),(2,p 0x1cc61525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step21488 : Forces 15 137 13 [1,3,11,0,0,6,0,10,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step21489 : Forces 15 137 13 [1,3,11,12,0,6,0,10,0,8,9,0,5,2] [] Required := by
  refine priced 49 [(1,p 0x74e62c731474b4a0b9473111ca40c51862883142),(3,p 0x74e62c731464b4a0a9273111ca40c51852882942),(1,p 0xe9cc58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step30881 : Forces 15 137 14 [1,3,11,0,12,6,0,10,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step30882 : Forces 15 137 14 [1,3,11,13,12,6,0,10,0,8,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step30883 : Forces 15 137 14 [1,3,11,0,12,6,13,10,0,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step30884 : Forces 15 137 14 [1,3,11,0,12,6,0,10,13,8,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step30885 : Forces 15 137 14 [1,3,11,0,12,6,0,10,0,8,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step21490 : Forces 15 137 13 [1,3,11,0,12,6,0,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step30881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30882⟩, True.intro⟩, True.intro⟩, step30883⟩, True.intro⟩, step30884⟩, True.intro⟩, True.intro⟩, step30885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30886 : Forces 15 137 14 [1,3,11,0,0,6,12,10,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step30887 : Forces 15 137 14 [1,3,11,13,0,6,12,10,0,8,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step30888 : Forces 15 137 14 [1,3,11,0,13,6,12,10,0,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step30889 : Forces 15 137 14 [1,3,11,0,0,6,12,10,13,8,9,0,5,2] [] Required := by
  refine priced 40 [(1,p 0xe9cc58e628731231882678c41862083102),(2,p 0x74e62c731431892278c41852082902),(1,p 0x3a7316318a1e58841842082102)] ?_
  decide +kernel

theorem step30890 : Forces 15 137 14 [1,3,11,0,0,6,12,10,0,8,9,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step21491 : Forces 15 137 13 [1,3,11,0,0,6,12,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step30886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30887⟩, step30888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30889⟩, True.intro⟩, True.intro⟩, step30890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21492 : Forces 15 137 13 [1,3,11,0,0,6,0,10,12,8,9,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21493 : Forces 15 137 13 [1,3,11,0,0,6,0,10,0,8,9,12,5,2] [] Required := by
  refine collision 9 11 11 13 17 ?_
  decide +kernel

theorem step11612 : Forces 15 137 12 [1,3,11,0,0,6,0,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step21488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21489⟩, step21490⟩, True.intro⟩, step21491⟩, True.intro⟩, step21492⟩, True.intro⟩, True.intro⟩, step21493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11613 : Forces 15 137 12 [1,3,0,11,0,6,0,10,0,8,9,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step11614 : Forces 15 137 12 [1,3,0,0,11,6,0,10,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step11615 : Forces 15 137 12 [1,3,0,0,0,6,11,10,0,8,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step11616 : Forces 15 137 12 [1,3,0,0,0,6,0,10,11,8,9,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628731231882e51cc4cf34618830c2),(1,p 0x3a7316318a2649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step11617 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,8,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5135 : Forces 15 137 11 [1,3,0,0,0,6,0,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step11611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11612⟩, step11613⟩, step11614⟩, True.intro⟩, step11615⟩, True.intro⟩, step11616⟩, True.intro⟩, True.intro⟩, step11617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5136 : Forces 15 137 11 [1,3,0,0,0,6,0,0,10,8,9,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5137 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,8,9,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step2353 : Forces 15 137 10 [1,3,0,0,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step5130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5131⟩, step5132⟩, step5133⟩, True.intro⟩, step5134⟩, step5135⟩, step5136⟩, True.intro⟩, True.intro⟩, step5137⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
