import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4450 : Forces 15 137 11 [1,3,0,6,0,0,8,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a2394834518828c2),(2,p 0x3ae96b51754941c89e314824418820c2),(2,p 0x3a5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step4451 : Forces 15 137 11 [1,3,10,6,0,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4d11ca40c51852882942),(2,p 0x3ae96b51754941c89e3148),(2,p 0x3a5ad655321071e314a)] ?_
  decide +kernel

theorem step4452 : Forces 15 137 11 [1,3,0,6,10,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(851,p 0x1d74e5a8cae520e4c8314398834518828c2),(213,p 0x1d64b5a8aaa4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step9728 : Forces 15 137 12 [1,3,0,6,0,10,8,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9729 : Forces 15 137 12 [1,3,11,6,0,10,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad455321071a2948)] ?_
  decide +kernel

theorem step9730 : Forces 15 137 12 [1,3,0,6,11,10,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0xeba72d47572907148309414420834618830c2),(164,p 0x75d396a32b948389418420a34518828c2),(164,p 0x3ae9cb5195ca41c4a0c34518828c2),(164,p 0x3ae9cb51754a41c4a0c2c518828c2),(109,p 0x3ae98b51754a41c4a0c2c518828c2),(55,p 0x3ae98b51754a41c4a0c24418820c2),(328,p 0x3ae96b51554941c420c24418820c2),(163,p 0x318c264210)] ?_
  decide +kernel

theorem step18682 : Forces 15 137 13 [1,3,0,6,0,10,8,11,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step18683 : Forces 15 137 13 [1,3,12,6,0,10,8,11,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step18684 : Forces 15 137 13 [1,3,0,6,12,10,8,11,0,9,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step18685 : Forces 15 137 13 [1,3,0,6,0,10,8,11,12,9,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x1d74e5a85ad22d682239482c518828c2),(1,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step18686 : Forces 15 137 13 [1,3,0,6,0,10,8,11,0,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731464b4a0524e252622394834518828c2),(1,p 0x1d398b2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step18687 : Forces 15 137 13 [1,3,0,6,0,10,8,11,0,9,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step9731 : Forces 15 137 12 [1,3,0,6,0,10,8,11,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18683⟩, True.intro⟩, step18684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18685⟩, True.intro⟩, step18686⟩, step18687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18688 : Forces 15 137 13 [1,3,0,6,0,10,8,0,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18689 : Forces 15 137 13 [1,3,12,6,0,10,8,0,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step18690 : Forces 15 137 13 [1,3,0,6,12,10,8,0,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step18691 : Forces 15 137 13 [1,3,0,6,0,10,8,12,11,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step18692 : Forces 15 137 13 [1,3,0,6,0,10,8,0,11,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step29177 : Forces 15 137 14 [1,3,0,6,0,10,8,0,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29178 : Forces 15 137 14 [1,3,13,6,0,10,8,0,11,9,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29179 : Forces 15 137 14 [1,3,0,6,13,10,8,0,11,9,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step35666 : Forces 15 137 15 [1,3,0,6,0,10,8,13,11,9,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35667 : Forces 15 137 15 [1,3,14,6,0,10,8,13,11,9,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step35668 : Forces 15 137 15 [1,3,0,6,14,10,8,13,11,9,0,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35669 : Forces 15 137 15 [1,3,0,6,0,10,8,13,11,9,14,12,5,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step29180 : Forces 15 137 14 [1,3,0,6,0,10,8,13,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step35666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35667⟩, True.intro⟩, step35668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29181 : Forces 15 137 14 [1,3,0,6,0,10,8,0,11,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18693 : Forces 15 137 13 [1,3,0,6,0,10,8,0,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step29177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29178⟩, True.intro⟩, step29179⟩, True.intro⟩, True.intro⟩, step29180⟩, True.intro⟩, True.intro⟩, step29181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9732 : Forces 15 137 12 [1,3,0,6,0,10,8,0,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18689⟩, True.intro⟩, step18690⟩, True.intro⟩, True.intro⟩, step18691⟩, True.intro⟩, True.intro⟩, step18692⟩, step18693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9733 : Forces 15 137 12 [1,3,0,6,0,10,8,0,0,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628cae520e250622394834518828c2),(1,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9734 : Forces 15 137 12 [1,3,0,6,0,10,8,0,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step4453 : Forces 15 137 11 [1,3,0,6,0,10,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9729⟩, True.intro⟩, step9730⟩, True.intro⟩, True.intro⟩, step9731⟩, step9732⟩, True.intro⟩, step9733⟩, step9734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4454 : Forces 15 137 11 [1,3,0,6,0,0,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(435,p 0x1d74e5a8b96940a49caa239482c518828c2),(579,p 0x1d74e5a8b94940a49c99e39482c518828c2),(145,p 0x1d64b5a8a94940949c89a294824418820c2),(290,p 0x18c6094a4318c)] ?_
  decide +kernel

theorem step9735 : Forces 15 137 12 [1,3,0,6,0,0,8,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9736 : Forces 15 137 12 [1,3,11,6,0,0,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 10004 [(380,p 0xeba72d439692e5a0e55120a40e51872883942),(126,p 0xeb25ad44c841c7962948),(1519,p 0xeae5ad44c841c7962948),(127,p 0x3ab96b5084207962948)] ?_
  decide +kernel

theorem step9737 : Forces 15 137 12 [1,3,0,6,11,0,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 10003 [(208,p 0xeba72d435692e520e549314398834518828c2),(417,p 0xeba72d431692e520e4c8314398834518828c2),(417,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step9738 : Forces 15 137 12 [1,3,0,6,0,11,8,0,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step9739 : Forces 15 137 12 [1,3,0,6,0,0,8,11,10,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step9740 : Forces 15 137 12 [1,3,0,6,0,0,8,0,10,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125ca41c9a2394834518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step9741 : Forces 15 137 12 [1,3,0,6,0,0,8,0,10,9,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step4455 : Forces 15 137 11 [1,3,0,6,0,0,8,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9736⟩, True.intro⟩, step9737⟩, step9738⟩, True.intro⟩, step9739⟩, True.intro⟩, True.intro⟩, step9740⟩, step9741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4456 : Forces 15 137 11 [1,3,0,6,0,0,8,0,0,9,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc5195ca41c9a2394834518828c2),(1,p 0xe9cc59754941c89e314824418820c2)] ?_
  decide +kernel

theorem step4457 : Forces 15 137 11 [1,3,0,6,0,0,8,0,0,9,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cb51754a41c99e39482c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step2199 : Forces 15 137 10 [1,3,0,6,0,0,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4451⟩, True.intro⟩, step4452⟩, step4453⟩, True.intro⟩, step4454⟩, step4455⟩, True.intro⟩, step4456⟩, step4457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2200 : Forces 15 137 10 [1,3,0,6,0,0,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595ca41c9a2394834518828c2),(1,p 0x3a73165d754941c89e314824418820c2)] ?_
  decide +kernel

theorem step2201 : Forces 15 137 10 [1,3,0,6,0,0,8,0,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(417,p 0x1d75954a41c9a239482c518828c2),(416,p 0x1d75754a41c99e39482c518828c2),(417,p 0x1d5d554941c89e314824418820c2),(417,p 0x154c8420318c)] ?_
  decide +kernel

theorem step2202 : Forces 15 137 10 [1,3,0,6,0,0,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a9a2394834518828c2),(2,p 0x75d5d729282689e314824418820c2),(2,p 0x1d5d55494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step2203 : Forces 15 137 10 [1,3,9,6,0,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aebac9694154d11ca40c51852882942),(2,p 0x75d5d729282689e3148),(2,p 0x1d5d55494a089e314a)] ?_
  decide +kernel

theorem step2204 : Forces 15 137 10 [1,3,0,6,9,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 204 [(1,p 0x3aebac969415549314498834618830c2),(2,p 0x3aebac9694154c8314418834518828c2),(13,p 0x3aebac9694154c8314398834518828c2),(2,p 0x3aeb2b9494154c831439882c518828c2),(1,p 0x3aeaeb94941344731431882c518828c2),(1,p 0x3adaea94941344731431882c518828c2),(1,p 0x3adaea949413447314318824418820c2)] ?_
  decide +kernel

theorem step4458 : Forces 15 137 11 [1,3,0,6,0,9,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e622394834518828c2),(2,p 0x3aeaeb94941320e61e314824418820c2),(2,p 0xeaeaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step4459 : Forces 15 137 11 [1,3,10,6,0,9,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d64b4a0a9273111ca40c51852882942),(2,p 0x3aeaeb94941320e61e3148),(2,p 0xeaeaaa4a50447398314a)] ?_
  decide +kernel

theorem step4460 : Forces 15 137 11 [1,3,0,6,10,9,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1d75d64b4a0a92730939441c834618830c2),(2,p 0x1d75d64b4a0a92730839439c834518828c2),(1,p 0x1d75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step4461 : Forces 15 137 11 [1,3,0,6,0,9,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step4462 : Forces 15 137 11 [1,3,0,6,0,9,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0x1d75d394918a41728e626414834618830c2),(1,p 0x1d75d394918a41528e626414834618830c2),(1,p 0x1d75d354916a41528e626414834618830c2),(4,p 0x1d757294914a41320e61a314824418820c2),(2,p 0x1d6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step9742 : Forces 15 137 12 [1,3,0,6,0,9,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9743 : Forces 15 137 12 [1,3,11,6,0,9,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0xeba72d464b4a0a9273111ca40c51852882942),(270,p 0x7592d6a2a5250448398314a),(270,p 0x1d2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step9744 : Forces 15 137 12 [1,3,0,6,11,9,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step9745 : Forces 15 137 12 [1,3,0,6,0,9,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xeba72d464b4a0524e292622414834518828c2),(1,p 0x75d2d6a2a525025271a314824418820c2)] ?_
  decide +kernel

theorem step18694 : Forces 15 137 13 [1,3,0,6,0,9,0,8,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18695 : Forces 15 137 13 [1,3,12,6,0,9,0,8,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step18696 : Forces 15 137 13 [1,3,0,6,12,9,0,8,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step18697 : Forces 15 137 13 [1,3,0,6,0,9,12,8,11,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step18698 : Forces 15 137 13 [1,3,0,6,0,9,0,8,11,10,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step18699 : Forces 15 137 13 [1,3,0,6,0,9,0,8,11,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step9746 : Forces 15 137 12 [1,3,0,6,0,9,0,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18695⟩, True.intro⟩, step18696⟩, True.intro⟩, step18697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18698⟩, step18699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9747 : Forces 15 137 12 [1,3,0,6,0,9,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0x74e62cb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step18700 : Forces 15 137 13 [1,3,0,6,0,9,0,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18701 : Forces 15 137 13 [1,3,12,6,0,9,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18702 : Forces 15 137 13 [1,3,0,6,12,9,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29182 : Forces 15 137 14 [1,3,0,6,0,9,12,8,0,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29183 : Forces 15 137 14 [1,3,13,6,0,9,12,8,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29184 : Forces 15 137 14 [1,3,0,6,13,9,12,8,0,10,0,11,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step29185 : Forces 15 137 14 [1,3,0,6,0,9,12,8,13,10,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29186 : Forces 15 137 14 [1,3,0,6,0,9,12,8,0,10,13,11,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step18703 : Forces 15 137 13 [1,3,0,6,0,9,12,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step29182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29183⟩, True.intro⟩, step29184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29185⟩, True.intro⟩, step29186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29187 : Forces 15 137 14 [1,3,0,6,0,9,0,8,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29188 : Forces 15 137 14 [1,3,13,6,0,9,0,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29189 : Forces 15 137 14 [1,3,0,6,13,9,0,8,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step29190 : Forces 15 137 14 [1,3,0,6,0,9,13,8,12,10,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step29191 : Forces 15 137 14 [1,3,0,6,0,9,0,8,12,10,13,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0x1528e622394834618830c2),(527,p 0x1320e61e314824418820c2),(526,p 0xe738529418c6)] ?_
  decide +kernel

theorem step18704 : Forces 15 137 13 [1,3,0,6,0,9,0,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step29187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29188⟩, True.intro⟩, step29189⟩, True.intro⟩, step29190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18705 : Forces 15 137 13 [1,3,0,6,0,9,0,8,0,10,12,11,5,2] [] Required := by
  refine priced 10003 [(164,p 0xe96941528e626414834618830c2),(164,p 0xc96941524e622394834518828c2),(164,p 0xc96941524e61e394834518828c2),(273,p 0xb94941524e61e39482c518828c2),(55,p 0xb94941524e61e394824418820c2),(328,p 0xa94941320e61a314824418820c2),(163,p 0x94a439ce)] ?_
  decide +kernel

theorem step9748 : Forces 15 137 12 [1,3,0,6,0,9,0,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step18700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18701⟩, True.intro⟩, step18702⟩, True.intro⟩, step18703⟩, True.intro⟩, step18704⟩, True.intro⟩, step18705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4463 : Forces 15 137 11 [1,3,0,6,0,9,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step9742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9743⟩, True.intro⟩, step9744⟩, True.intro⟩, step9745⟩, True.intro⟩, step9746⟩, True.intro⟩, step9747⟩, step9748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4464 : Forces 15 137 11 [1,3,0,6,0,9,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac96941524e622394834518828c2),(1,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step9749 : Forces 15 137 12 [1,3,0,6,0,9,0,8,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9750 : Forces 15 137 12 [1,3,11,6,0,9,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9751 : Forces 15 137 12 [1,3,0,6,11,9,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step9752 : Forces 15 137 12 [1,3,0,6,0,9,11,8,0,0,0,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0x75d64b4a0524e29262241482c518828c2),(953,p 0x3abaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step9753 : Forces 15 137 12 [1,3,0,6,0,9,0,8,11,0,0,10,5,2] [] Required := by
  refine priced 9997 [(238,p 0x75d394918a41528e626414834618830c2),(238,p 0x75d394916a41528e626414834618830c2),(714,p 0x757294914a41320e61a314824418820c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step18706 : Forces 15 137 13 [1,3,0,6,0,9,0,8,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18707 : Forces 15 137 13 [1,3,12,6,0,9,0,8,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18708 : Forces 15 137 13 [1,3,0,6,12,9,0,8,0,11,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step18709 : Forces 15 137 13 [1,3,0,6,0,9,12,8,0,11,0,10,5,2] [] Required := by
  refine priced 10005 [(455,p 0x3a72d464b4a0524e292622414834518828c2),(454,p 0x1d316a2a525025271e314824418820c2),(455,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step29192 : Forces 15 137 14 [1,3,0,6,0,9,0,8,12,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29193 : Forces 15 137 14 [1,3,13,6,0,9,0,8,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29194 : Forces 15 137 14 [1,3,0,6,13,9,0,8,12,11,0,10,5,2] [] Required := by
  refine priced 9995 [(312,p 0x1d396a18b48b5a0a94730839441c834618830c2),(313,p 0x1d396a18b48b5a0a92730839439c834518828c2),(312,p 0xe9cb50c5a4a92730839439c834518828c2)] ?_
  decide +kernel

theorem step35670 : Forces 15 137 15 [1,3,0,6,0,9,13,8,12,11,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35671 : Forces 15 137 15 [1,3,14,6,0,9,13,8,12,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35672 : Forces 15 137 15 [1,3,0,6,14,9,13,8,12,11,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step35673 : Forces 15 137 15 [1,3,0,6,0,9,13,8,12,11,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step29195 : Forces 15 137 14 [1,3,0,6,0,9,13,8,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step35670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35671⟩, True.intro⟩, step35672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29196 : Forces 15 137 14 [1,3,0,6,0,9,0,8,12,11,13,10,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step18710 : Forces 15 137 13 [1,3,0,6,0,9,0,8,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step29192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29193⟩, True.intro⟩, step29194⟩, True.intro⟩, step29195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18711 : Forces 15 137 13 [1,3,0,6,0,9,0,8,0,11,12,10,5,2] [] Required := by
  refine priced 10003 [(164,p 0xe96941528e626414834618830c2),(164,p 0xc96941524e622394834518828c2),(164,p 0xc96941524e61e394834518828c2),(273,p 0xb94941524e61e39482c518828c2),(55,p 0xb94941524e61e394824418820c2),(328,p 0xa94941320e61a314824418820c2),(163,p 0x94a439ce)] ?_
  decide +kernel

theorem step9754 : Forces 15 137 12 [1,3,0,6,0,9,0,8,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step18706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18707⟩, True.intro⟩, step18708⟩, True.intro⟩, step18709⟩, True.intro⟩, step18710⟩, True.intro⟩, step18711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9755 : Forces 15 137 12 [1,3,0,6,0,9,0,8,0,0,11,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step4465 : Forces 15 137 11 [1,3,0,6,0,9,0,8,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step9749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9750⟩, True.intro⟩, step9751⟩, True.intro⟩, step9752⟩, True.intro⟩, step9753⟩, step9754⟩, step9755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2205 : Forces 15 137 10 [1,3,0,6,0,9,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4459⟩, True.intro⟩, step4460⟩, True.intro⟩, step4461⟩, True.intro⟩, step4462⟩, step4463⟩, step4464⟩, step4465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2206 : Forces 15 137 10 [1,3,0,6,0,0,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3aebab96940a49c9a239482c518828c2),(666,p 0x3aeaea94940a49c89e314824418820c2)] ?_
  decide +kernel

theorem step4466 : Forces 15 137 11 [1,3,0,6,0,0,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a9a2394834518828c2),(2,p 0x3aeae5a9229482689e314824418820c2),(2,p 0x75754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step4467 : Forces 15 137 11 [1,3,10,6,0,0,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154d11ca40c51852882942),(2,p 0x3aeae5a9229482689e3148),(2,p 0x75754a52489e314a)] ?_
  decide +kernel

theorem step4468 : Forces 15 137 11 [1,3,0,6,10,0,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(69,p 0x1d75d314916a4154c9314418834618830c2),(137,p 0x1d75d314916a4154c8314418834518828c2),(574,p 0x1d75d314916a4154c8314398834518828c2),(137,p 0x1d7592d4914a4154c831439882c518828c2),(92,p 0x1d757294914a41344731431882c518828c2)] ?_
  decide +kernel

theorem step4469 : Forces 15 137 11 [1,3,0,6,0,10,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0x1d75d394918a41728e626414834618830c2),(1,p 0x1d75d394918a41528e626414834618830c2),(1,p 0x1d75d354916a41528e626414834618830c2),(4,p 0x1d757294914a41320e61a314824418820c2),(2,p 0x1d6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step9756 : Forces 15 137 12 [1,3,0,6,0,0,10,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c9a2394834518828c2),(2,p 0xebab96a48a52089e314824418820c2),(2,p 0x1d5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step9757 : Forces 15 137 12 [1,3,11,6,0,0,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step9758 : Forces 15 137 12 [1,3,0,6,11,0,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step9759 : Forces 15 137 12 [1,3,0,6,0,11,10,8,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step9760 : Forces 15 137 12 [1,3,0,6,0,0,10,8,9,11,0,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x75d396a18b48b5a09a239482c518828c2),(208,p 0x75d356a16b48b5a09a239482c518828c2),(417,p 0x1d64b5a889a314824418820c2),(417,p 0xc630318c)] ?_
  decide +kernel

theorem step9761 : Forces 15 137 12 [1,3,0,6,0,0,10,8,9,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a40a51c9a2394834518828c2),(1,p 0x74e62cb96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step9762 : Forces 15 137 12 [1,3,0,6,0,0,10,8,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4470 : Forces 15 137 11 [1,3,0,6,0,0,10,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9757⟩, True.intro⟩, step9758⟩, step9759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9760⟩, step9761⟩, step9762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9763 : Forces 15 137 12 [1,3,0,6,0,0,0,8,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a9a2394834518828c2),(2,p 0xeba5ad42d692689e314824418820c2),(2,p 0x74b5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step9764 : Forces 15 137 12 [1,3,11,6,0,0,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step9765 : Forces 15 137 12 [1,3,0,6,11,0,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step9766 : Forces 15 137 12 [1,3,0,6,0,11,0,8,9,10,0,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0xeba72d4396918b41728e626414834618830c2),(167,p 0xeba72d4396918b41528e622414834618830c2),(667,p 0x3ad96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step9767 : Forces 15 137 12 [1,3,0,6,0,0,11,8,9,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step9768 : Forces 15 137 12 [1,3,0,6,0,0,0,8,9,10,11,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x74e62c731439892aaa6414834618830c2),(164,p 0x74e62c731431892a9a2394834518828c2),(164,p 0x74e62c731431892a99e394834518828c2),(164,p 0x3a7316398a2a99e39482c518828c2),(109,p 0x3a7316318a2a99e39482c518828c2),(55,p 0x3a7316318a2a99e394824418820c2),(328,p 0x1d398b2689a314824418820c2),(163,p 0x318c1e318c)] ?_
  decide +kernel

theorem step18712 : Forces 15 137 13 [1,3,0,6,0,0,0,8,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step18713 : Forces 15 137 13 [1,3,12,6,0,0,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18714 : Forces 15 137 13 [1,3,0,6,12,0,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29197 : Forces 15 137 14 [1,3,0,6,0,12,0,8,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29198 : Forces 15 137 14 [1,3,13,6,0,12,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29199 : Forces 15 137 14 [1,3,0,6,13,12,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35674 : Forces 15 137 15 [1,3,0,6,0,12,13,8,9,10,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35675 : Forces 15 137 15 [1,3,14,6,0,12,13,8,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35676 : Forces 15 137 15 [1,3,0,6,14,12,13,8,9,10,0,11,5,2] [] Required := by
  refine priced 10002 [(625,p 0xe9cb50e5a462d034618830c2),(417,p 0x325ad424418820c2)] ?_
  decide +kernel

theorem step35677 : Forces 15 137 15 [1,3,0,6,0,12,13,8,9,10,14,11,5,2] [] Required := by
  refine collision 6 9 10 13 30 ?_
  decide +kernel

theorem step29200 : Forces 15 137 14 [1,3,0,6,0,12,13,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step35674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35675⟩, True.intro⟩, step35676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29201 : Forces 15 137 14 [1,3,0,6,0,12,0,8,9,10,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18715 : Forces 15 137 13 [1,3,0,6,0,12,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step29197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29198⟩, True.intro⟩, step29199⟩, True.intro⟩, step29200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29202 : Forces 15 137 14 [1,3,0,6,0,0,12,8,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29203 : Forces 15 137 14 [1,3,13,6,0,0,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29204 : Forces 15 137 14 [1,3,0,6,13,0,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35678 : Forces 15 137 15 [1,3,0,6,0,13,12,8,9,10,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35679 : Forces 15 137 15 [1,3,14,6,0,13,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35680 : Forces 15 137 15 [1,3,0,6,14,13,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step35681 : Forces 15 137 15 [1,3,0,6,0,13,12,8,9,10,14,11,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step29205 : Forces 15 137 14 [1,3,0,6,0,13,12,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step35678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35679⟩, True.intro⟩, step35680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29206 : Forces 15 137 14 [1,3,0,6,0,0,12,8,9,10,13,11,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step18716 : Forces 15 137 13 [1,3,0,6,0,0,12,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step29202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29203⟩, True.intro⟩, step29204⟩, step29205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18717 : Forces 15 137 13 [1,3,0,6,0,0,0,8,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step9769 : Forces 15 137 12 [1,3,0,6,0,0,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step18712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18713⟩, True.intro⟩, step18714⟩, step18715⟩, step18716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4471 : Forces 15 137 11 [1,3,0,6,0,0,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step9763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9764⟩, True.intro⟩, step9765⟩, step9766⟩, step9767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9768⟩, step9769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4472 : Forces 15 137 11 [1,3,0,6,0,0,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62922d482a9a2394834518828c2),(1,p 0x1d398b2e5a9229482689e314824418820c2)] ?_
  decide +kernel

theorem step4473 : Forces 15 137 11 [1,3,0,6,0,0,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step2207 : Forces 15 137 10 [1,3,0,6,0,0,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4467⟩, True.intro⟩, step4468⟩, step4469⟩, step4470⟩, True.intro⟩, True.intro⟩, step4471⟩, step4472⟩, step4473⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
