import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5186 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,9,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a7316398a32baa49cc44f34518828c2),(2,p 0x1d398b2eaa641cc3cd24418820c2),(2,p 0x398c2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11751 : Forces 15 137 12 [1,3,10,0,0,6,0,0,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195d524e62278c41852082902),(2,p 0xe9cc59755320e61e68841842082102),(2,p 0x1cc6154d11ce61a2108)] ?_
  decide +kernel

theorem step11752 : Forces 15 137 12 [1,3,10,11,0,6,0,0,0,9,8,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0xe9cc58e628eaeb9473111ca40c51862883142),(513,p 0xe9cc58e628caea9273111ca40c51852882942),(257,p 0x1d398b18c51755120e61a3148)] ?_
  decide +kernel

theorem step11753 : Forces 15 137 12 [1,3,10,0,11,6,0,0,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step11754 : Forces 15 137 12 [1,3,10,0,0,6,11,0,0,9,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step21731 : Forces 15 137 13 [1,3,10,0,0,6,0,11,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step21732 : Forces 15 137 13 [1,3,10,12,0,6,0,11,0,9,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731464b4a0a9473111ca40c51862883142),(1,p 0x74e62cb94941120e61a2948)] ?_
  decide +kernel

theorem step21733 : Forces 15 137 13 [1,3,10,0,12,6,0,11,0,9,8,0,5,2] [] Required := by
  refine priced 10002 [(968,p 0x74e62c73145cb4a0992730839468c41852082902),(322,p 0x1d318b2a4a504473982108),(1291,p 0x94a439ce)] ?_
  decide +kernel

theorem step21734 : Forces 15 137 13 [1,3,10,0,0,6,12,11,0,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step21735 : Forces 15 137 13 [1,3,10,0,0,6,0,11,12,9,8,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21736 : Forces 15 137 13 [1,3,10,0,0,6,0,11,0,9,8,12,5,2] [] Required := by
  refine collision 9 11 11 13 17 ?_
  decide +kernel

theorem step11755 : Forces 15 137 12 [1,3,10,0,0,6,0,11,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step21731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21732⟩, step21733⟩, True.intro⟩, step21734⟩, True.intro⟩, step21735⟩, True.intro⟩, True.intro⟩, step21736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11756 : Forces 15 137 12 [1,3,10,0,0,6,0,0,11,9,8,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0xe9cc58e62873125d728e62278c41862083102),(323,p 0x74e62c631455320e61e58841842082102),(322,p 0x44739c294a)] ?_
  decide +kernel

theorem step11757 : Forces 15 137 12 [1,3,10,0,0,6,0,0,0,9,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e62278c41852082902),(2,p 0x1755320e61e68841842082102),(2,p 0x154d11ce61a2108)] ?_
  decide +kernel

theorem step5187 : Forces 15 137 11 [1,3,10,0,0,6,0,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step11751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11752⟩, step11753⟩, True.intro⟩, step11754⟩, step11755⟩, step11756⟩, True.intro⟩, True.intro⟩, step11757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5188 : Forces 15 137 11 [1,3,0,10,0,6,0,0,0,9,8,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x1d398b1cc5195d524e622394834518828c2),(370,p 0x1d398b18c51755320e61e314824418820c2),(370,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step5189 : Forces 15 137 11 [1,3,0,0,10,6,0,0,0,9,8,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x1d398b1cc51d5d728e612728f34618830c2),(586,p 0x1d398b1cc5195d524e610728f34518828c2),(126,p 0x1d398b1cc5175d320e610728d2c418820c2),(83,p 0x1d398b1cc51755320e610728d24418820c2),(251,p 0x318c2689e39cc1c318818c2)] ?_
  decide +kernel

theorem step11758 : Forces 15 137 12 [1,3,0,0,0,6,10,0,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step11759 : Forces 15 137 12 [1,3,11,0,0,6,10,0,0,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6132108162108)] ?_
  decide +kernel

theorem step11760 : Forces 15 137 12 [1,3,0,11,0,6,10,0,0,9,8,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11761 : Forces 15 137 12 [1,3,0,0,11,6,10,0,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step21737 : Forces 15 137 13 [1,3,0,0,0,6,10,11,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(2,p 0x3a73165ca4a04a4e3cd24418820c2),(2,p 0x398c2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21738 : Forces 15 137 13 [1,3,12,0,0,6,10,11,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step21739 : Forces 15 137 13 [1,3,0,12,0,6,10,11,0,9,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step21740 : Forces 15 137 13 [1,3,0,0,12,6,10,11,0,9,8,0,5,2] [] Required := by
  refine priced 9999 [(217,p 0x74e62c731474b4a05a4e2d2612929134618830c2),(435,p 0x3a7316398a325a50292712930f34518828c2),(290,p 0x1d398b1cc517292812938d24418820c2),(435,p 0x318c1294891c318818c2)] ?_
  decide +kernel

theorem step21741 : Forces 15 137 13 [1,3,0,0,0,6,10,11,12,9,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step21742 : Forces 15 137 13 [1,3,0,0,0,6,10,11,0,9,8,12,5,2] [] Required := by
  refine collision 9 11 11 13 17 ?_
  decide +kernel

theorem step11762 : Forces 15 137 12 [1,3,0,0,0,6,10,11,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step21737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21738⟩, step21739⟩, step21740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21741⟩, True.intro⟩, True.intro⟩, step21742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11763 : Forces 15 137 12 [1,3,0,0,0,6,10,0,11,9,8,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11764 : Forces 15 137 12 [1,3,0,0,0,6,10,0,0,9,8,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5190 : Forces 15 137 11 [1,3,0,0,0,6,10,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step11758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11759⟩, step11760⟩, step11761⟩, True.intro⟩, True.intro⟩, step11762⟩, step11763⟩, True.intro⟩, True.intro⟩, step11764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11765 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d282a49cc44f34518828c2),(2,p 0xe9cc59729282641cc3cd24418820c2),(2,p 0x1cc61525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step21743 : Forces 15 137 13 [1,3,11,0,0,6,0,10,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step21744 : Forces 15 137 13 [1,3,11,12,0,6,0,10,0,9,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731464b4a0a9473111ca40c51862883142),(1,p 0x74e62cb94941120e61a2948)] ?_
  decide +kernel

theorem step31045 : Forces 15 137 14 [1,3,11,0,12,6,0,10,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step31046 : Forces 15 137 14 [1,3,11,13,12,6,0,10,0,9,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step31047 : Forces 15 137 14 [1,3,11,0,12,6,13,10,0,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step31048 : Forces 15 137 14 [1,3,11,0,12,6,0,10,13,9,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31049 : Forces 15 137 14 [1,3,11,0,12,6,0,10,0,9,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step21745 : Forces 15 137 13 [1,3,11,0,12,6,0,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step31045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31046⟩, True.intro⟩, True.intro⟩, step31047⟩, True.intro⟩, step31048⟩, True.intro⟩, True.intro⟩, step31049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31050 : Forces 15 137 14 [1,3,11,0,0,6,12,10,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step31051 : Forces 15 137 14 [1,3,11,13,0,6,12,10,0,9,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step31052 : Forces 15 137 14 [1,3,11,0,13,6,12,10,0,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step31053 : Forces 15 137 14 [1,3,11,0,0,6,12,10,13,9,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step31054 : Forces 15 137 14 [1,3,11,0,0,6,12,10,0,9,8,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step21746 : Forces 15 137 13 [1,3,11,0,0,6,12,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step31050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31051⟩, step31052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31053⟩, True.intro⟩, True.intro⟩, step31054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21747 : Forces 15 137 13 [1,3,11,0,0,6,0,10,12,9,8,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21748 : Forces 15 137 13 [1,3,11,0,0,6,0,10,0,9,8,12,5,2] [] Required := by
  refine collision 9 11 11 13 17 ?_
  decide +kernel

theorem step11766 : Forces 15 137 12 [1,3,11,0,0,6,0,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step21743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21744⟩, step21745⟩, True.intro⟩, step21746⟩, True.intro⟩, step21747⟩, True.intro⟩, True.intro⟩, step21748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11767 : Forces 15 137 12 [1,3,0,11,0,6,0,10,0,9,8,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step11768 : Forces 15 137 12 [1,3,0,0,11,6,0,10,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step11769 : Forces 15 137 12 [1,3,0,0,0,6,11,10,0,9,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step11770 : Forces 15 137 12 [1,3,0,0,0,6,0,10,11,9,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628731231882e51cc4cf34618830c2),(1,p 0x3a7316318a2649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step11771 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,9,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5191 : Forces 15 137 11 [1,3,0,0,0,6,0,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step11765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11766⟩, step11767⟩, step11768⟩, True.intro⟩, step11769⟩, True.intro⟩, step11770⟩, True.intro⟩, True.intro⟩, step11771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5192 : Forces 15 137 11 [1,3,0,0,0,6,0,0,10,9,8,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5193 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,9,8,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step2362 : Forces 15 137 10 [1,3,0,0,0,6,0,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step5186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5187⟩, step5188⟩, step5189⟩, True.intro⟩, step5190⟩, step5191⟩, step5192⟩, True.intro⟩, True.intro⟩, step5193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2363 : Forces 15 137 10 [1,3,0,0,0,6,0,0,0,0,8,9,5,2] [] Required := by
  refine priced 9 [(1,p 0xcaeaa641cc3cd24418820c2),(1,p 0xbaa9a239cc34d1c318818c2)] ?_
  decide +kernel

theorem step2364 : Forces 15 137 10 [1,3,0,0,0,6,0,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb2baa49cc44f34518828c2),(2,p 0x3abaeaa641cc3cd24418820c2),(2,p 0x2eaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2365 : Forces 15 137 10 [1,3,9,0,0,6,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

end Pure15L137
