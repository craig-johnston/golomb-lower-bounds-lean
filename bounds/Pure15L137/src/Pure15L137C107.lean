import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11170 : Forces 15 137 12 [1,3,0,0,10,6,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20794 : Forces 15 137 13 [1,3,11,0,10,6,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step20795 : Forces 15 137 13 [1,3,11,12,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step20796 : Forces 15 137 13 [1,3,11,0,10,6,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step20797 : Forces 15 137 13 [1,3,11,0,10,6,0,8,12,9,0,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x75d396a18b48b5a0a94730839478c41862083102),(689,p 0xeae5ad44473982108),(345,p 0x3ab96b50739c2108),(345,p 0x5ad6)] ?_
  decide +kernel

theorem step20798 : Forces 15 137 13 [1,3,11,0,10,6,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62c731464b4a0a92730839478c41862083102),(2308,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step20799 : Forces 15 137 13 [1,3,11,0,10,6,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 9998 [(588,p 0x3a72d464b4a0a92730839478c41862083102),(588,p 0x172d6a2a4a503c73982108),(1177,p 0xb5ac4a523c73982108),(588,p 0x2d6b12948739c2108),(588,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step11171 : Forces 15 137 12 [1,3,11,0,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20795⟩, True.intro⟩, True.intro⟩, step20796⟩, True.intro⟩, step20797⟩, True.intro⟩, step20798⟩, step20799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11172 : Forces 15 137 12 [1,3,0,11,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step11173 : Forces 15 137 12 [1,3,0,0,10,6,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step11174 : Forces 15 137 12 [1,3,0,0,10,6,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step20800 : Forces 15 137 13 [1,3,0,0,10,6,0,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20801 : Forces 15 137 13 [1,3,12,0,10,6,0,8,0,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step20802 : Forces 15 137 13 [1,3,0,12,10,6,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20803 : Forces 15 137 13 [1,3,0,0,10,6,12,8,0,9,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step20804 : Forces 15 137 13 [1,3,0,0,10,6,0,8,12,9,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20805 : Forces 15 137 13 [1,3,0,0,10,6,0,8,0,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11175 : Forces 15 137 12 [1,3,0,0,10,6,0,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step20800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20801⟩, step20802⟩, True.intro⟩, True.intro⟩, step20803⟩, True.intro⟩, step20804⟩, True.intro⟩, True.intro⟩, step20805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11176 : Forces 15 137 12 [1,3,0,0,10,6,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4997 : Forces 15 137 11 [1,3,0,0,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11171⟩, step11172⟩, True.intro⟩, True.intro⟩, step11173⟩, True.intro⟩, step11174⟩, True.intro⟩, step11175⟩, step11176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11177 : Forces 15 137 12 [1,3,0,0,0,6,10,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step11178 : Forces 15 137 12 [1,3,11,0,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 73 [(5,p 0xeba72d45cb4a0524e29262278c41852082902),(1,p 0x3ac96b51525281a48841842082102),(6,p 0xeae5ad45494a06922106),(2,p 0xeae5ad425291a2108)] ?_
  decide +kernel

theorem step20806 : Forces 15 137 13 [1,3,0,11,0,6,10,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step20807 : Forces 15 137 13 [1,3,12,11,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step20808 : Forces 15 137 13 [1,3,0,11,12,6,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step20809 : Forces 15 137 13 [1,3,0,11,0,6,10,8,12,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step20810 : Forces 15 137 13 [1,3,0,11,0,6,10,8,0,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step20811 : Forces 15 137 13 [1,3,0,11,0,6,10,8,0,9,0,12,5,2] [] Required := by
  refine priced 10005 [(455,p 0x3a72d45cb4a0524e292622414834518828c2),(909,p 0x3a62d454a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step11179 : Forces 15 137 12 [1,3,0,11,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20807⟩, True.intro⟩, step20808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20809⟩, True.intro⟩, step20810⟩, step20811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11180 : Forces 15 137 12 [1,3,0,0,11,6,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step11181 : Forces 15 137 12 [1,3,0,0,0,6,10,8,11,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step20812 : Forces 15 137 13 [1,3,0,0,0,6,10,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(2,p 0x3a73165ca4a04a4e3cd24418820c2),(2,p 0x398c2a4a503491c318818c2)] ?_
  decide +kernel

theorem step20813 : Forces 15 137 13 [1,3,12,0,0,6,10,8,0,9,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step20814 : Forces 15 137 13 [1,3,0,12,0,6,10,8,0,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step20815 : Forces 15 137 13 [1,3,0,0,12,6,10,8,0,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step20816 : Forces 15 137 13 [1,3,0,0,0,6,10,8,12,9,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20817 : Forces 15 137 13 [1,3,0,0,0,6,10,8,0,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c4a4c44f34518828c2),(2,p 0x5ca4a04a4e3cd24418820c2),(2,p 0x2a4a503491c318818c2)] ?_
  decide +kernel

theorem step11182 : Forces 15 137 12 [1,3,0,0,0,6,10,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step20812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20813⟩, step20814⟩, step20815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20816⟩, True.intro⟩, True.intro⟩, step20817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11183 : Forces 15 137 12 [1,3,0,0,0,6,10,8,0,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4998 : Forces 15 137 11 [1,3,0,0,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11178⟩, step11179⟩, step11180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11181⟩, True.intro⟩, step11182⟩, step11183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11184 : Forces 15 137 12 [1,3,0,0,0,6,0,8,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step20818 : Forces 15 137 13 [1,3,11,0,0,6,0,8,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step20819 : Forces 15 137 13 [1,3,11,12,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step20820 : Forces 15 137 13 [1,3,11,0,12,6,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step20821 : Forces 15 137 13 [1,3,11,0,0,6,12,8,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step20822 : Forces 15 137 13 [1,3,11,0,0,6,0,8,10,9,12,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step20823 : Forces 15 137 13 [1,3,11,0,0,6,0,8,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11185 : Forces 15 137 12 [1,3,11,0,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20819⟩, step20820⟩, True.intro⟩, step20821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20822⟩, step20823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20824 : Forces 15 137 13 [1,3,0,11,0,6,0,8,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20825 : Forces 15 137 13 [1,3,12,11,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step20826 : Forces 15 137 13 [1,3,0,11,12,6,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step20827 : Forces 15 137 13 [1,3,0,11,0,6,12,8,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step20828 : Forces 15 137 13 [1,3,0,11,0,6,0,8,10,9,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step20829 : Forces 15 137 13 [1,3,0,11,0,6,0,8,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11186 : Forces 15 137 12 [1,3,0,11,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20825⟩, True.intro⟩, step20826⟩, True.intro⟩, step20827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20828⟩, step20829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11187 : Forces 15 137 12 [1,3,0,0,11,6,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step11188 : Forces 15 137 12 [1,3,0,0,0,6,11,8,10,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step11189 : Forces 15 137 12 [1,3,0,0,0,6,0,8,10,9,11,0,5,2] [] Required := by
  refine priced 100 [(1,p 0xe9cc58e628731239882e59cc4d13c618830c2),(5,p 0xe9cc58e628731239882e59cc4cf34618830c2),(1,p 0x74e62c731431892e59cc4cf34618830c2)] ?_
  decide +kernel

theorem step11190 : Forces 15 137 12 [1,3,0,0,0,6,0,8,10,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4999 : Forces 15 137 11 [1,3,0,0,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11185⟩, step11186⟩, step11187⟩, True.intro⟩, step11188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11189⟩, step11190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11191 : Forces 15 137 12 [1,3,0,0,0,6,0,8,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d282a49cc44f34518828c2),(2,p 0xe9cc59729282641cc3cd24418820c2),(2,p 0x1cc61525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step20830 : Forces 15 137 13 [1,3,11,0,0,6,0,8,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step20831 : Forces 15 137 13 [1,3,11,12,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(435,p 0x74e62cb94941120e61a3148),(869,p 0x74c62ca94941120e61a2948)] ?_
  decide +kernel

theorem step30528 : Forces 15 137 14 [1,3,11,0,12,6,0,8,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step30529 : Forces 15 137 14 [1,3,11,13,12,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step30530 : Forces 15 137 14 [1,3,11,0,12,6,13,8,0,9,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step30531 : Forces 15 137 14 [1,3,11,0,12,6,0,8,13,9,10,0,5,2] [] Required := by
  refine priced 10000 [(462,p 0x3a7316398a1cc48e620b94730939478c41862083102),(307,p 0x1d398b1cc50c624b94730939478c41862083102)] ?_
  decide +kernel

theorem step30532 : Forces 15 137 14 [1,3,11,0,12,6,0,8,0,9,10,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20832 : Forces 15 137 13 [1,3,11,0,12,6,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step30528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30529⟩, True.intro⟩, True.intro⟩, step30530⟩, True.intro⟩, step30531⟩, True.intro⟩, True.intro⟩, step30532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30533 : Forces 15 137 14 [1,3,11,0,0,6,12,8,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step30534 : Forces 15 137 14 [1,3,11,13,0,6,12,8,0,9,10,0,5,2] [] Required := by
  refine priced 10003 [(444,p 0x3a7316398a325a502d271493111ca40c51862883142),(223,p 0x3a7316398a2e5a5029271293111ca40c51852882942),(889,p 0x3a63165494a0314a)] ?_
  decide +kernel

theorem step30535 : Forces 15 137 14 [1,3,11,0,13,6,12,8,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step30536 : Forces 15 137 14 [1,3,11,0,0,6,12,8,13,9,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step30537 : Forces 15 137 14 [1,3,11,0,0,6,12,8,0,9,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step20833 : Forces 15 137 13 [1,3,11,0,0,6,12,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step30533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30534⟩, step30535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30536⟩, True.intro⟩, True.intro⟩, step30537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20834 : Forces 15 137 13 [1,3,11,0,0,6,0,8,12,9,10,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step20835 : Forces 15 137 13 [1,3,11,0,0,6,0,8,0,9,10,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step11192 : Forces 15 137 12 [1,3,11,0,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step20830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20831⟩, step20832⟩, True.intro⟩, step20833⟩, True.intro⟩, step20834⟩, True.intro⟩, True.intro⟩, step20835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11193 : Forces 15 137 12 [1,3,0,11,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step20836 : Forces 15 137 13 [1,3,0,0,11,6,0,8,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step30538 : Forces 15 137 14 [1,3,12,0,11,6,0,8,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step30539 : Forces 15 137 14 [1,3,12,13,11,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step30540 : Forces 15 137 14 [1,3,12,0,11,6,13,8,0,9,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step30541 : Forces 15 137 14 [1,3,12,0,11,6,0,8,13,9,10,0,5,2] [] Required := by
  refine priced 10000 [(462,p 0x3a7316398a1cc48e620b94730939478c41862083102),(307,p 0x1d398b1cc50c624b94730939478c41862083102)] ?_
  decide +kernel

theorem step30542 : Forces 15 137 14 [1,3,12,0,11,6,0,8,0,9,10,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0a92730839478c41852082902),(2,p 0x5ca4a0990730739468841842082102),(2,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step20837 : Forces 15 137 13 [1,3,12,0,11,6,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step30538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30539⟩, True.intro⟩, True.intro⟩, step30540⟩, True.intro⟩, step30541⟩, True.intro⟩, True.intro⟩, step30542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20838 : Forces 15 137 13 [1,3,0,12,11,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step30543 : Forces 15 137 14 [1,3,0,0,11,6,12,8,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a7316398a325a50292712930f34518828c2),(2,p 0xe9cc597292812938d24418820c2),(2,p 0xe630a9294091c318818c2)] ?_
  decide +kernel

theorem step30544 : Forces 15 137 14 [1,3,13,0,11,6,12,8,0,9,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step30545 : Forces 15 137 14 [1,3,0,13,11,6,12,8,0,9,10,0,5,2] [] Required := by
  refine priced 10002 [(870,p 0xe9cc58e628c96940a49c4a4c34518828c2),(434,p 0x398c2a4a501c318818c2)] ?_
  decide +kernel

theorem step30546 : Forces 15 137 14 [1,3,0,0,11,6,12,8,13,9,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c48f34518828c2),(2,p 0xe9cc58d24418820c2),(2,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step30547 : Forces 15 137 14 [1,3,0,0,11,6,12,8,0,9,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step20839 : Forces 15 137 13 [1,3,0,0,11,6,12,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step30543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30544⟩, step30545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30546⟩, True.intro⟩, True.intro⟩, step30547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20840 : Forces 15 137 13 [1,3,0,0,11,6,0,8,12,9,10,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20841 : Forces 15 137 13 [1,3,0,0,11,6,0,8,0,9,10,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step11194 : Forces 15 137 12 [1,3,0,0,11,6,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step20836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20837⟩, step20838⟩, True.intro⟩, True.intro⟩, step20839⟩, True.intro⟩, step20840⟩, True.intro⟩, True.intro⟩, step20841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11195 : Forces 15 137 12 [1,3,0,0,0,6,11,8,0,9,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step11196 : Forces 15 137 12 [1,3,0,0,0,6,0,8,11,9,10,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step11197 : Forces 15 137 12 [1,3,0,0,0,6,0,8,0,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5000 : Forces 15 137 11 [1,3,0,0,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step11191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11192⟩, step11193⟩, step11194⟩, True.intro⟩, step11195⟩, True.intro⟩, step11196⟩, True.intro⟩, True.intro⟩, step11197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11198 : Forces 15 137 12 [1,3,0,0,0,6,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step11199 : Forces 15 137 12 [1,3,11,0,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step20842 : Forces 15 137 13 [1,3,0,11,0,6,0,8,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20843 : Forces 15 137 13 [1,3,12,11,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20844 : Forces 15 137 13 [1,3,0,11,12,6,0,8,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(341,p 0x3a72d464b4a0a94730939441c834618830c2),(114,p 0x3a72d464b4a0a92730839439c834618830c2),(340,p 0x3a72d464b4a0a92730839439c834518828c2),(114,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step30548 : Forces 15 137 14 [1,3,0,11,0,6,12,8,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30549 : Forces 15 137 14 [1,3,13,11,0,6,12,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30550 : Forces 15 137 14 [1,3,0,11,13,6,12,8,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step36180 : Forces 15 137 15 [1,3,0,11,0,6,12,8,13,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36181 : Forces 15 137 15 [1,3,14,11,0,6,12,8,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36182 : Forces 15 137 15 [1,3,0,11,14,6,12,8,13,9,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step36183 : Forces 15 137 15 [1,3,0,11,0,6,12,8,13,9,14,10,5,2] [] Required := by
  refine collision 6 9 9 12 33 ?_
  decide +kernel

theorem step30551 : Forces 15 137 14 [1,3,0,11,0,6,12,8,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step36180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36181⟩, True.intro⟩, step36182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30552 : Forces 15 137 14 [1,3,0,11,0,6,12,8,0,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step20845 : Forces 15 137 13 [1,3,0,11,0,6,12,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30549⟩, True.intro⟩, step30550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30551⟩, True.intro⟩, step30552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30553 : Forces 15 137 14 [1,3,0,11,0,6,0,8,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30554 : Forces 15 137 14 [1,3,13,11,0,6,0,8,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30555 : Forces 15 137 14 [1,3,0,11,13,6,0,8,12,9,0,10,5,2] [] Required := by
  refine priced 9997 [(64,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(577,p 0x1d396a1ab48b5a0a94730939441c834618830c2),(64,p 0x1d396a1ab48b5a0a92730839439c834618830c2),(128,p 0xe9cb50c5a45ad04c939841ca34618830c2)] ?_
  decide +kernel

theorem step30556 : Forces 15 137 14 [1,3,0,11,0,6,13,8,12,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30557 : Forces 15 137 14 [1,3,0,11,0,6,0,8,12,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step20846 : Forces 15 137 13 [1,3,0,11,0,6,0,8,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30554⟩, True.intro⟩, step30555⟩, True.intro⟩, step30556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20847 : Forces 15 137 13 [1,3,0,11,0,6,0,8,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11200 : Forces 15 137 12 [1,3,0,11,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step20842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20843⟩, True.intro⟩, step20844⟩, True.intro⟩, step20845⟩, True.intro⟩, step20846⟩, True.intro⟩, step20847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11201 : Forces 15 137 12 [1,3,0,0,11,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step11202 : Forces 15 137 12 [1,3,0,0,0,6,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step20848 : Forces 15 137 13 [1,3,0,0,0,6,0,8,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step20849 : Forces 15 137 13 [1,3,12,0,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step30558 : Forces 15 137 14 [1,3,0,12,0,6,0,8,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30559 : Forces 15 137 14 [1,3,13,12,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30560 : Forces 15 137 14 [1,3,0,12,13,6,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30561 : Forces 15 137 14 [1,3,0,12,0,6,13,8,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step30562 : Forces 15 137 14 [1,3,0,12,0,6,0,8,11,9,13,10,5,2] [] Required := by
  refine collision 7 10 10 13 28 ?_
  decide +kernel

theorem step20850 : Forces 15 137 13 [1,3,0,12,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30559⟩, True.intro⟩, step30560⟩, True.intro⟩, step30561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20851 : Forces 15 137 13 [1,3,0,0,12,6,0,8,11,9,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20852 : Forces 15 137 13 [1,3,0,0,0,6,12,8,11,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20853 : Forces 15 137 13 [1,3,0,0,0,6,0,8,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11203 : Forces 15 137 12 [1,3,0,0,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step20848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20849⟩, step20850⟩, step20851⟩, True.intro⟩, step20852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11204 : Forces 15 137 12 [1,3,0,0,0,6,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5001 : Forces 15 137 11 [1,3,0,0,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step11198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11199⟩, step11200⟩, step11201⟩, True.intro⟩, step11202⟩, True.intro⟩, step11203⟩, True.intro⟩, step11204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5002 : Forces 15 137 11 [1,3,0,0,0,6,0,8,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a49cc44f34518828c2),(2,p 0x3a73165d729282641cc3cd24418820c2),(2,p 0x731855525282239cc3491c318818c2)] ?_
  decide +kernel

end Pure15L137
