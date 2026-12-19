import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6322 : Forces 15 137 11 [1,3,0,0,0,9,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14740 : Forces 15 137 12 [1,3,10,0,0,9,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step14741 : Forces 15 137 12 [1,3,10,11,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(519,p 0xeba72d464b4a0a9473111ca40c51862883142),(130,p 0x1d74e5a8b94941120e61a3148),(909,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step26124 : Forces 15 137 13 [1,3,10,0,11,9,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step26125 : Forces 15 137 13 [1,3,10,12,11,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step26126 : Forces 15 137 13 [1,3,10,0,11,9,12,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step26127 : Forces 15 137 13 [1,3,10,0,11,9,0,8,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step26128 : Forces 15 137 13 [1,3,10,0,11,9,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step26129 : Forces 15 137 13 [1,3,10,0,11,9,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step14742 : Forces 15 137 12 [1,3,10,0,11,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26125⟩, True.intro⟩, True.intro⟩, step26126⟩, True.intro⟩, step26127⟩, True.intro⟩, step26128⟩, step26129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26130 : Forces 15 137 13 [1,3,10,0,0,9,11,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step26131 : Forces 15 137 13 [1,3,10,12,0,9,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x75d396a2e5a5029271493111ca40c51852882942),(299,p 0xeb25ad454a4a0314a),(298,p 0x3ac96b50a4a4314a),(299,p 0x3ab96b50a4a4314a),(149,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step26132 : Forces 15 137 13 [1,3,10,0,12,9,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x3ae9cb5172d2814938a49878c41862083102),(536,p 0x3ae9cb5172d2814938949868a41852082902),(536,p 0xeae5ad45494a02108),(357,p 0x6318)] ?_
  decide +kernel

theorem step26133 : Forces 15 137 13 [1,3,10,0,0,9,11,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step26134 : Forces 15 137 13 [1,3,10,0,0,9,11,8,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step26135 : Forces 15 137 13 [1,3,10,0,0,9,11,8,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14743 : Forces 15 137 12 [1,3,10,0,0,9,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26131⟩, step26132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26133⟩, True.intro⟩, step26134⟩, step26135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14744 : Forces 15 137 12 [1,3,10,0,0,9,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 9996 [(361,p 0xeba72d4396918b41728e62678c41862083102),(241,p 0xeba72d4316916b41528e62278c41862083102),(402,p 0x3ab96b5111ce61a48841842082102),(442,p 0x3ab96b5111ce61a2108),(120,p 0xeae5ad41ce7162108)] ?_
  decide +kernel

theorem step14745 : Forces 15 137 12 [1,3,10,0,0,9,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step14746 : Forces 15 137 12 [1,3,10,0,0,9,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step6323 : Forces 15 137 11 [1,3,10,0,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14741⟩, step14742⟩, True.intro⟩, step14743⟩, True.intro⟩, step14744⟩, True.intro⟩, step14745⟩, step14746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14747 : Forces 15 137 12 [1,3,0,10,0,9,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14748 : Forces 15 137 12 [1,3,11,10,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(519,p 0xeba72d464b4a0a9473111ca40c51862883142),(130,p 0x1d74e5a8b94941120e61a3148),(909,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step14749 : Forces 15 137 12 [1,3,0,10,11,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xeba72d464b4a0a94730939441c834618830c2),(625,p 0xeba72d464b4a0a92730839439c834518828c2),(89,p 0x3ab96b51529282239cc24418820c2),(179,p 0xc6304a52)] ?_
  decide +kernel

theorem step26136 : Forces 15 137 13 [1,3,0,10,0,9,11,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step26137 : Forces 15 137 13 [1,3,12,10,0,9,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(185,p 0x75d396a325a5029271493111ca40c51852882942),(371,p 0x75d396a325a5029271293111ca40c51852882942),(185,p 0x75d396a2e5a50292712931118a40a51852882942),(185,p 0x7592d6a2a525025271a2948),(370,p 0x3ac96b51525281a2948),(185,p 0x3ab96b51525281a2948)] ?_
  decide +kernel

theorem step26138 : Forces 15 137 13 [1,3,0,10,12,9,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(454,p 0x1d74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step26139 : Forces 15 137 13 [1,3,0,10,0,9,11,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step26140 : Forces 15 137 13 [1,3,0,10,0,9,11,8,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(541,p 0x74e62c731464b4a0524e292622394834518828c2),(270,p 0x74e62c73145cb4a0524e25262239482c518828c2),(270,p 0x3a7316358a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step26141 : Forces 15 137 13 [1,3,0,10,0,9,11,8,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14750 : Forces 15 137 12 [1,3,0,10,0,9,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26137⟩, True.intro⟩, step26138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26139⟩, True.intro⟩, step26140⟩, step26141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26142 : Forces 15 137 13 [1,3,0,10,0,9,0,8,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step26143 : Forces 15 137 13 [1,3,12,10,0,9,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step26144 : Forces 15 137 13 [1,3,0,10,12,9,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x75d396a18b48b5a0a94730839439c834618830c2),(454,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step26145 : Forces 15 137 13 [1,3,0,10,0,9,12,8,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step26146 : Forces 15 137 13 [1,3,0,10,0,9,0,8,11,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step26147 : Forces 15 137 13 [1,3,0,10,0,9,0,8,11,6,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step14751 : Forces 15 137 12 [1,3,0,10,0,9,0,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26143⟩, True.intro⟩, step26144⟩, True.intro⟩, step26145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26146⟩, step26147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14752 : Forces 15 137 12 [1,3,0,10,0,9,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cc58e628c96941524e622394834518828c2),(527,p 0xe9cc58e628b96941524e61e31482c518828c2)] ?_
  decide +kernel

theorem step26148 : Forces 15 137 13 [1,3,0,10,0,9,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26149 : Forces 15 137 13 [1,3,12,10,0,9,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step26150 : Forces 15 137 13 [1,3,0,10,12,9,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 69 [(3,p 0x3a72d474b4a0a94730939441c834618830c2),(1,p 0x3a72d46cb4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step33659 : Forces 15 137 14 [1,3,0,10,0,9,12,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33660 : Forces 15 137 14 [1,3,13,10,0,9,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33661 : Forces 15 137 14 [1,3,0,10,13,9,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33662 : Forces 15 137 14 [1,3,0,10,0,9,12,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step33663 : Forces 15 137 14 [1,3,0,10,0,9,12,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step26151 : Forces 15 137 13 [1,3,0,10,0,9,12,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33660⟩, True.intro⟩, step33661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33662⟩, True.intro⟩, step33663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26152 : Forces 15 137 13 [1,3,0,10,0,9,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step26153 : Forces 15 137 13 [1,3,0,10,0,9,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14753 : Forces 15 137 12 [1,3,0,10,0,9,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26149⟩, True.intro⟩, step26150⟩, True.intro⟩, step26151⟩, True.intro⟩, step26152⟩, True.intro⟩, step26153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6324 : Forces 15 137 11 [1,3,0,10,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14748⟩, True.intro⟩, step14749⟩, True.intro⟩, step14750⟩, True.intro⟩, step14751⟩, True.intro⟩, step14752⟩, step14753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14754 : Forces 15 137 12 [1,3,0,0,10,9,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26154 : Forces 15 137 13 [1,3,11,0,10,9,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step26155 : Forces 15 137 13 [1,3,11,12,10,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step26156 : Forces 15 137 13 [1,3,11,0,10,9,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step26157 : Forces 15 137 13 [1,3,11,0,10,9,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 10000 [(364,p 0x75d396a1cb48c5a0a94730939478c41862083102),(363,p 0x75d396a18b48b5a0a94730939478c41862083102),(364,p 0xeae5ad44473982108),(182,p 0xe96b58739c2108)] ?_
  decide +kernel

theorem step26158 : Forces 15 137 13 [1,3,11,0,10,9,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step26159 : Forces 15 137 13 [1,3,11,0,10,9,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step14755 : Forces 15 137 12 [1,3,11,0,10,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26155⟩, True.intro⟩, True.intro⟩, step26156⟩, True.intro⟩, step26157⟩, True.intro⟩, step26158⟩, step26159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14756 : Forces 15 137 12 [1,3,0,11,10,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xeba72d464b4a0a94730939441c834618830c2),(625,p 0xeba72d464b4a0a92730839439c834518828c2),(89,p 0x3ab96b51529282239cc24418820c2),(179,p 0xc6304a52)] ?_
  decide +kernel

theorem step14757 : Forces 15 137 12 [1,3,0,0,10,9,11,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step14758 : Forces 15 137 12 [1,3,0,0,10,9,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step14759 : Forces 15 137 12 [1,3,0,0,10,9,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628c96941524e610728f34518828c2),(1,p 0xe9cc58e628c96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step26160 : Forces 15 137 13 [1,3,0,0,10,9,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26161 : Forces 15 137 13 [1,3,12,0,10,9,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step26162 : Forces 15 137 13 [1,3,0,12,10,9,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 69 [(3,p 0x3a72d474b4a0a94730939441c834618830c2),(1,p 0x3a72d46cb4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step33664 : Forces 15 137 14 [1,3,0,0,10,9,12,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33665 : Forces 15 137 14 [1,3,13,0,10,9,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33666 : Forces 15 137 14 [1,3,0,13,10,9,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33667 : Forces 15 137 14 [1,3,0,0,10,9,12,8,13,6,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step33668 : Forces 15 137 14 [1,3,0,0,10,9,12,8,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step26163 : Forces 15 137 13 [1,3,0,0,10,9,12,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33665⟩, step33666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33667⟩, True.intro⟩, step33668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26164 : Forces 15 137 13 [1,3,0,0,10,9,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step26165 : Forces 15 137 13 [1,3,0,0,10,9,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14760 : Forces 15 137 12 [1,3,0,0,10,9,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26161⟩, step26162⟩, True.intro⟩, True.intro⟩, step26163⟩, True.intro⟩, step26164⟩, True.intro⟩, step26165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6325 : Forces 15 137 11 [1,3,0,0,10,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14755⟩, step14756⟩, True.intro⟩, True.intro⟩, step14757⟩, True.intro⟩, step14758⟩, True.intro⟩, step14759⟩, step14760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14761 : Forces 15 137 12 [1,3,0,0,0,9,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26166 : Forces 15 137 13 [1,3,11,0,0,9,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step26167 : Forces 15 137 13 [1,3,11,12,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step26168 : Forces 15 137 13 [1,3,11,0,12,9,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9cb5172d2814938a49878c41852082902),(1,p 0x3ae9cb5172d2814938949868a41852082902),(1,p 0xeae5ad45494a02108),(1,p 0xe96b5894a42108)] ?_
  decide +kernel

theorem step26169 : Forces 15 137 13 [1,3,11,0,0,9,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26170 : Forces 15 137 13 [1,3,11,0,0,9,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step26171 : Forces 15 137 13 [1,3,11,0,0,9,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14762 : Forces 15 137 12 [1,3,11,0,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26167⟩, step26168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26169⟩, True.intro⟩, step26170⟩, step26171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26172 : Forces 15 137 13 [1,3,0,11,0,9,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step26173 : Forces 15 137 13 [1,3,12,11,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step26174 : Forces 15 137 13 [1,3,0,11,12,9,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(454,p 0x1d74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step26175 : Forces 15 137 13 [1,3,0,11,0,9,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26176 : Forces 15 137 13 [1,3,0,11,0,9,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step26177 : Forces 15 137 13 [1,3,0,11,0,9,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14763 : Forces 15 137 12 [1,3,0,11,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26173⟩, True.intro⟩, step26174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26175⟩, True.intro⟩, step26176⟩, step26177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26178 : Forces 15 137 13 [1,3,0,0,11,9,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step26179 : Forces 15 137 13 [1,3,12,0,11,9,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9cb5172d2814938a49878c41852082902),(1,p 0x3ae9cb5172d2814938949868a41852082902),(1,p 0xeae5ad45494a02108),(1,p 0xe96b5894a42108)] ?_
  decide +kernel

theorem step26180 : Forces 15 137 13 [1,3,0,12,11,9,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(454,p 0x1d74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step26181 : Forces 15 137 13 [1,3,0,0,11,9,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26182 : Forces 15 137 13 [1,3,0,0,11,9,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step26183 : Forces 15 137 13 [1,3,0,0,11,9,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14764 : Forces 15 137 12 [1,3,0,0,11,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26179⟩, step26180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26181⟩, True.intro⟩, step26182⟩, step26183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14765 : Forces 15 137 12 [1,3,0,0,0,9,10,8,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step14766 : Forces 15 137 12 [1,3,0,0,0,9,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(172,p 0xe9cc58e628b96940a49c4a4c44d2c418820c2)] ?_
  decide +kernel

theorem step14767 : Forces 15 137 12 [1,3,0,0,0,9,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step6326 : Forces 15 137 11 [1,3,0,0,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14762⟩, step14763⟩, step14764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14765⟩, True.intro⟩, step14766⟩, step14767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14768 : Forces 15 137 12 [1,3,0,0,0,9,0,8,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step14769 : Forces 15 137 12 [1,3,11,0,0,9,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 9996 [(361,p 0xeba72d4396918b41728e62678c41862083102),(241,p 0xeba72d4316916b41528e62278c41862083102),(402,p 0x3ab96b5111ce61a48841842082102),(442,p 0x3ab96b5111ce61a2108),(120,p 0xeae5ad41ce7162108)] ?_
  decide +kernel

theorem step14770 : Forces 15 137 12 [1,3,0,11,0,9,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0xeba72d4396918b41728e626414834618830c2),(3,p 0xeba72d4396918b41528e626394834618830c2),(4,p 0x3ac96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step14771 : Forces 15 137 12 [1,3,0,0,11,9,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d4396918b41528e612729134618830c2),(172,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step14772 : Forces 15 137 12 [1,3,0,0,0,9,11,8,10,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step14773 : Forces 15 137 12 [1,3,0,0,0,9,0,8,10,6,11,0,5,2] [] Required := by
  refine priced 14 [(1,p 0xe9cc58e628731231882e59cc4cf34618830c2)] ?_
  decide +kernel

theorem step14774 : Forces 15 137 12 [1,3,0,0,0,9,0,8,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step6327 : Forces 15 137 11 [1,3,0,0,0,9,0,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14769⟩, step14770⟩, step14771⟩, True.intro⟩, step14772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14773⟩, step14774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6328 : Forces 15 137 11 [1,3,0,0,0,9,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a49cc44d2c518828c2)] ?_
  decide +kernel

theorem step14775 : Forces 15 137 12 [1,3,0,0,0,9,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14776 : Forces 15 137 12 [1,3,11,0,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step26184 : Forces 15 137 13 [1,3,0,11,0,9,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26185 : Forces 15 137 13 [1,3,12,11,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step26186 : Forces 15 137 13 [1,3,0,11,12,9,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step33669 : Forces 15 137 14 [1,3,0,11,0,9,12,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33670 : Forces 15 137 14 [1,3,13,11,0,9,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33671 : Forces 15 137 14 [1,3,0,11,13,9,12,8,0,6,0,10,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33672 : Forces 15 137 14 [1,3,0,11,0,9,12,8,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step33673 : Forces 15 137 14 [1,3,0,11,0,9,12,8,0,6,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step26187 : Forces 15 137 13 [1,3,0,11,0,9,12,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33670⟩, True.intro⟩, step33671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33672⟩, True.intro⟩, step33673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33674 : Forces 15 137 14 [1,3,0,11,0,9,0,8,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33675 : Forces 15 137 14 [1,3,13,11,0,9,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33676 : Forces 15 137 14 [1,3,0,11,13,9,0,8,12,6,0,10,5,2] [] Required := by
  refine priced 51 [(2,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(2,p 0x1d396a1ab48b5a0a94730839439c834618830c2),(1,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step37688 : Forces 15 137 15 [1,3,0,11,0,9,13,8,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37689 : Forces 15 137 15 [1,3,14,11,0,9,13,8,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37690 : Forces 15 137 15 [1,3,0,11,14,9,13,8,12,6,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a45ad034618830c2),(370,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step37691 : Forces 15 137 15 [1,3,0,11,0,9,13,8,12,6,14,10,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step33677 : Forces 15 137 14 [1,3,0,11,0,9,13,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37689⟩, True.intro⟩, step37690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33678 : Forces 15 137 14 [1,3,0,11,0,9,0,8,12,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step26188 : Forces 15 137 13 [1,3,0,11,0,9,0,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33675⟩, True.intro⟩, step33676⟩, True.intro⟩, step33677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26189 : Forces 15 137 13 [1,3,0,11,0,9,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14777 : Forces 15 137 12 [1,3,0,11,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step26184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26185⟩, True.intro⟩, step26186⟩, True.intro⟩, step26187⟩, True.intro⟩, step26188⟩, True.intro⟩, step26189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26190 : Forces 15 137 13 [1,3,0,0,11,9,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26191 : Forces 15 137 13 [1,3,12,0,11,9,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step26192 : Forces 15 137 13 [1,3,0,12,11,9,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step26193 : Forces 15 137 13 [1,3,0,0,11,9,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step26194 : Forces 15 137 13 [1,3,0,0,11,9,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step26195 : Forces 15 137 13 [1,3,0,0,11,9,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14778 : Forces 15 137 12 [1,3,0,0,11,9,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step26190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26191⟩, step26192⟩, True.intro⟩, True.intro⟩, step26193⟩, True.intro⟩, step26194⟩, True.intro⟩, step26195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26196 : Forces 15 137 13 [1,3,0,0,0,9,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26197 : Forces 15 137 13 [1,3,12,0,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step33679 : Forces 15 137 14 [1,3,0,12,0,9,11,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33680 : Forces 15 137 14 [1,3,13,12,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33681 : Forces 15 137 14 [1,3,0,12,13,9,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33682 : Forces 15 137 14 [1,3,0,12,0,9,11,8,13,6,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33683 : Forces 15 137 14 [1,3,0,12,0,9,11,8,0,6,13,10,5,2] [] Required := by
  refine collision 5 8 10 13 28 ?_
  decide +kernel

theorem step26198 : Forces 15 137 13 [1,3,0,12,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33680⟩, True.intro⟩, step33681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33682⟩, True.intro⟩, step33683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33684 : Forces 15 137 14 [1,3,0,0,12,9,11,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33685 : Forces 15 137 14 [1,3,13,0,12,9,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33686 : Forces 15 137 14 [1,3,0,13,12,9,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33687 : Forces 15 137 14 [1,3,0,0,12,9,11,8,13,6,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33688 : Forces 15 137 14 [1,3,0,0,12,9,11,8,0,6,13,10,5,2] [] Required := by
  refine collision 5 8 10 13 28 ?_
  decide +kernel

theorem step26199 : Forces 15 137 13 [1,3,0,0,12,9,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33685⟩, step33686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33687⟩, True.intro⟩, step33688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26200 : Forces 15 137 13 [1,3,0,0,0,9,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step26201 : Forces 15 137 13 [1,3,0,0,0,9,11,8,0,6,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step14779 : Forces 15 137 12 [1,3,0,0,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step26196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26197⟩, step26198⟩, step26199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26200⟩, True.intro⟩, step26201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14780 : Forces 15 137 12 [1,3,0,0,0,9,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14781 : Forces 15 137 12 [1,3,0,0,0,9,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6329 : Forces 15 137 11 [1,3,0,0,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14776⟩, step14777⟩, step14778⟩, True.intro⟩, step14779⟩, True.intro⟩, step14780⟩, True.intro⟩, step14781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2611 : Forces 15 137 10 [1,3,0,0,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6323⟩, step6324⟩, step6325⟩, True.intro⟩, step6326⟩, True.intro⟩, step6327⟩, True.intro⟩, step6328⟩, step6329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6330 : Forces 15 137 11 [1,3,0,0,0,0,9,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d2814939344f34518828c2),(2,p 0x3ae96b51729281293913cd24418820c2),(2,p 0x74b5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step6331 : Forces 15 137 11 [1,3,10,0,0,0,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(130,p 0x1d74e5a8b96940a49caa278c41852082902),(389,p 0x1d74e5a8b96940a49c9a268a41852082902),(390,p 0x1d74e5a8b94940a49c9a268a41852082902),(260,p 0x1d64b5a8a94940949c89e58841842082102),(260,p 0xeae5ad45494a079a2108)] ?_
  decide +kernel

theorem step6332 : Forces 15 137 11 [1,3,0,10,0,0,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d74e5a8c96940a49caa239482c518828c2),(1,p 0x1d74e5a8b96940a49c9a239482c518828c2),(1,p 0x1d74e5a8b94940a49c9a239482c518828c2),(1,p 0x1d64b5a8a94940949c89a294824418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step6333 : Forces 15 137 11 [1,3,0,0,10,0,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x1d74e5a8b96940a49ca90628f2c518828c2),(513,p 0x1d74e5a8b94940a49c990628d2c518828c2),(256,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14782 : Forces 15 137 12 [1,3,0,0,0,10,9,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26202 : Forces 15 137 13 [1,3,11,0,0,10,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step26203 : Forces 15 137 13 [1,3,11,12,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step26204 : Forces 15 137 13 [1,3,11,0,12,10,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9cb5172d2814938a49878c41852082902),(1,p 0x3ae9cb5172d2814938949868a41852082902),(1,p 0xeae5ad45494a02108),(1,p 0xe96b5894a42108)] ?_
  decide +kernel

theorem step26205 : Forces 15 137 13 [1,3,11,0,0,10,9,8,12,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b162108)] ?_
  decide +kernel

theorem step26206 : Forces 15 137 13 [1,3,11,0,0,10,9,8,0,6,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step26207 : Forces 15 137 13 [1,3,11,0,0,10,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14783 : Forces 15 137 12 [1,3,11,0,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26203⟩, step26204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26205⟩, True.intro⟩, step26206⟩, step26207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14784 : Forces 15 137 12 [1,3,0,11,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0xeba72d45cb4a0524e29262239482c518828c2),(1,p 0xeba72d45cb4a0524e25262239482c518828c2),(1,p 0x3ac96b51529281a294824418820c2)] ?_
  decide +kernel

theorem step14785 : Forces 15 137 12 [1,3,0,0,11,10,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x75d396a2e5a50292714930f2c518828c2),(476,p 0x75d396a2e5250292712930f2c518828c2),(477,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step14786 : Forces 15 137 12 [1,3,0,0,0,10,9,8,11,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step14787 : Forces 15 137 12 [1,3,0,0,0,10,9,8,0,6,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step26208 : Forces 15 137 13 [1,3,0,0,0,10,9,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26209 : Forces 15 137 13 [1,3,12,0,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step33689 : Forces 15 137 14 [1,3,0,12,0,10,9,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33690 : Forces 15 137 14 [1,3,13,12,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33691 : Forces 15 137 14 [1,3,0,12,13,10,9,8,0,6,0,11,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33692 : Forces 15 137 14 [1,3,0,12,0,10,9,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33693 : Forces 15 137 14 [1,3,0,12,0,10,9,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step26210 : Forces 15 137 13 [1,3,0,12,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33690⟩, True.intro⟩, step33691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33692⟩, True.intro⟩, step33693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26211 : Forces 15 137 13 [1,3,0,0,12,10,9,8,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1d396a2e5a50292714930f2c518828c2),(476,p 0x1d396a2e5250292712930f2c518828c2),(477,p 0x5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step26212 : Forces 15 137 13 [1,3,0,0,0,10,9,8,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step26213 : Forces 15 137 13 [1,3,0,0,0,10,9,8,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14788 : Forces 15 137 12 [1,3,0,0,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26209⟩, step26210⟩, step26211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26212⟩, True.intro⟩, step26213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6334 : Forces 15 137 11 [1,3,0,0,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14783⟩, step14784⟩, step14785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14786⟩, True.intro⟩, step14787⟩, step14788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6335 : Forces 15 137 11 [1,3,0,0,0,0,9,8,10,6,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step6336 : Forces 15 137 11 [1,3,0,0,0,0,9,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2814939344d2c518828c2)] ?_
  decide +kernel

theorem step6337 : Forces 15 137 11 [1,3,0,0,0,0,9,8,0,6,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step2612 : Forces 15 137 10 [1,3,0,0,0,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6331⟩, step6332⟩, step6333⟩, step6334⟩, True.intro⟩, True.intro⟩, step6335⟩, True.intro⟩, step6336⟩, step6337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2613 : Forces 15 137 10 [1,3,0,0,0,0,0,8,9,6,0,0,5,2] [] Required := by
  refine priced 10000 [(42,p 0x3ae9cb50e5a472d05d54d134618830c2),(464,p 0x3ae9cb50e5a462d05d54d134618830c2),(85,p 0x3ae9cb50c5a45ad055344d2c518828c2),(337,p 0xeb25ad44cf34b24418820c2),(85,p 0x3a5ad644f34b1c318818c2),(84,p 0x3a5ad644f3491c318818c2),(84,p 0x3a5ad644d2c91c318818c2),(127,p 0x3a5ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step2614 : Forces 15 137 10 [1,3,0,0,0,0,0,8,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a5055344d2c518828c2)] ?_
  decide +kernel

end Pure15L137
