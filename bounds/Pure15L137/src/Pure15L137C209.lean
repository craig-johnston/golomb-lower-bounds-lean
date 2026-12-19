import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6218 : Forces 15 137 11 [1,3,0,0,0,8,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step14404 : Forces 15 137 12 [1,3,10,0,0,8,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step14405 : Forces 15 137 12 [1,3,10,11,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xeae5ad455121071a2948),(3334,p 0x2d6b264210)] ?_
  decide +kernel

theorem step14406 : Forces 15 137 12 [1,3,10,0,11,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step25638 : Forces 15 137 13 [1,3,10,0,0,8,9,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step25639 : Forces 15 137 13 [1,3,10,12,0,8,9,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x75d396a2e5a5029271493111ca40c51852882942),(299,p 0xeb25ad454a4a0314a),(298,p 0x3ac96b50a4a4314a),(299,p 0x3ab96b50a4a4314a),(149,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step25640 : Forces 15 137 13 [1,3,10,0,12,8,9,11,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step25641 : Forces 15 137 13 [1,3,10,0,0,8,9,11,12,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b162108)] ?_
  decide +kernel

theorem step25642 : Forces 15 137 13 [1,3,10,0,0,8,9,11,0,6,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step25643 : Forces 15 137 13 [1,3,10,0,0,8,9,11,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step14407 : Forces 15 137 12 [1,3,10,0,0,8,9,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25639⟩, step25640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25641⟩, True.intro⟩, step25642⟩, step25643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14408 : Forces 15 137 12 [1,3,10,0,0,8,9,0,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step14409 : Forces 15 137 12 [1,3,10,0,0,8,9,0,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step14410 : Forces 15 137 12 [1,3,10,0,0,8,9,0,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(213,p 0x74e5a8caa520e25062278c41862083102),(638,p 0x74c5a8aaa420e21061e58841842082102),(851,p 0xb96b51544841c6922106),(638,p 0x5ad655121071a2108),(213,p 0x5ad65512107162108),(638,p 0x16b5952108162108),(852,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step6219 : Forces 15 137 11 [1,3,10,0,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14405⟩, step14406⟩, True.intro⟩, True.intro⟩, step14407⟩, step14408⟩, True.intro⟩, step14409⟩, step14410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14411 : Forces 15 137 12 [1,3,0,10,0,8,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14412 : Forces 15 137 12 [1,3,11,10,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(488,p 0xeba72d46572d071483111ca40c51862883142),(732,p 0xeae5ad455321071a2948),(243,p 0xeae5ad455121071a2948),(732,p 0x3ab96b51544841c294a)] ?_
  decide +kernel

theorem step14413 : Forces 15 137 12 [1,3,0,10,11,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0xeba72d4757290714830941442083c718838c2),(445,p 0x75d396a32b948389418420a34518828c2),(222,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step25644 : Forces 15 137 13 [1,3,0,10,0,8,9,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25645 : Forces 15 137 13 [1,3,12,10,0,8,9,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x75d396a2e5a5029271493111ca40c51852882942),(299,p 0xeb25ad454a4a0314a),(298,p 0x3ac96b50a4a4314a),(299,p 0x3ab96b50a4a4314a),(149,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step25646 : Forces 15 137 13 [1,3,0,10,12,8,9,11,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step25647 : Forces 15 137 13 [1,3,0,10,0,8,9,11,12,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25648 : Forces 15 137 13 [1,3,0,10,0,8,9,11,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(541,p 0x74e62c731464b4a0524e292622394834518828c2),(270,p 0x74e62c73145cb4a0524e25262239482c518828c2),(270,p 0x3a7316358a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step25649 : Forces 15 137 13 [1,3,0,10,0,8,9,11,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step14414 : Forces 15 137 12 [1,3,0,10,0,8,9,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25645⟩, True.intro⟩, step25646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25647⟩, True.intro⟩, step25648⟩, step25649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14415 : Forces 15 137 12 [1,3,0,10,0,8,9,0,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step14416 : Forces 15 137 12 [1,3,0,10,0,8,9,0,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step25650 : Forces 15 137 13 [1,3,0,10,0,8,9,0,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25651 : Forces 15 137 13 [1,3,12,10,0,8,9,0,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25652 : Forces 15 137 13 [1,3,0,10,12,8,9,0,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d46572907148308414420834618830c2),(454,p 0x1d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step33387 : Forces 15 137 14 [1,3,0,10,0,8,9,12,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33388 : Forces 15 137 14 [1,3,13,10,0,8,9,12,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33389 : Forces 15 137 14 [1,3,0,10,13,8,9,12,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step37618 : Forces 15 137 15 [1,3,0,10,0,8,9,12,13,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37619 : Forces 15 137 15 [1,3,14,10,0,8,9,12,13,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37620 : Forces 15 137 15 [1,3,0,10,14,8,9,12,13,6,0,11,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step37621 : Forces 15 137 15 [1,3,0,10,0,8,9,12,13,6,14,11,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step33390 : Forces 15 137 14 [1,3,0,10,0,8,9,12,13,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step37618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37619⟩, True.intro⟩, step37620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33391 : Forces 15 137 14 [1,3,0,10,0,8,9,12,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step25653 : Forces 15 137 13 [1,3,0,10,0,8,9,12,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33388⟩, True.intro⟩, step33389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33390⟩, True.intro⟩, step33391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25654 : Forces 15 137 13 [1,3,0,10,0,8,9,0,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25655 : Forces 15 137 13 [1,3,0,10,0,8,9,0,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14417 : Forces 15 137 12 [1,3,0,10,0,8,9,0,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25651⟩, True.intro⟩, step25652⟩, True.intro⟩, True.intro⟩, step25653⟩, step25654⟩, True.intro⟩, step25655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6220 : Forces 15 137 11 [1,3,0,10,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14412⟩, True.intro⟩, step14413⟩, True.intro⟩, True.intro⟩, step14414⟩, step14415⟩, True.intro⟩, step14416⟩, step14417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14418 : Forces 15 137 12 [1,3,0,0,10,8,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250610828f34518828c2),(2,p 0xeba5ad45d5250710830d24418820c2),(2,p 0x1d2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step14419 : Forces 15 137 12 [1,3,11,0,10,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step14420 : Forces 15 137 12 [1,3,0,11,10,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0xeba72d4757290714830941442083c718838c2),(445,p 0x75d396a32b948389418420a34518828c2),(222,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step14421 : Forces 15 137 12 [1,3,0,0,10,8,9,11,0,6,0,0,5,2] [] Required := by
  refine priced 73 [(1,p 0xeba72d474c4a05a4e29261492913c618830c2),(1,p 0xeba72d474b4a05a4e292614929134618830c2),(4,p 0x75d396a2e5250292712930f2c518828c2),(4,p 0x7572d6a1494891c318818c2)] ?_
  decide +kernel

theorem step14422 : Forces 15 137 12 [1,3,0,0,10,8,9,0,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step14423 : Forces 15 137 12 [1,3,0,0,10,8,9,0,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step14424 : Forces 15 137 12 [1,3,0,0,10,8,9,0,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6221 : Forces 15 137 11 [1,3,0,0,10,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14419⟩, step14420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14421⟩, step14422⟩, True.intro⟩, step14423⟩, step14424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14425 : Forces 15 137 12 [1,3,0,0,0,8,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step25656 : Forces 15 137 13 [1,3,11,0,0,8,9,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step25657 : Forces 15 137 13 [1,3,11,12,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step25658 : Forces 15 137 13 [1,3,11,0,12,8,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0x75d396a3a5a502d2714930a49488e41872083902),(476,p 0x3ae9cb5192d2814938a49878c41862083102),(1111,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25659 : Forces 15 137 13 [1,3,11,0,0,8,9,10,12,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b162108)] ?_
  decide +kernel

theorem step25660 : Forces 15 137 13 [1,3,11,0,0,8,9,10,0,6,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step25661 : Forces 15 137 13 [1,3,11,0,0,8,9,10,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14426 : Forces 15 137 12 [1,3,11,0,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25657⟩, step25658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25659⟩, True.intro⟩, step25660⟩, step25661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25662 : Forces 15 137 13 [1,3,0,11,0,8,9,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25663 : Forces 15 137 13 [1,3,12,11,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step25664 : Forces 15 137 13 [1,3,0,11,12,8,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(114,p 0x1d74e5a8d96940a49c524c34618830c2),(284,p 0x1d74e5a8d96940a49c524c34518828c2),(284,p 0x1d74e5a8b96940a49c524c34518828c2),(113,p 0xeba72d45ca4a0524e2c518828c2),(114,p 0xeba72d45ca4a0524e2c418820c2),(114,p 0x7572d6a2a4a5024318818c2),(113,p 0x1d2d6b2a4a501c318818c2),(114,p 0xe6304a521c318818c2)] ?_
  decide +kernel

theorem step25665 : Forces 15 137 13 [1,3,0,11,0,8,9,10,12,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25666 : Forces 15 137 13 [1,3,0,11,0,8,9,10,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(541,p 0x74e62c731464b4a0524e292622394834518828c2),(270,p 0x74e62c73145cb4a0524e25262239482c518828c2),(270,p 0x3a7316358a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step25667 : Forces 15 137 13 [1,3,0,11,0,8,9,10,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14427 : Forces 15 137 12 [1,3,0,11,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25663⟩, True.intro⟩, step25664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25665⟩, True.intro⟩, step25666⟩, step25667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14428 : Forces 15 137 12 [1,3,0,0,11,8,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step14429 : Forces 15 137 12 [1,3,0,0,0,8,9,10,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step14430 : Forces 15 137 12 [1,3,0,0,0,8,9,10,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step25668 : Forces 15 137 13 [1,3,0,0,0,8,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step25669 : Forces 15 137 13 [1,3,12,0,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step33392 : Forces 15 137 14 [1,3,0,12,0,8,9,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33393 : Forces 15 137 14 [1,3,13,12,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33394 : Forces 15 137 14 [1,3,0,12,13,8,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step33395 : Forces 15 137 14 [1,3,0,12,0,8,9,10,13,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33396 : Forces 15 137 14 [1,3,0,12,0,8,9,10,0,6,13,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step25670 : Forces 15 137 13 [1,3,0,12,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33393⟩, True.intro⟩, step33394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33395⟩, True.intro⟩, step33396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25671 : Forces 15 137 13 [1,3,0,0,12,8,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d396a2e5250292714930f2c518828c2),(527,p 0x1d396a2e5250292712930f2c418820c2),(526,p 0x2d6b1494891c318818c2)] ?_
  decide +kernel

theorem step25672 : Forces 15 137 13 [1,3,0,0,0,8,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25673 : Forces 15 137 13 [1,3,0,0,0,8,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14431 : Forces 15 137 12 [1,3,0,0,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25669⟩, step25670⟩, step25671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25672⟩, True.intro⟩, step25673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6222 : Forces 15 137 11 [1,3,0,0,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14426⟩, step14427⟩, step14428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14429⟩, True.intro⟩, step14430⟩, step14431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14432 : Forces 15 137 12 [1,3,0,0,0,8,9,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step14433 : Forces 15 137 12 [1,3,11,0,0,8,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step25674 : Forces 15 137 13 [1,3,0,11,0,8,9,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25675 : Forces 15 137 13 [1,3,12,11,0,8,9,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25676 : Forces 15 137 13 [1,3,0,11,12,8,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25677 : Forces 15 137 13 [1,3,0,11,0,8,9,12,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25678 : Forces 15 137 13 [1,3,0,11,0,8,9,0,10,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25679 : Forces 15 137 13 [1,3,0,11,0,8,9,0,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step14434 : Forces 15 137 12 [1,3,0,11,0,8,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25675⟩, True.intro⟩, step25676⟩, True.intro⟩, True.intro⟩, step25677⟩, True.intro⟩, True.intro⟩, step25678⟩, step25679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14435 : Forces 15 137 12 [1,3,0,0,11,8,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14436 : Forces 15 137 12 [1,3,0,0,0,8,9,11,10,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step14437 : Forces 15 137 12 [1,3,0,0,0,8,9,0,10,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step14438 : Forces 15 137 12 [1,3,0,0,0,8,9,0,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6223 : Forces 15 137 11 [1,3,0,0,0,8,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14433⟩, step14434⟩, step14435⟩, True.intro⟩, True.intro⟩, step14436⟩, True.intro⟩, True.intro⟩, step14437⟩, step14438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6224 : Forces 15 137 11 [1,3,0,0,0,8,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 9999 [(176,p 0x1d398b1cc51d5cb41c520c44f34618830c2),(353,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(352,p 0x1d398b1cc5175ca41c4a0c44d2c518828c2),(88,p 0x1d398b1cc51754941c420c3cb24418820c2),(88,p 0xe630aa2420e3491c318818c2),(132,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step6225 : Forces 15 137 11 [1,3,0,0,0,8,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step2593 : Forces 15 137 10 [1,3,0,0,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6219⟩, step6220⟩, step6221⟩, True.intro⟩, True.intro⟩, step6222⟩, step6223⟩, True.intro⟩, step6224⟩, step6225⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
