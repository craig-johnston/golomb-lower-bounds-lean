import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6274 : Forces 15 137 11 [1,3,0,0,0,9,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step14607 : Forces 15 137 12 [1,3,10,0,0,9,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step14608 : Forces 15 137 12 [1,3,10,11,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(488,p 0xeba72d46572d071483111ca40c51862883142),(732,p 0xeae5ad455321071a2948),(243,p 0xeae5ad455121071a2948),(732,p 0x3ab96b51544841c294a)] ?_
  decide +kernel

theorem step14609 : Forces 15 137 12 [1,3,10,0,11,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step25914 : Forces 15 137 13 [1,3,10,0,0,9,8,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step25915 : Forces 15 137 13 [1,3,10,12,0,9,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x75d396a2e5a5029271493111ca40c51852882942),(299,p 0xeb25ad454a4a0314a),(298,p 0x3ac96b50a4a4314a),(299,p 0x3ab96b50a4a4314a),(149,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step25916 : Forces 15 137 13 [1,3,10,0,12,9,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 5002 [(86,p 0x75d396a325a502d2714930949478c41862083102),(259,p 0x3ae9cb5192d2814938a49878c41862083102),(517,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25917 : Forces 15 137 13 [1,3,10,0,0,9,8,11,12,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b162108)] ?_
  decide +kernel

theorem step25918 : Forces 15 137 13 [1,3,10,0,0,9,8,11,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step25919 : Forces 15 137 13 [1,3,10,0,0,9,8,11,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14610 : Forces 15 137 12 [1,3,10,0,0,9,8,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25915⟩, step25916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25917⟩, True.intro⟩, step25918⟩, step25919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14611 : Forces 15 137 12 [1,3,10,0,0,9,8,0,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step14612 : Forces 15 137 12 [1,3,10,0,0,9,8,0,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step14613 : Forces 15 137 12 [1,3,10,0,0,9,8,0,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(213,p 0x74e5a8caa520e25062278c41862083102),(638,p 0x74c5a8aaa420e21061e58841842082102),(851,p 0xb96b51544841c6922106),(638,p 0x5ad655121071a2108),(213,p 0x5ad65512107162108),(638,p 0x16b5952108162108),(852,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step6275 : Forces 15 137 11 [1,3,10,0,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14608⟩, step14609⟩, True.intro⟩, True.intro⟩, step14610⟩, step14611⟩, True.intro⟩, step14612⟩, step14613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14614 : Forces 15 137 12 [1,3,0,10,0,9,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14615 : Forces 15 137 12 [1,3,11,10,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(488,p 0xeba72d46572d071483111ca40c51862883142),(732,p 0xeae5ad455321071a2948),(243,p 0xeae5ad455121071a2948),(732,p 0x3ab96b51544841c294a)] ?_
  decide +kernel

theorem step14616 : Forces 15 137 12 [1,3,0,10,11,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0xeba72d4757290714830941442083c718838c2),(445,p 0x75d396a32b948389418420a34518828c2),(222,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step25920 : Forces 15 137 13 [1,3,0,10,0,9,8,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25921 : Forces 15 137 13 [1,3,12,10,0,9,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x75d396a2e5a5029271493111ca40c51852882942),(299,p 0xeb25ad454a4a0314a),(298,p 0x3ac96b50a4a4314a),(299,p 0x3ab96b50a4a4314a),(149,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step25922 : Forces 15 137 13 [1,3,0,10,12,9,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(454,p 0x1d74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step25923 : Forces 15 137 13 [1,3,0,10,0,9,8,11,12,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25924 : Forces 15 137 13 [1,3,0,10,0,9,8,11,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(541,p 0x74e62c731464b4a0524e292622394834518828c2),(270,p 0x74e62c73145cb4a0524e25262239482c518828c2),(270,p 0x3a7316358a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step25925 : Forces 15 137 13 [1,3,0,10,0,9,8,11,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14617 : Forces 15 137 12 [1,3,0,10,0,9,8,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25921⟩, True.intro⟩, step25922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25923⟩, True.intro⟩, step25924⟩, step25925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14618 : Forces 15 137 12 [1,3,0,10,0,9,8,0,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step14619 : Forces 15 137 12 [1,3,0,10,0,9,8,0,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step25926 : Forces 15 137 13 [1,3,0,10,0,9,8,0,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25927 : Forces 15 137 13 [1,3,12,10,0,9,8,0,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25928 : Forces 15 137 13 [1,3,0,10,12,9,8,0,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step33544 : Forces 15 137 14 [1,3,0,10,0,9,8,12,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33545 : Forces 15 137 14 [1,3,13,10,0,9,8,12,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33546 : Forces 15 137 14 [1,3,0,10,13,9,8,12,0,6,0,11,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step37650 : Forces 15 137 15 [1,3,0,10,0,9,8,12,13,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37651 : Forces 15 137 15 [1,3,14,10,0,9,8,12,13,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37652 : Forces 15 137 15 [1,3,0,10,14,9,8,12,13,6,0,11,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step37653 : Forces 15 137 15 [1,3,0,10,0,9,8,12,13,6,14,11,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step33547 : Forces 15 137 14 [1,3,0,10,0,9,8,12,13,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step37650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37651⟩, True.intro⟩, step37652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33548 : Forces 15 137 14 [1,3,0,10,0,9,8,12,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step25929 : Forces 15 137 13 [1,3,0,10,0,9,8,12,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33545⟩, True.intro⟩, step33546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33547⟩, True.intro⟩, step33548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25930 : Forces 15 137 13 [1,3,0,10,0,9,8,0,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25931 : Forces 15 137 13 [1,3,0,10,0,9,8,0,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14620 : Forces 15 137 12 [1,3,0,10,0,9,8,0,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25927⟩, True.intro⟩, step25928⟩, True.intro⟩, True.intro⟩, step25929⟩, step25930⟩, True.intro⟩, step25931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6276 : Forces 15 137 11 [1,3,0,10,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14615⟩, True.intro⟩, step14616⟩, True.intro⟩, True.intro⟩, step14617⟩, step14618⟩, True.intro⟩, step14619⟩, step14620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14621 : Forces 15 137 12 [1,3,0,0,10,9,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250610828f34518828c2),(2,p 0xeba5ad45d5250710830d24418820c2),(2,p 0x1d2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step14622 : Forces 15 137 12 [1,3,11,0,10,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step14623 : Forces 15 137 12 [1,3,0,11,10,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0xeba72d4757290714830941442083c718838c2),(445,p 0x75d396a32b948389418420a34518828c2),(222,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step14624 : Forces 15 137 12 [1,3,0,0,10,9,8,11,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step14625 : Forces 15 137 12 [1,3,0,0,10,9,8,0,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step14626 : Forces 15 137 12 [1,3,0,0,10,9,8,0,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step25932 : Forces 15 137 13 [1,3,0,0,10,9,8,0,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step25933 : Forces 15 137 13 [1,3,12,0,10,9,8,0,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25934 : Forces 15 137 13 [1,3,0,12,10,9,8,0,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step25935 : Forces 15 137 13 [1,3,0,0,10,9,8,12,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1d396a325a50292714930f2c518828c2),(476,p 0x1d396a2e5250292712930f2c518828c2),(477,p 0x2d6b1494891c318818c2)] ?_
  decide +kernel

theorem step25936 : Forces 15 137 13 [1,3,0,0,10,9,8,0,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25937 : Forces 15 137 13 [1,3,0,0,10,9,8,0,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14627 : Forces 15 137 12 [1,3,0,0,10,9,8,0,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25933⟩, step25934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25935⟩, step25936⟩, True.intro⟩, step25937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6277 : Forces 15 137 11 [1,3,0,0,10,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14622⟩, step14623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14624⟩, step14625⟩, True.intro⟩, step14626⟩, step14627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14628 : Forces 15 137 12 [1,3,0,0,0,9,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step25938 : Forces 15 137 13 [1,3,11,0,0,9,8,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step25939 : Forces 15 137 13 [1,3,11,12,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step25940 : Forces 15 137 13 [1,3,11,0,12,9,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 5002 [(86,p 0x75d396a325a502d2714930949478c41862083102),(259,p 0x3ae9cb5192d2814938a49878c41862083102),(517,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25941 : Forces 15 137 13 [1,3,11,0,0,9,8,10,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step25942 : Forces 15 137 13 [1,3,11,0,0,9,8,10,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step25943 : Forces 15 137 13 [1,3,11,0,0,9,8,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step14629 : Forces 15 137 12 [1,3,11,0,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25939⟩, step25940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25941⟩, True.intro⟩, step25942⟩, step25943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25944 : Forces 15 137 13 [1,3,0,11,0,9,8,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25945 : Forces 15 137 13 [1,3,12,11,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step25946 : Forces 15 137 13 [1,3,0,11,12,9,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(454,p 0x1d74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step25947 : Forces 15 137 13 [1,3,0,11,0,9,8,10,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step25948 : Forces 15 137 13 [1,3,0,11,0,9,8,10,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step25949 : Forces 15 137 13 [1,3,0,11,0,9,8,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step14630 : Forces 15 137 12 [1,3,0,11,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25945⟩, True.intro⟩, step25946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25947⟩, True.intro⟩, step25948⟩, step25949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14631 : Forces 15 137 12 [1,3,0,0,11,9,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x75d396a2e5a50292714930f2c518828c2),(476,p 0x75d396a2e5250292712930f2c518828c2),(477,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step14632 : Forces 15 137 12 [1,3,0,0,0,9,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step14633 : Forces 15 137 12 [1,3,0,0,0,9,8,10,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step14634 : Forces 15 137 12 [1,3,0,0,0,9,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step6278 : Forces 15 137 11 [1,3,0,0,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14629⟩, step14630⟩, step14631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14632⟩, True.intro⟩, step14633⟩, step14634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14635 : Forces 15 137 12 [1,3,0,0,0,9,8,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step14636 : Forces 15 137 12 [1,3,11,0,0,9,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step25950 : Forces 15 137 13 [1,3,0,11,0,9,8,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25951 : Forces 15 137 13 [1,3,12,11,0,9,8,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25952 : Forces 15 137 13 [1,3,0,11,12,9,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25953 : Forces 15 137 13 [1,3,0,11,0,9,8,12,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25954 : Forces 15 137 13 [1,3,0,11,0,9,8,0,10,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25955 : Forces 15 137 13 [1,3,0,11,0,9,8,0,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step14637 : Forces 15 137 12 [1,3,0,11,0,9,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25951⟩, True.intro⟩, step25952⟩, True.intro⟩, True.intro⟩, step25953⟩, True.intro⟩, True.intro⟩, step25954⟩, step25955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14638 : Forces 15 137 12 [1,3,0,0,11,9,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14639 : Forces 15 137 12 [1,3,0,0,0,9,8,11,10,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step14640 : Forces 15 137 12 [1,3,0,0,0,9,8,0,10,6,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step14641 : Forces 15 137 12 [1,3,0,0,0,9,8,0,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6279 : Forces 15 137 11 [1,3,0,0,0,9,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14636⟩, step14637⟩, step14638⟩, True.intro⟩, True.intro⟩, step14639⟩, True.intro⟩, True.intro⟩, step14640⟩, step14641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6280 : Forces 15 137 11 [1,3,0,0,0,9,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 9999 [(176,p 0x1d398b1cc51d5cb41c520c44f34618830c2),(353,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(352,p 0x1d398b1cc5175ca41c4a0c44d2c518828c2),(88,p 0x1d398b1cc51754941c420c3cb24418820c2),(88,p 0xe630aa2420e3491c318818c2),(132,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step6281 : Forces 15 137 11 [1,3,0,0,0,9,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step2602 : Forces 15 137 10 [1,3,0,0,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6275⟩, step6276⟩, step6277⟩, True.intro⟩, True.intro⟩, step6278⟩, step6279⟩, True.intro⟩, step6280⟩, step6281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6282 : Forces 15 137 11 [1,3,0,0,0,0,8,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d2814939344f34518828c2),(2,p 0x3ae96b51729281293913cd24418820c2),(2,p 0x74b5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step14642 : Forces 15 137 12 [1,3,10,0,0,0,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c9a278c41852082902),(2,p 0x1d74b5a8b94940949c89e68841842082102),(2,p 0x3a5ad65494a079a2108)] ?_
  decide +kernel

theorem step14643 : Forces 15 137 12 [1,3,10,11,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xeba6ad45ca4a0524e44f18a40a51852882942),(1,p 0xeae5ad45494a089a2948),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step14644 : Forces 15 137 12 [1,3,10,0,11,0,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(128,p 0xeba72d45cb4a0524e54831478c41852082902),(321,p 0xeba72d45cb4a0524e4c831478a41852082902),(128,p 0xeba72d45cb4a0524e4c831468a41852082902),(320,p 0xeba72d45ca4a0524e4c831468a41852082902),(193,p 0xeb25ad454a4a04a4e44731458841842082102),(384,p 0x7572d6a2a4a503c63142108)] ?_
  decide +kernel

theorem step25956 : Forces 15 137 13 [1,3,10,0,0,11,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step25957 : Forces 15 137 13 [1,3,10,12,0,11,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x75d396a2e5a5029271493111ca40c51852882942),(299,p 0xeb25ad454a4a0314a),(298,p 0x3ac96b50a4a4314a),(299,p 0x3ab96b50a4a4314a),(149,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step25958 : Forces 15 137 13 [1,3,10,0,12,11,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(128,p 0x75d396a2e5a50292714930949478c41862083102),(513,p 0x3ae9cb5172d2814938949878a41852082902),(256,p 0x3ae9cb517292814938949878a41852082902),(641,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step25959 : Forces 15 137 13 [1,3,10,0,0,11,8,9,12,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b162108)] ?_
  decide +kernel

theorem step25960 : Forces 15 137 13 [1,3,10,0,0,11,8,9,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step25961 : Forces 15 137 13 [1,3,10,0,0,11,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14645 : Forces 15 137 12 [1,3,10,0,0,11,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25957⟩, step25958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25959⟩, True.intro⟩, step25960⟩, step25961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14646 : Forces 15 137 12 [1,3,10,0,0,0,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step14647 : Forces 15 137 12 [1,3,10,0,0,0,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step14648 : Forces 15 137 12 [1,3,10,0,0,0,8,9,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(984,p 0x74e5a8b94940a49c9a268a41852082902),(164,p 0xc96b51525281e6922106),(163,p 0x16b59525281e6922106),(164,p 0x5ad65494a07962108),(328,p 0x16b58a4a47962108)] ?_
  decide +kernel

theorem step6283 : Forces 15 137 11 [1,3,10,0,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14643⟩, step14644⟩, step14645⟩, True.intro⟩, True.intro⟩, step14646⟩, True.intro⟩, step14647⟩, step14648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6284 : Forces 15 137 11 [1,3,0,10,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d74e5a8c96940a49caa239482c518828c2),(1,p 0x1d74e5a8b96940a49c9a239482c518828c2),(1,p 0x1d74e5a8b94940a49c9a239482c518828c2),(1,p 0x1d64b5a8a94940949c89a294824418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step6285 : Forces 15 137 11 [1,3,0,0,10,0,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c990628f2c518828c2),(477,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14649 : Forces 15 137 12 [1,3,0,0,0,10,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step25962 : Forces 15 137 13 [1,3,11,0,0,10,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step25963 : Forces 15 137 13 [1,3,11,12,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step25964 : Forces 15 137 13 [1,3,11,0,12,10,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(128,p 0x75d396a2e5a50292714930949478c41862083102),(513,p 0x3ae9cb5172d2814938949878a41852082902),(256,p 0x3ae9cb517292814938949878a41852082902),(641,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step25965 : Forces 15 137 13 [1,3,11,0,0,10,8,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step25966 : Forces 15 137 13 [1,3,11,0,0,10,8,9,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step25967 : Forces 15 137 13 [1,3,11,0,0,10,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 13 17 ?_
  decide +kernel

theorem step14650 : Forces 15 137 12 [1,3,11,0,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25963⟩, step25964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25965⟩, True.intro⟩, step25966⟩, step25967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14651 : Forces 15 137 12 [1,3,0,11,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0xeba72d45cb4a0524e29262239482c518828c2),(1,p 0x3ac96b51525281a294824418820c2)] ?_
  decide +kernel

theorem step14652 : Forces 15 137 12 [1,3,0,0,11,10,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x75d396a2e5a50292714930f2c518828c2),(476,p 0x75d396a2e5250292712930f2c518828c2),(477,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step14653 : Forces 15 137 12 [1,3,0,0,0,10,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step14654 : Forces 15 137 12 [1,3,0,0,0,10,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step14655 : Forces 15 137 12 [1,3,0,0,0,10,8,9,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6286 : Forces 15 137 11 [1,3,0,0,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14650⟩, step14651⟩, step14652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14653⟩, True.intro⟩, step14654⟩, step14655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6287 : Forces 15 137 11 [1,3,0,0,0,0,8,9,10,6,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step6288 : Forces 15 137 11 [1,3,0,0,0,0,8,9,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2814939344d2c518828c2)] ?_
  decide +kernel

theorem step6289 : Forces 15 137 11 [1,3,0,0,0,0,8,9,0,6,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step2603 : Forces 15 137 10 [1,3,0,0,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6283⟩, step6284⟩, step6285⟩, step6286⟩, True.intro⟩, True.intro⟩, step6287⟩, True.intro⟩, step6288⟩, step6289⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
