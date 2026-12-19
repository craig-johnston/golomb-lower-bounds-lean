import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4938 : Forces 15 137 11 [1,3,0,0,0,6,8,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step4939 : Forces 15 137 11 [1,3,10,0,0,6,8,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step11002 : Forces 15 137 12 [1,3,0,10,0,6,8,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11003 : Forces 15 137 12 [1,3,11,10,0,6,8,0,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step11004 : Forces 15 137 12 [1,3,0,10,11,6,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0xeba72d4757290714830a4144a083c718838c2),(1,p 0xeba72d4657290714830941442083c618830c2),(4,p 0x75d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step20602 : Forces 15 137 13 [1,3,0,10,0,6,8,11,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step20603 : Forces 15 137 13 [1,3,12,10,0,6,8,11,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step20604 : Forces 15 137 13 [1,3,0,10,12,6,8,11,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c34518828c2),(2,p 0xeba5ad45ca4a04a4e24418820c2),(2,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step20605 : Forces 15 137 13 [1,3,0,10,0,6,8,11,12,9,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xeba62d42d691e39482c418820c2),(1,p 0xeba5ad42d691e394824418820c2)] ?_
  decide +kernel

theorem step20606 : Forces 15 137 13 [1,3,0,10,0,6,8,11,0,9,12,0,5,2] [] Required := by
  refine priced 49 [(1,p 0x74e62c731474b4a05a4e2d262641483c718838c2),(1,p 0x74e62c73145cb4a0524e252622394834518828c2),(4,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step20607 : Forces 15 137 13 [1,3,0,10,0,6,8,11,0,9,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step11005 : Forces 15 137 12 [1,3,0,10,0,6,8,11,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20603⟩, True.intro⟩, step20604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20605⟩, True.intro⟩, step20606⟩, step20607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20608 : Forces 15 137 13 [1,3,0,10,0,6,8,0,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20609 : Forces 15 137 13 [1,3,12,10,0,6,8,0,11,9,0,0,5,2] [] Required := by
  refine priced 9999 [(119,p 0x75d396a1cb4972d0714831320a40e51872883942),(238,p 0x75d396a1cb49729071483111ca40e51862883142),(714,p 0xeba5ad42d692a4a0e21061e3148),(477,p 0xeae5ad44c841c314a)] ?_
  decide +kernel

theorem step20610 : Forces 15 137 13 [1,3,0,10,12,6,8,0,11,9,0,0,5,2] [] Required := by
  refine priced 10005 [(333,p 0x75d396a1cb4992d0716830a4144a083c718838c2),(334,p 0x75d396a1cb495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step20611 : Forces 15 137 13 [1,3,0,10,0,6,8,12,11,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20612 : Forces 15 137 13 [1,3,0,10,0,6,8,0,11,9,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step30451 : Forces 15 137 14 [1,3,0,10,0,6,8,0,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30452 : Forces 15 137 14 [1,3,13,10,0,6,8,0,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30453 : Forces 15 137 14 [1,3,0,10,13,6,8,0,11,9,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30454 : Forces 15 137 14 [1,3,0,10,0,6,8,13,11,9,0,12,5,2] [] Required := by
  refine priced 10002 [(119,p 0x74e5a86ad22d6826414834618830c2),(1071,p 0x3a62d42d691e394824418820c2),(358,p 0x192d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30455 : Forces 15 137 14 [1,3,0,10,0,6,8,0,11,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20613 : Forces 15 137 13 [1,3,0,10,0,6,8,0,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step30451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30452⟩, True.intro⟩, step30453⟩, True.intro⟩, True.intro⟩, step30454⟩, True.intro⟩, True.intro⟩, step30455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11006 : Forces 15 137 12 [1,3,0,10,0,6,8,0,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20609⟩, True.intro⟩, step20610⟩, True.intro⟩, True.intro⟩, step20611⟩, True.intro⟩, True.intro⟩, step20612⟩, step20613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11007 : Forces 15 137 12 [1,3,0,10,0,6,8,0,0,9,11,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20614 : Forces 15 137 13 [1,3,0,10,0,6,8,0,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20615 : Forces 15 137 13 [1,3,12,10,0,6,8,0,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20616 : Forces 15 137 13 [1,3,0,10,12,6,8,0,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step30456 : Forces 15 137 14 [1,3,0,10,0,6,8,12,0,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30457 : Forces 15 137 14 [1,3,13,10,0,6,8,12,0,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30458 : Forces 15 137 14 [1,3,0,10,13,6,8,12,0,9,0,11,5,2] [] Required := by
  refine priced 5001 [(326,p 0x74e5a8c96940a49c524c34518828c2),(109,p 0x74e5a8b94940a49c524c34518828c2),(217,p 0x5cb5a852521c318818c2)] ?_
  decide +kernel

theorem step38886 : Forces 15 137 16 [1,3,0,10,0,6,8,12,13,9,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38887 : Forces 15 137 16 [1,3,15,10,0,6,8,12,13,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 14 18 ?_
  decide +kernel

theorem step38888 : Forces 15 137 16 [1,3,0,10,15,6,8,12,13,9,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step38889 : Forces 15 137 16 [1,3,0,10,0,6,8,12,13,9,15,11,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step36137 : Forces 15 137 15 [1,3,0,10,0,6,8,12,13,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step38886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38887⟩, True.intro⟩, step38888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30459 : Forces 15 137 14 [1,3,0,10,0,6,8,12,13,9,0,11,5,2] [] Required := by
  refine advance 5 7 ?_ step36137
  decide +kernel

theorem step30460 : Forces 15 137 14 [1,3,0,10,0,6,8,12,0,9,13,11,5,2] [] Required := by
  refine priced 10001 [(611,p 0x64b4a0524e252622394834518828c2),(534,p 0x2e525025271e314824418820c2),(76,p 0xb92940949c394a1c318818c2),(153,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step20617 : Forces 15 137 13 [1,3,0,10,0,6,8,12,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step30456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30457⟩, True.intro⟩, step30458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30459⟩, True.intro⟩, step30460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30461 : Forces 15 137 14 [1,3,0,10,0,6,8,0,12,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30462 : Forces 15 137 14 [1,3,13,10,0,6,8,0,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30463 : Forces 15 137 14 [1,3,0,10,13,6,8,0,12,9,0,11,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step30464 : Forces 15 137 14 [1,3,0,10,0,6,8,13,12,9,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30465 : Forces 15 137 14 [1,3,0,10,0,6,8,0,12,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20618 : Forces 15 137 13 [1,3,0,10,0,6,8,0,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step30461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30462⟩, True.intro⟩, step30463⟩, True.intro⟩, True.intro⟩, step30464⟩, True.intro⟩, True.intro⟩, step30465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20619 : Forces 15 137 13 [1,3,0,10,0,6,8,0,0,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11008 : Forces 15 137 12 [1,3,0,10,0,6,8,0,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step20614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20615⟩, True.intro⟩, step20616⟩, True.intro⟩, True.intro⟩, step20617⟩, step20618⟩, True.intro⟩, step20619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4940 : Forces 15 137 11 [1,3,0,10,0,6,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11003⟩, True.intro⟩, step11004⟩, True.intro⟩, True.intro⟩, step11005⟩, step11006⟩, True.intro⟩, step11007⟩, step11008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4941 : Forces 15 137 11 [1,3,0,0,10,6,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d74e5a8eae5a0e29061482913c718838c2),(1,p 0x1d74e5a8baa520e250610828f2c518828c2),(3,p 0x7592d6a2a990838b1c318818c2)] ?_
  decide +kernel

theorem step11009 : Forces 15 137 12 [1,3,0,0,0,6,8,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step11010 : Forces 15 137 12 [1,3,11,0,0,6,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step20620 : Forces 15 137 13 [1,3,0,11,0,6,8,10,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step20621 : Forces 15 137 13 [1,3,12,11,0,6,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b51525281a2948)] ?_
  decide +kernel

theorem step20622 : Forces 15 137 13 [1,3,0,11,12,6,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step20623 : Forces 15 137 13 [1,3,0,11,0,6,8,10,12,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step20624 : Forces 15 137 13 [1,3,0,11,0,6,8,10,0,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step20625 : Forces 15 137 13 [1,3,0,11,0,6,8,10,0,9,0,12,5,2] [] Required := by
  refine priced 10004 [(159,p 0x3a72d45cb4a0524e292622414834618830c2),(476,p 0x3a72d45ca4a0524e25262239482c418820c2),(159,p 0x3a62d454a4a04a4e25261e314824418820c2),(476,p 0x3a5ad454a4a04a4e25261e314824418820c2),(159,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step11011 : Forces 15 137 12 [1,3,0,11,0,6,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20621⟩, True.intro⟩, step20622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20623⟩, True.intro⟩, step20624⟩, step20625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11012 : Forces 15 137 12 [1,3,0,0,11,6,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step11013 : Forces 15 137 12 [1,3,0,0,0,6,8,10,11,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step20626 : Forces 15 137 13 [1,3,0,0,0,6,8,10,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(2,p 0x3a73165ca4a04a4e3cd24418820c2),(2,p 0x398c2a4a503491c318818c2)] ?_
  decide +kernel

theorem step20627 : Forces 15 137 13 [1,3,12,0,0,6,8,10,0,9,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step20628 : Forces 15 137 13 [1,3,0,12,0,6,8,10,0,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step20629 : Forces 15 137 13 [1,3,0,0,12,6,8,10,0,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step20630 : Forces 15 137 13 [1,3,0,0,0,6,8,10,12,9,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e628631244f34518828c2),(2,p 0x3a73163cd24418820c2),(2,p 0x73183491c318818c2)] ?_
  decide +kernel

theorem step20631 : Forces 15 137 13 [1,3,0,0,0,6,8,10,0,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c4a4c44f34518828c2),(2,p 0x5ca4a04a4e3cd24418820c2),(2,p 0x2a4a503491c318818c2)] ?_
  decide +kernel

theorem step11014 : Forces 15 137 12 [1,3,0,0,0,6,8,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step20626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20627⟩, step20628⟩, step20629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20630⟩, True.intro⟩, True.intro⟩, step20631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11015 : Forces 15 137 12 [1,3,0,0,0,6,8,10,0,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4942 : Forces 15 137 11 [1,3,0,0,0,6,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11010⟩, step11011⟩, step11012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11013⟩, True.intro⟩, step11014⟩, step11015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11016 : Forces 15 137 12 [1,3,0,0,0,6,8,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step11017 : Forces 15 137 12 [1,3,11,0,0,6,8,0,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step20632 : Forces 15 137 13 [1,3,0,11,0,6,8,0,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20633 : Forces 15 137 13 [1,3,12,11,0,6,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d396a1cb4972d071483111ca40e51862883142),(1111,p 0xeae5ad44c841c314a)] ?_
  decide +kernel

theorem step20634 : Forces 15 137 13 [1,3,0,11,12,6,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 10005 [(333,p 0x75d396a1cb4992d0716830a4144a083c718838c2),(334,p 0x75d396a1cb495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step20635 : Forces 15 137 13 [1,3,0,11,0,6,8,12,10,9,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xeba62d42d691e39482c418820c2),(1,p 0xeba5ad42d691e394824418820c2)] ?_
  decide +kernel

theorem step20636 : Forces 15 137 13 [1,3,0,11,0,6,8,0,10,9,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20637 : Forces 15 137 13 [1,3,0,11,0,6,8,0,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11018 : Forces 15 137 12 [1,3,0,11,0,6,8,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20633⟩, True.intro⟩, step20634⟩, True.intro⟩, True.intro⟩, step20635⟩, True.intro⟩, True.intro⟩, step20636⟩, step20637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11019 : Forces 15 137 12 [1,3,0,0,11,6,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 102 [(1,p 0xeba72d439692e5a0e29061282913c718838c2),(5,p 0xeba72d439692e5a0e290612828f34618830c2),(1,p 0xeba72d439692e520e290612828f34618830c2),(2,p 0x74b5ac990838b1c318818c2),(1,p 0x74b5ac99083891c318818c2),(2,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step11020 : Forces 15 137 12 [1,3,0,0,0,6,8,11,10,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step11021 : Forces 15 137 12 [1,3,0,0,0,6,8,0,10,9,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step20638 : Forces 15 137 13 [1,3,0,0,0,6,8,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step20639 : Forces 15 137 13 [1,3,12,0,0,6,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step30466 : Forces 15 137 14 [1,3,0,12,0,6,8,0,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30467 : Forces 15 137 14 [1,3,13,12,0,6,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30468 : Forces 15 137 14 [1,3,0,12,13,6,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30469 : Forces 15 137 14 [1,3,0,12,0,6,8,13,10,9,0,11,5,2] [] Required := by
  refine priced 10002 [(119,p 0x74e5a86ad22d6826414834618830c2),(1071,p 0x3a62d42d691e394824418820c2),(358,p 0x192d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30470 : Forces 15 137 14 [1,3,0,12,0,6,8,0,10,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20640 : Forces 15 137 13 [1,3,0,12,0,6,8,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step30466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30467⟩, True.intro⟩, step30468⟩, True.intro⟩, True.intro⟩, step30469⟩, True.intro⟩, True.intro⟩, step30470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20641 : Forces 15 137 13 [1,3,0,0,12,6,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20642 : Forces 15 137 13 [1,3,0,0,0,6,8,12,10,9,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x74d5a85ad244f24418820c2),(1,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step20643 : Forces 15 137 13 [1,3,0,0,0,6,8,0,10,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step11022 : Forces 15 137 12 [1,3,0,0,0,6,8,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step20638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20639⟩, step20640⟩, step20641⟩, True.intro⟩, True.intro⟩, step20642⟩, True.intro⟩, True.intro⟩, step20643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4943 : Forces 15 137 11 [1,3,0,0,0,6,8,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11017⟩, step11018⟩, step11019⟩, True.intro⟩, True.intro⟩, step11020⟩, True.intro⟩, True.intro⟩, step11021⟩, step11022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11023 : Forces 15 137 12 [1,3,0,0,0,6,8,0,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step11024 : Forces 15 137 12 [1,3,11,0,0,6,8,0,0,9,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step11025 : Forces 15 137 12 [1,3,0,11,0,6,8,0,0,9,10,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11026 : Forces 15 137 12 [1,3,0,0,11,6,8,0,0,9,10,0,5,2] [] Required := by
  refine priced 10001 [(185,p 0xe9cc58e628eae5a0e2d061482913c718838c2),(556,p 0xe9cc58e628cae520e250610828f34518828c2),(185,p 0x3a7316553210710830b1c318818c2),(370,p 0x398c2a89083891c318818c2)] ?_
  decide +kernel

theorem step11027 : Forces 15 137 12 [1,3,0,0,0,6,8,11,0,9,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step11028 : Forces 15 137 12 [1,3,0,0,0,6,8,0,11,9,10,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11029 : Forces 15 137 12 [1,3,0,0,0,6,8,0,0,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step4944 : Forces 15 137 11 [1,3,0,0,0,6,8,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step11023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11024⟩, step11025⟩, step11026⟩, True.intro⟩, True.intro⟩, step11027⟩, step11028⟩, True.intro⟩, True.intro⟩, step11029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11030 : Forces 15 137 12 [1,3,0,0,0,6,8,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step11031 : Forces 15 137 12 [1,3,11,0,0,6,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step20644 : Forces 15 137 13 [1,3,0,11,0,6,8,0,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20645 : Forces 15 137 13 [1,3,12,11,0,6,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20646 : Forces 15 137 13 [1,3,0,11,12,6,8,0,0,9,0,10,5,2] [] Required := by
  refine priced 10001 [(118,p 0x3a72d4757290714830941442083c718838c2),(235,p 0x3a72d4755290714830941442083c718838c2),(118,p 0x3a72d47552907148309414420834618830c2),(470,p 0x1d396a2ea948389418420a2c418820c2)] ?_
  decide +kernel

theorem step30471 : Forces 15 137 14 [1,3,0,11,0,6,8,12,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30472 : Forces 15 137 14 [1,3,13,11,0,6,8,12,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30473 : Forces 15 137 14 [1,3,0,11,13,6,8,12,0,9,0,10,5,2] [] Required := by
  refine priced 5001 [(326,p 0x74e5a8c96940a49c524c34518828c2),(109,p 0x74e5a8b94940a49c524c34518828c2),(217,p 0x5cb5a852521c318818c2)] ?_
  decide +kernel

theorem step40706 : Forces 15 137 17 [1,3,0,11,0,6,8,12,13,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40707 : Forces 15 137 17 [1,3,16,11,0,6,8,12,13,9,0,10,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step40708 : Forces 15 137 17 [1,3,0,11,16,6,8,12,13,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step40709 : Forces 15 137 17 [1,3,0,11,0,6,8,12,13,9,16,10,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step38890 : Forces 15 137 16 [1,3,0,11,0,6,8,12,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step40706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40707⟩, True.intro⟩, step40708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36138 : Forces 15 137 15 [1,3,0,11,0,6,8,12,13,9,0,10,5,2] [] Required := by
  refine advance 11 13 ?_ step38890
  decide +kernel

theorem step30474 : Forces 15 137 14 [1,3,0,11,0,6,8,12,13,9,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step36138
  decide +kernel

theorem step30475 : Forces 15 137 14 [1,3,0,11,0,6,8,12,0,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step20647 : Forces 15 137 13 [1,3,0,11,0,6,8,12,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30472⟩, True.intro⟩, step30473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30474⟩, True.intro⟩, step30475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30476 : Forces 15 137 14 [1,3,0,11,0,6,8,0,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30477 : Forces 15 137 14 [1,3,13,11,0,6,8,0,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30478 : Forces 15 137 14 [1,3,0,11,13,6,8,0,12,9,0,10,5,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step30479 : Forces 15 137 14 [1,3,0,11,0,6,8,13,12,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30480 : Forces 15 137 14 [1,3,0,11,0,6,8,0,12,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20648 : Forces 15 137 13 [1,3,0,11,0,6,8,0,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30477⟩, True.intro⟩, step30478⟩, True.intro⟩, True.intro⟩, step30479⟩, True.intro⟩, True.intro⟩, step30480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20649 : Forces 15 137 13 [1,3,0,11,0,6,8,0,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11032 : Forces 15 137 12 [1,3,0,11,0,6,8,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step20644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20645⟩, True.intro⟩, step20646⟩, True.intro⟩, True.intro⟩, step20647⟩, step20648⟩, True.intro⟩, step20649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11033 : Forces 15 137 12 [1,3,0,0,11,6,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step11034 : Forces 15 137 12 [1,3,0,0,0,6,8,11,0,9,0,10,5,2] [] Required := by
  refine priced 20 [(2,p 0x74e5a8b94940a49c4a4c44f2c418820c2),(1,p 0x2d6b2a4a503491c318818c2),(1,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step20650 : Forces 15 137 13 [1,3,0,0,0,6,8,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step20651 : Forces 15 137 13 [1,3,12,0,0,6,8,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step30481 : Forces 15 137 14 [1,3,0,12,0,6,8,0,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30482 : Forces 15 137 14 [1,3,13,12,0,6,8,0,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30483 : Forces 15 137 14 [1,3,0,12,13,6,8,0,11,9,0,10,5,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step30484 : Forces 15 137 14 [1,3,0,12,0,6,8,13,11,9,0,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d42d692239482c418820c2),(1,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30485 : Forces 15 137 14 [1,3,0,12,0,6,8,0,11,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20652 : Forces 15 137 13 [1,3,0,12,0,6,8,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30482⟩, True.intro⟩, step30483⟩, True.intro⟩, True.intro⟩, step30484⟩, True.intro⟩, True.intro⟩, step30485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20653 : Forces 15 137 13 [1,3,0,0,12,6,8,0,11,9,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step20654 : Forces 15 137 13 [1,3,0,0,0,6,8,12,11,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20655 : Forces 15 137 13 [1,3,0,0,0,6,8,0,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step11035 : Forces 15 137 12 [1,3,0,0,0,6,8,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step20650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20651⟩, step20652⟩, step20653⟩, True.intro⟩, True.intro⟩, step20654⟩, True.intro⟩, True.intro⟩, step20655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11036 : Forces 15 137 12 [1,3,0,0,0,6,8,0,0,9,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step4945 : Forces 15 137 11 [1,3,0,0,0,6,8,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step11030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11031⟩, step11032⟩, step11033⟩, True.intro⟩, True.intro⟩, step11034⟩, step11035⟩, True.intro⟩, step11036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2325 : Forces 15 137 10 [1,3,0,0,0,6,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4939⟩, step4940⟩, step4941⟩, True.intro⟩, True.intro⟩, step4942⟩, step4943⟩, True.intro⟩, step4944⟩, step4945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4946 : Forces 15 137 11 [1,3,0,0,0,6,8,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c4a0c44f34518828c2),(2,p 0x3a73165d754941c420c3cd24418820c2),(2,p 0x398c2aaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step4947 : Forces 15 137 11 [1,3,10,0,0,6,8,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step4948 : Forces 15 137 11 [1,3,0,10,0,6,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d398b3aeae5a0e29062641483c718838c2),(3,p 0x1d398b32baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step4949 : Forces 15 137 11 [1,3,0,0,10,6,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x1d398b3aeae5a0e29061282913c718838c2),(1,p 0x1d398b3acae520e250610828f34518828c2),(1,p 0xe9cc597553210710830b24318818c2),(2,p 0xe9ac59755321071083091c318818c2)] ?_
  decide +kernel

theorem step4950 : Forces 15 137 11 [1,3,0,0,0,6,8,10,0,0,9,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x1d398b3ab96940a49c4a4c44f34518828c2),(1,p 0x1d398b3ab96940a49c4a4c44f2c518828c2),(3,p 0x1d398b32b94940949c4a4c44d24418820c2),(1,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step11037 : Forces 15 137 12 [1,3,0,0,0,6,8,0,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step11038 : Forces 15 137 12 [1,3,11,0,0,6,8,0,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step11039 : Forces 15 137 12 [1,3,0,11,0,6,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11040 : Forces 15 137 12 [1,3,0,0,11,6,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 10003 [(521,p 0xe9cc59d39492e5a0e29061282913c718838c2),(104,p 0x74e62cb94a493250710830b1c318818c2),(313,p 0x74e62cb94a493210710830b1c318818c2),(312,p 0x3a63165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step11041 : Forces 15 137 12 [1,3,0,0,0,6,8,11,10,0,9,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11042 : Forces 15 137 12 [1,3,0,0,0,6,8,0,10,11,9,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11043 : Forces 15 137 12 [1,3,0,0,0,6,8,0,10,0,9,11,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step4951 : Forces 15 137 11 [1,3,0,0,0,6,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step11037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11038⟩, step11039⟩, step11040⟩, True.intro⟩, True.intro⟩, step11041⟩, True.intro⟩, step11042⟩, True.intro⟩, step11043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11044 : Forces 15 137 12 [1,3,0,0,0,6,8,0,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step11045 : Forces 15 137 12 [1,3,11,0,0,6,8,0,0,10,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step11046 : Forces 15 137 12 [1,3,0,11,0,6,8,0,0,10,9,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11047 : Forces 15 137 12 [1,3,0,0,11,6,8,0,0,10,9,0,5,2] [] Required := by
  refine priced 9999 [(196,p 0xe9cc58e628eae5a0e2d061282913c718838c2),(196,p 0xe9cc58e628eae5a0e29061282913c618830c2),(392,p 0xe9cc58e628baa4a0e250610828f2c418820c2),(589,p 0x398c2a89083891c318818c2)] ?_
  decide +kernel

theorem step11048 : Forces 15 137 12 [1,3,0,0,0,6,8,11,0,10,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step11049 : Forces 15 137 12 [1,3,0,0,0,6,8,0,11,10,9,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11050 : Forces 15 137 12 [1,3,0,0,0,6,8,0,0,10,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step4952 : Forces 15 137 11 [1,3,0,0,0,6,8,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step11044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11045⟩, step11046⟩, step11047⟩, True.intro⟩, True.intro⟩, step11048⟩, step11049⟩, True.intro⟩, True.intro⟩, step11050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4953 : Forces 15 137 11 [1,3,0,0,0,6,8,0,0,0,9,10,5,2] [] Required := by
  refine priced 10001 [(556,p 0x75754941c420c3cd24418820c2),(555,p 0x5d74c841c420c3cd24418820c2),(1111,p 0x5d54c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step2326 : Forces 15 137 10 [1,3,0,0,0,6,8,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step4946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4947⟩, step4948⟩, step4949⟩, True.intro⟩, True.intro⟩, step4950⟩, step4951⟩, step4952⟩, True.intro⟩, step4953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2327 : Forces 15 137 10 [1,3,0,0,0,6,8,0,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 11 13 14 ?_
  decide +kernel

theorem step2328 : Forces 15 137 10 [1,3,0,0,0,6,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f34518828c2),(2,p 0x75d5d729282641cc3cd24418820c2),(2,p 0x75755525282239cc3491c318818c2)] ?_
  decide +kernel

end Pure15L137
