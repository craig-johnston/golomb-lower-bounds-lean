import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87922 : Forces 17 181 15 [1,3,0,0,0,8,12,0,0,10,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step87923 : Forces 17 181 15 [1,3,14,0,0,8,12,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step108506 : Forces 17 181 16 [1,3,0,14,0,8,12,0,0,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step108507 : Forces 17 181 16 [1,3,15,14,0,8,12,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step108508 : Forces 17 181 16 [1,3,0,14,15,8,12,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(430,p 0x2141ac4282d46592d0714830941442083c718838c2),(215,p 0x10a0d61d316a32b94838a418420a34618830c2),(108,p 0x10a0d61b316a32a948389418420a2c518828c2),(215,p 0x264210)] ?_
  decide +kernel

theorem step136751 : Forces 17 181 17 [1,3,0,14,0,8,12,15,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136752 : Forces 17 181 17 [1,3,16,14,0,8,12,15,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136753 : Forces 17 181 17 [1,3,0,14,16,8,12,15,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b109cb519312814938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c524c34618830c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step160989 : Forces 17 181 18 [1,3,0,14,0,8,12,15,16,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160990 : Forces 17 181 18 [1,3,17,14,0,8,12,15,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step160991 : Forces 17 181 18 [1,3,0,14,17,8,12,15,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step160992 : Forces 17 181 18 [1,3,0,14,0,8,12,15,16,10,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step160993 : Forces 17 181 18 [1,3,0,14,0,8,12,15,16,10,0,9,17,6,5,2] [] Required := by
  refine collision 8 10 11 13 26 ?_
  decide +kernel

theorem step136754 : Forces 17 181 17 [1,3,0,14,0,8,12,15,16,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step160989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160990⟩, True.intro⟩, step160991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160992⟩, True.intro⟩, step160993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136755 : Forces 17 181 17 [1,3,0,14,0,8,12,15,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step136756 : Forces 17 181 17 [1,3,0,14,0,8,12,15,0,10,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step108509 : Forces 17 181 16 [1,3,0,14,0,8,12,15,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136752⟩, True.intro⟩, step136753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136754⟩, True.intro⟩, step136755⟩, True.intro⟩, step136756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136757 : Forces 17 181 17 [1,3,0,14,0,8,12,0,15,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step136758 : Forces 17 181 17 [1,3,16,14,0,8,12,0,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136759 : Forces 17 181 17 [1,3,0,14,16,8,12,0,15,10,0,9,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b109ab50c5a4b94838a418420a34618830c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step160994 : Forces 17 181 18 [1,3,0,14,0,8,12,16,15,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160995 : Forces 17 181 18 [1,3,17,14,0,8,12,16,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step160996 : Forces 17 181 18 [1,3,0,14,17,8,12,16,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160997 : Forces 17 181 18 [1,3,0,14,0,8,12,16,15,10,17,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step160998 : Forces 17 181 18 [1,3,0,14,0,8,12,16,15,10,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136760 : Forces 17 181 17 [1,3,0,14,0,8,12,16,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step160994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160995⟩, True.intro⟩, step160996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160997⟩, True.intro⟩, step160998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136761 : Forces 17 181 17 [1,3,0,14,0,8,12,0,15,10,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step136762 : Forces 17 181 17 [1,3,0,14,0,8,12,0,15,10,0,9,16,6,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step108510 : Forces 17 181 16 [1,3,0,14,0,8,12,0,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136758⟩, True.intro⟩, step136759⟩, True.intro⟩, True.intro⟩, step136760⟩, True.intro⟩, True.intro⟩, step136761⟩, True.intro⟩, step136762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136763 : Forces 17 181 17 [1,3,0,14,0,8,12,0,0,10,15,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step136764 : Forces 17 181 17 [1,3,16,14,0,8,12,0,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step136765 : Forces 17 181 17 [1,3,0,14,16,8,12,0,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step160999 : Forces 17 181 18 [1,3,0,14,0,8,12,16,0,10,15,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161000 : Forces 17 181 18 [1,3,17,14,0,8,12,16,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step161001 : Forces 17 181 18 [1,3,0,14,17,8,12,16,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step173455 : Forces 17 181 19 [1,3,0,14,0,8,12,16,17,10,15,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173456 : Forces 17 181 19 [1,3,18,14,0,8,12,16,17,10,15,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step173457 : Forces 17 181 19 [1,3,0,14,18,8,12,16,17,10,15,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83543c718838c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step173458 : Forces 17 181 19 [1,3,0,14,0,8,12,16,17,10,15,9,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step161002 : Forces 17 181 18 [1,3,0,14,0,8,12,16,17,10,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step173455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173456⟩, True.intro⟩, step173457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161003 : Forces 17 181 18 [1,3,0,14,0,8,12,16,0,10,15,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136766 : Forces 17 181 17 [1,3,0,14,0,8,12,16,0,10,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step160999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161000⟩, True.intro⟩, step161001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161004 : Forces 17 181 18 [1,3,0,14,0,8,12,0,16,10,15,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161005 : Forces 17 181 18 [1,3,17,14,0,8,12,0,16,10,15,9,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step161006 : Forces 17 181 18 [1,3,0,14,17,8,12,0,16,10,15,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step173459 : Forces 17 181 19 [1,3,0,14,0,8,12,17,16,10,15,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step177102 : Forces 17 181 20 [1,3,18,14,0,8,12,17,16,10,15,9,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177103 : Forces 17 181 20 [1,3,18,14,19,8,12,17,16,10,15,9,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 41 ?_
  decide +kernel

theorem step177104 : Forces 17 181 20 [1,3,18,14,0,8,12,17,16,10,15,9,19,6,5,2] [] Required := by
  refine collision 2 4 12 16 32 ?_
  decide +kernel

theorem step173460 : Forces 17 181 19 [1,3,18,14,0,8,12,17,16,10,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step177102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173461 : Forces 17 181 19 [1,3,0,14,18,8,12,17,16,10,15,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step173462 : Forces 17 181 19 [1,3,0,14,0,8,12,17,16,10,15,9,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step161007 : Forces 17 181 18 [1,3,0,14,0,8,12,17,16,10,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step173459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173460⟩, True.intro⟩, step173461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161008 : Forces 17 181 18 [1,3,0,14,0,8,12,0,16,10,15,9,17,6,5,2] [] Required := by
  refine collision 8 10 11 13 26 ?_
  decide +kernel

theorem step136767 : Forces 17 181 17 [1,3,0,14,0,8,12,0,16,10,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161005⟩, True.intro⟩, step161006⟩, True.intro⟩, True.intro⟩, step161007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136768 : Forces 17 181 17 [1,3,0,14,0,8,12,0,0,10,15,9,16,6,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step108511 : Forces 17 181 16 [1,3,0,14,0,8,12,0,0,10,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136764⟩, True.intro⟩, step136765⟩, True.intro⟩, True.intro⟩, step136766⟩, step136767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108512 : Forces 17 181 16 [1,3,0,14,0,8,12,0,0,10,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step87924 : Forces 17 181 15 [1,3,0,14,0,8,12,0,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108507⟩, True.intro⟩, step108508⟩, True.intro⟩, True.intro⟩, step108509⟩, step108510⟩, True.intro⟩, step108511⟩, True.intro⟩, step108512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108513 : Forces 17 181 16 [1,3,0,0,14,8,12,0,0,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step108514 : Forces 17 181 16 [1,3,15,0,14,8,12,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step108515 : Forces 17 181 16 [1,3,0,15,14,8,12,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(430,p 0x2141ac4282d46592d0714830941442083c718838c2),(215,p 0x10a0d61d316a32b94838a418420a34618830c2),(108,p 0x10a0d61b316a32a948389418420a2c518828c2),(215,p 0x264210)] ?_
  decide +kernel

theorem step136769 : Forces 17 181 17 [1,3,0,0,14,8,12,15,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136770 : Forces 17 181 17 [1,3,16,0,14,8,12,15,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136771 : Forces 17 181 17 [1,3,0,16,14,8,12,15,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b109cb519312814938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c524c34618830c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step161009 : Forces 17 181 18 [1,3,0,0,14,8,12,15,16,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step161010 : Forces 17 181 18 [1,3,17,0,14,8,12,15,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161011 : Forces 17 181 18 [1,3,0,17,14,8,12,15,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step161012 : Forces 17 181 18 [1,3,0,0,14,8,12,15,16,10,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161013 : Forces 17 181 18 [1,3,0,0,14,8,12,15,16,10,0,9,17,6,5,2] [] Required := by
  refine collision 8 10 11 13 26 ?_
  decide +kernel

theorem step136772 : Forces 17 181 17 [1,3,0,0,14,8,12,15,16,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161010⟩, step161011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161012⟩, True.intro⟩, step161013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136773 : Forces 17 181 17 [1,3,0,0,14,8,12,15,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step136774 : Forces 17 181 17 [1,3,0,0,14,8,12,15,0,10,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step108516 : Forces 17 181 16 [1,3,0,0,14,8,12,15,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136770⟩, step136771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136772⟩, True.intro⟩, step136773⟩, True.intro⟩, step136774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136775 : Forces 17 181 17 [1,3,0,0,14,8,12,0,15,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step136776 : Forces 17 181 17 [1,3,16,0,14,8,12,0,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136777 : Forces 17 181 17 [1,3,0,16,14,8,12,0,15,10,0,9,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b109ab50c5a4b94838a418420a34618830c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step161014 : Forces 17 181 18 [1,3,0,0,14,8,12,16,15,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step161015 : Forces 17 181 18 [1,3,17,0,14,8,12,16,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161016 : Forces 17 181 18 [1,3,0,17,14,8,12,16,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step161017 : Forces 17 181 18 [1,3,0,0,14,8,12,16,15,10,17,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step161018 : Forces 17 181 18 [1,3,0,0,14,8,12,16,15,10,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136778 : Forces 17 181 17 [1,3,0,0,14,8,12,16,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161015⟩, step161016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161017⟩, True.intro⟩, step161018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136779 : Forces 17 181 17 [1,3,0,0,14,8,12,0,15,10,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step136780 : Forces 17 181 17 [1,3,0,0,14,8,12,0,15,10,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step108517 : Forces 17 181 16 [1,3,0,0,14,8,12,0,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136776⟩, step136777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136778⟩, True.intro⟩, True.intro⟩, step136779⟩, True.intro⟩, step136780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108518 : Forces 17 181 16 [1,3,0,0,14,8,12,0,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 34 ?_
  decide +kernel

theorem step108519 : Forces 17 181 16 [1,3,0,0,14,8,12,0,0,10,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290612828f34618830c2),(4,p 0x84d5a8cae5a0e290610828f34618830c2),(12,p 0x74d5a8cae520e250610828f34518828c2),(8,p 0x3262d45d5250710830b24418820c2),(4,p 0x192d6a2a89083891c318818c2),(2,p 0xb5ac99084091c318818c2)] ?_
  decide +kernel

theorem step87925 : Forces 17 181 15 [1,3,0,0,14,8,12,0,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108514⟩, step108515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108516⟩, step108517⟩, True.intro⟩, step108518⟩, True.intro⟩, step108519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108520 : Forces 17 181 16 [1,3,0,0,0,8,12,14,0,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step108521 : Forces 17 181 16 [1,3,15,0,0,8,12,14,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step136781 : Forces 17 181 17 [1,3,0,15,0,8,12,14,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136782 : Forces 17 181 17 [1,3,16,15,0,8,12,14,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step136783 : Forces 17 181 17 [1,3,0,15,16,8,12,14,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(654,p 0x8506b109cb519312814938a4984a4a3c618830c2),(94,p 0x4283586cc5a8c94940a49c4a4c34518828c2),(187,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step136784 : Forces 17 181 17 [1,3,0,15,0,8,12,14,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step136785 : Forces 17 181 17 [1,3,0,15,0,8,12,14,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step136786 : Forces 17 181 17 [1,3,0,15,0,8,12,14,0,10,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step108522 : Forces 17 181 16 [1,3,0,15,0,8,12,14,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136782⟩, True.intro⟩, step136783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136784⟩, True.intro⟩, step136785⟩, True.intro⟩, step136786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136787 : Forces 17 181 17 [1,3,0,0,15,8,12,14,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136788 : Forces 17 181 17 [1,3,16,0,15,8,12,14,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136789 : Forces 17 181 17 [1,3,0,16,15,8,12,14,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(654,p 0x8506b109cb519312814938a4984a4a3c618830c2),(94,p 0x4283586cc5a8c94940a49c4a4c34518828c2),(187,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step136790 : Forces 17 181 17 [1,3,0,0,15,8,12,14,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step136791 : Forces 17 181 17 [1,3,0,0,15,8,12,14,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step136792 : Forces 17 181 17 [1,3,0,0,15,8,12,14,0,10,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292612928f34618830c2),(4,p 0x21356a325a502d2714930f34618830c2),(12,p 0x1d356a325a50292712930f34518828c2),(8,p 0xc98b517292812938b24418820c2),(4,p 0x192d6a1494891c318818c2),(2,p 0x2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step108523 : Forces 17 181 16 [1,3,0,0,15,8,12,14,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136788⟩, step136789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136790⟩, True.intro⟩, step136791⟩, True.intro⟩, step136792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136793 : Forces 17 181 17 [1,3,0,0,0,8,12,14,15,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136794 : Forces 17 181 17 [1,3,16,0,0,8,12,14,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161019 : Forces 17 181 18 [1,3,0,16,0,8,12,14,15,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step161020 : Forces 17 181 18 [1,3,17,16,0,8,12,14,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161021 : Forces 17 181 18 [1,3,0,16,17,8,12,14,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step161022 : Forces 17 181 18 [1,3,0,16,0,8,12,14,15,10,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step161023 : Forces 17 181 18 [1,3,0,16,0,8,12,14,15,10,0,9,17,6,5,2] [] Required := by
  refine collision 7 10 11 16 39 ?_
  decide +kernel

theorem step136795 : Forces 17 181 17 [1,3,0,16,0,8,12,14,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161020⟩, True.intro⟩, step161021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161022⟩, True.intro⟩, step161023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161024 : Forces 17 181 18 [1,3,0,0,16,8,12,14,15,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step161025 : Forces 17 181 18 [1,3,17,0,16,8,12,14,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161026 : Forces 17 181 18 [1,3,0,17,16,8,12,14,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step161027 : Forces 17 181 18 [1,3,0,0,16,8,12,14,15,10,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step161028 : Forces 17 181 18 [1,3,0,0,16,8,12,14,15,10,0,9,17,6,5,2] [] Required := by
  refine collision 7 10 11 16 39 ?_
  decide +kernel

theorem step136796 : Forces 17 181 17 [1,3,0,0,16,8,12,14,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161025⟩, step161026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161027⟩, True.intro⟩, step161028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136797 : Forces 17 181 17 [1,3,0,0,0,8,12,14,15,10,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step136798 : Forces 17 181 17 [1,3,0,0,0,8,12,14,15,10,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step108524 : Forces 17 181 16 [1,3,0,0,0,8,12,14,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136794⟩, step136795⟩, step136796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136797⟩, True.intro⟩, step136798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108525 : Forces 17 181 16 [1,3,0,0,0,8,12,14,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step108526 : Forces 17 181 16 [1,3,0,0,0,8,12,14,0,10,0,9,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step87926 : Forces 17 181 15 [1,3,0,0,0,8,12,14,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108521⟩, step108522⟩, step108523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108524⟩, True.intro⟩, step108525⟩, True.intro⟩, step108526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108527 : Forces 17 181 16 [1,3,0,0,0,8,12,0,14,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step108528 : Forces 17 181 16 [1,3,15,0,0,8,12,0,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step136799 : Forces 17 181 17 [1,3,0,15,0,8,12,0,14,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step136800 : Forces 17 181 17 [1,3,16,15,0,8,12,0,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136801 : Forces 17 181 17 [1,3,0,15,16,8,12,0,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step161029 : Forces 17 181 18 [1,3,0,15,0,8,12,16,14,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step161030 : Forces 17 181 18 [1,3,17,15,0,8,12,16,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step161031 : Forces 17 181 18 [1,3,0,15,17,8,12,16,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step161032 : Forces 17 181 18 [1,3,0,15,0,8,12,16,14,10,17,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step161033 : Forces 17 181 18 [1,3,0,15,0,8,12,16,14,10,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step136802 : Forces 17 181 17 [1,3,0,15,0,8,12,16,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161030⟩, True.intro⟩, step161031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161032⟩, True.intro⟩, step161033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161034 : Forces 17 181 18 [1,3,0,15,0,8,12,0,14,10,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161035 : Forces 17 181 18 [1,3,17,15,0,8,12,0,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step161036 : Forces 17 181 18 [1,3,0,15,17,8,12,0,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173463 : Forces 17 181 19 [1,3,0,15,0,8,12,17,14,10,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173464 : Forces 17 181 19 [1,3,18,15,0,8,12,17,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step173465 : Forces 17 181 19 [1,3,0,15,18,8,12,17,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step173466 : Forces 17 181 19 [1,3,0,15,0,8,12,17,14,10,16,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161037 : Forces 17 181 18 [1,3,0,15,0,8,12,17,14,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step173463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173464⟩, True.intro⟩, step173465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161038 : Forces 17 181 18 [1,3,0,15,0,8,12,0,14,10,16,9,17,6,5,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step136803 : Forces 17 181 17 [1,3,0,15,0,8,12,0,14,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161035⟩, True.intro⟩, step161036⟩, True.intro⟩, True.intro⟩, step161037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136804 : Forces 17 181 17 [1,3,0,15,0,8,12,0,14,10,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step108529 : Forces 17 181 16 [1,3,0,15,0,8,12,0,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136800⟩, True.intro⟩, step136801⟩, True.intro⟩, True.intro⟩, step136802⟩, True.intro⟩, True.intro⟩, step136803⟩, True.intro⟩, step136804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136805 : Forces 17 181 17 [1,3,0,0,15,8,12,0,14,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step136806 : Forces 17 181 17 [1,3,16,0,15,8,12,0,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161039 : Forces 17 181 18 [1,3,0,16,15,8,12,0,14,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step161040 : Forces 17 181 18 [1,3,17,16,15,8,12,0,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161041 : Forces 17 181 18 [1,3,0,16,15,8,12,17,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step161042 : Forces 17 181 18 [1,3,0,16,15,8,12,0,14,10,17,9,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835641aa1ad4992d0714830941442083c718838c2),(1177,p 0x842018c6)] ?_
  decide +kernel

theorem step161043 : Forces 17 181 18 [1,3,0,16,15,8,12,0,14,10,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step136807 : Forces 17 181 17 [1,3,0,16,15,8,12,0,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161041⟩, True.intro⟩, True.intro⟩, step161042⟩, True.intro⟩, step161043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161044 : Forces 17 181 18 [1,3,0,0,15,8,12,16,14,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step161045 : Forces 17 181 18 [1,3,17,0,15,8,12,16,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161046 : Forces 17 181 18 [1,3,0,17,15,8,12,16,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step161047 : Forces 17 181 18 [1,3,0,0,15,8,12,16,14,10,17,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step161048 : Forces 17 181 18 [1,3,0,0,15,8,12,16,14,10,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step136808 : Forces 17 181 17 [1,3,0,0,15,8,12,16,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161045⟩, step161046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161047⟩, True.intro⟩, step161048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136809 : Forces 17 181 17 [1,3,0,0,15,8,12,0,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step136810 : Forces 17 181 17 [1,3,0,0,15,8,12,0,14,10,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290612828f34618830c2),(4,p 0x426ad431692e5a0e290610828f34618830c2),(12,p 0x3a6ad431692e520e250610828f34518828c2),(8,p 0x19316a16b495250710830b24418820c2),(4,p 0x64b5a889083891c318818c2),(2,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step108530 : Forces 17 181 16 [1,3,0,0,15,8,12,0,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136806⟩, step136807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136808⟩, True.intro⟩, True.intro⟩, step136809⟩, True.intro⟩, step136810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136811 : Forces 17 181 17 [1,3,0,0,0,8,12,15,14,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136812 : Forces 17 181 17 [1,3,16,0,0,8,12,15,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161049 : Forces 17 181 18 [1,3,0,16,0,8,12,15,14,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step161050 : Forces 17 181 18 [1,3,17,16,0,8,12,15,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161051 : Forces 17 181 18 [1,3,0,16,17,8,12,15,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step161052 : Forces 17 181 18 [1,3,0,16,0,8,12,15,14,10,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step161053 : Forces 17 181 18 [1,3,0,16,0,8,12,15,14,10,0,9,17,6,5,2] [] Required := by
  refine collision 7 10 11 16 39 ?_
  decide +kernel

theorem step136813 : Forces 17 181 17 [1,3,0,16,0,8,12,15,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161050⟩, True.intro⟩, step161051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161052⟩, True.intro⟩, step161053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136814 : Forces 17 181 17 [1,3,0,0,16,8,12,15,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136815 : Forces 17 181 17 [1,3,0,0,0,8,12,15,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step136816 : Forces 17 181 17 [1,3,0,0,0,8,12,15,14,10,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step108531 : Forces 17 181 16 [1,3,0,0,0,8,12,15,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136812⟩, step136813⟩, step136814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136815⟩, True.intro⟩, step136816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108532 : Forces 17 181 16 [1,3,0,0,0,8,12,0,14,10,15,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step108533 : Forces 17 181 16 [1,3,0,0,0,8,12,0,14,10,0,9,15,6,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step87927 : Forces 17 181 15 [1,3,0,0,0,8,12,0,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108528⟩, step108529⟩, step108530⟩, True.intro⟩, True.intro⟩, step108531⟩, True.intro⟩, True.intro⟩, step108532⟩, True.intro⟩, step108533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108534 : Forces 17 181 16 [1,3,0,0,0,8,12,0,0,10,14,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41c520c4cf34618830c2),(4,p 0x42835841ab1ad5195cb41c520c44f34618830c2),(12,p 0x42835839ab1ad5195ca41c4a0c44f34518828c2),(8,p 0x109ad61754941c420c3cb24418820c2),(4,p 0xd6b4aa2420e3491c318818c2),(2,p 0x35ad2642102c91c318818c2)] ?_
  decide +kernel

theorem step108535 : Forces 17 181 16 [1,3,15,0,0,8,12,0,0,10,14,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6932108162108)] ?_
  decide +kernel

theorem step108536 : Forces 17 181 16 [1,3,0,15,0,8,12,0,0,10,14,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8cb2520e290622394834618830c2),(715,p 0x990840529418c6),(714,p 0x4c842018c6)] ?_
  decide +kernel

theorem step108537 : Forces 17 181 16 [1,3,0,0,15,8,12,0,0,10,14,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step108538 : Forces 17 181 16 [1,3,0,0,0,8,12,15,0,10,14,9,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x2141ac20d5906a8c98940b49c524c4d134618830c2),(555,p 0xd6b452523491c318818c2),(556,p 0xd6b44a522c91c318818c2),(555,p 0x94a42108)] ?_
  decide +kernel

theorem step108539 : Forces 17 181 16 [1,3,0,0,0,8,12,0,15,10,14,9,0,6,5,2] [] Required := by
  refine priced 9997 [(526,p 0x2141ac20d5906a86b5264b41c520c4d13c618830c2),(527,p 0xd6b442103491c318818c2),(526,p 0xd6b442102c91c318818c2),(1053,p 0x84202108)] ?_
  decide +kernel

theorem step108540 : Forces 17 181 16 [1,3,0,0,0,8,12,0,0,10,14,9,15,6,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step87928 : Forces 17 181 15 [1,3,0,0,0,8,12,0,0,10,14,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108535⟩, step108536⟩, step108537⟩, True.intro⟩, True.intro⟩, step108538⟩, step108539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87929 : Forces 17 181 15 [1,3,0,0,0,8,12,0,0,10,0,9,14,6,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step71369 : Forces 17 181 14 [1,3,0,0,0,8,12,0,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step87922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87923⟩, step87924⟩, step87925⟩, True.intro⟩, True.intro⟩, step87926⟩, step87927⟩, True.intro⟩, step87928⟩, True.intro⟩, step87929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52554 : Forces 17 181 13 [1,3,0,0,0,8,12,0,0,10,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71369
  decide +kernel

theorem step87930 : Forces 17 181 15 [1,3,0,0,0,8,0,12,0,10,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step87931 : Forces 17 181 15 [1,3,14,0,0,8,0,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step87932 : Forces 17 181 15 [1,3,0,14,0,8,0,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x42835884e5a8c98941528e622414834618830c2),(667,p 0x42835864c5a8b94941320e61e314824418820c2),(2000,p 0x5ad625290e738529418c6)] ?_
  decide +kernel

theorem step87933 : Forces 17 181 15 [1,3,0,0,14,8,0,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(579,p 0x42835884e5a8c98941528e612729134618830c2),(82,p 0x42835884e5a8c98941528e612728f34618830c2),(83,p 0x42835864c5a8b94941320e60e728d24418820c2),(82,p 0x35ad16b5894a478e73091c318818c2),(248,p 0x5ad625290e73891c318818c2),(579,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step108541 : Forces 17 181 16 [1,3,0,0,0,8,14,12,0,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step108542 : Forces 17 181 16 [1,3,15,0,0,8,14,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step136817 : Forces 17 181 17 [1,3,0,15,0,8,14,12,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136818 : Forces 17 181 17 [1,3,16,15,0,8,14,12,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step136819 : Forces 17 181 17 [1,3,0,15,16,8,14,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b109cb519312814938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c524c34618830c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step136820 : Forces 17 181 17 [1,3,0,15,0,8,14,12,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step136821 : Forces 17 181 17 [1,3,0,15,0,8,14,12,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step136822 : Forces 17 181 17 [1,3,0,15,0,8,14,12,0,10,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108543 : Forces 17 181 16 [1,3,0,15,0,8,14,12,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136818⟩, True.intro⟩, step136819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136820⟩, True.intro⟩, step136821⟩, True.intro⟩, step136822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136823 : Forces 17 181 17 [1,3,0,0,15,8,14,12,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136824 : Forces 17 181 17 [1,3,16,0,15,8,14,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step136825 : Forces 17 181 17 [1,3,0,16,15,8,14,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(654,p 0x8506b109cb519312814938a4984a4a3c618830c2),(94,p 0x4283586cc5a8c94940a49c4a4c34518828c2),(187,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step136826 : Forces 17 181 17 [1,3,0,0,15,8,14,12,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step136827 : Forces 17 181 17 [1,3,0,0,15,8,14,12,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step136828 : Forces 17 181 17 [1,3,0,0,15,8,14,12,0,10,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108544 : Forces 17 181 16 [1,3,0,0,15,8,14,12,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136824⟩, step136825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136826⟩, True.intro⟩, step136827⟩, True.intro⟩, step136828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136829 : Forces 17 181 17 [1,3,0,0,0,8,14,12,15,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136830 : Forces 17 181 17 [1,3,16,0,0,8,14,12,15,10,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(1176,p 0x2141ac3262d42d691e68841842082102),(589,p 0x1ad6992d6a1a2108),(2353,p 0x2d6b162108)] ?_
  decide +kernel

theorem step136831 : Forces 17 181 17 [1,3,0,16,0,8,14,12,15,10,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(286,p 0x8506b109cb50c5a462d02d6726414834618830c2),(857,p 0x213dac3262d42d691e314824418820c2),(1428,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step161054 : Forces 17 181 18 [1,3,0,0,16,8,14,12,15,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step173467 : Forces 17 181 19 [1,3,17,0,16,8,14,12,15,10,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step173468 : Forces 17 181 19 [1,3,17,18,16,8,14,12,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 2 5 6 10 51 ?_
  decide +kernel

theorem step173469 : Forces 17 181 19 [1,3,17,0,16,8,14,12,15,10,18,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step173470 : Forces 17 181 19 [1,3,17,0,16,8,14,12,15,10,0,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step161055 : Forces 17 181 18 [1,3,17,0,16,8,14,12,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step173467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173469⟩, True.intro⟩, step173470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161056 : Forces 17 181 18 [1,3,0,17,16,8,14,12,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step161057 : Forces 17 181 18 [1,3,0,0,16,8,14,12,15,10,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step161058 : Forces 17 181 18 [1,3,0,0,16,8,14,12,15,10,0,9,17,6,5,2] [] Required := by
  refine collision 7 10 11 15 37 ?_
  decide +kernel

theorem step136832 : Forces 17 181 17 [1,3,0,0,16,8,14,12,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161055⟩, step161056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161057⟩, True.intro⟩, step161058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136833 : Forces 17 181 17 [1,3,0,0,0,8,14,12,15,10,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step136834 : Forces 17 181 17 [1,3,0,0,0,8,14,12,15,10,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step108545 : Forces 17 181 16 [1,3,0,0,0,8,14,12,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136830⟩, step136831⟩, step136832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136833⟩, True.intro⟩, step136834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108546 : Forces 17 181 16 [1,3,0,0,0,8,14,12,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step108547 : Forces 17 181 16 [1,3,0,0,0,8,14,12,0,10,0,9,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step87934 : Forces 17 181 15 [1,3,0,0,0,8,14,12,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108542⟩, step108543⟩, step108544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108545⟩, True.intro⟩, step108546⟩, True.intro⟩, step108547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108548 : Forces 17 181 16 [1,3,0,0,0,8,0,12,14,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step108549 : Forces 17 181 16 [1,3,15,0,0,8,0,12,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step108550 : Forces 17 181 16 [1,3,0,15,0,8,0,12,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 80 [(1,p 0x2141ac4272d4316918b41728e626414834618830c2),(2,p 0x2141ac426ad4316918b41528e622394834618830c2),(5,p 0x10a0d619316a16b49320e61e314824418820c2),(14,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step136835 : Forces 17 181 17 [1,3,0,0,15,8,0,12,14,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step136836 : Forces 17 181 17 [1,3,16,0,15,8,0,12,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x10a0d621396a18b48c5a0a94730939478c41862083102),(454,p 0x8506b0c98b50b5a4990730739468841842082102),(1364,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step136837 : Forces 17 181 17 [1,3,0,16,15,8,0,12,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d61f356a18b48c5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step136838 : Forces 17 181 17 [1,3,0,0,15,8,16,12,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step136839 : Forces 17 181 17 [1,3,0,0,15,8,0,12,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step136840 : Forces 17 181 17 [1,3,0,0,15,8,0,12,14,10,0,9,16,6,5,2] [] Required := by
  refine collision 7 10 11 15 36 ?_
  decide +kernel

theorem step108551 : Forces 17 181 16 [1,3,0,0,15,8,0,12,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136836⟩, step136837⟩, True.intro⟩, True.intro⟩, step136838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136839⟩, True.intro⟩, step136840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136841 : Forces 17 181 17 [1,3,0,0,0,8,15,12,14,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136842 : Forces 17 181 17 [1,3,16,0,0,8,15,12,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(1176,p 0x2141ac3262d42d691e68841842082102),(589,p 0x1ad6992d6a1a2108),(2353,p 0x2d6b162108)] ?_
  decide +kernel

theorem step136843 : Forces 17 181 17 [1,3,0,16,0,8,15,12,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(286,p 0x8506b109cb50c5a462d02d6726414834618830c2),(857,p 0x213dac3262d42d691e314824418820c2),(1428,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step136844 : Forces 17 181 17 [1,3,0,0,16,8,15,12,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136845 : Forces 17 181 17 [1,3,0,0,0,8,15,12,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step136846 : Forces 17 181 17 [1,3,0,0,0,8,15,12,14,10,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step108552 : Forces 17 181 16 [1,3,0,0,0,8,15,12,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136842⟩, step136843⟩, step136844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136845⟩, True.intro⟩, step136846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108553 : Forces 17 181 16 [1,3,0,0,0,8,0,12,14,10,15,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step108554 : Forces 17 181 16 [1,3,0,0,0,8,0,12,14,10,0,9,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step87935 : Forces 17 181 15 [1,3,0,0,0,8,0,12,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108549⟩, step108550⟩, step108551⟩, True.intro⟩, step108552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108553⟩, True.intro⟩, step108554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87936 : Forces 17 181 15 [1,3,0,0,0,8,0,12,0,10,14,9,0,6,5,2] [] Required := by
  refine priced 9998 [(143,p 0x42835841ab1cd51931282e51cc4d134618830c2),(571,p 0x42835841ab1cd51931282e51cc44f34618830c2),(429,p 0x94a439ce2c91c318818c2),(143,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step87937 : Forces 17 181 15 [1,3,0,0,0,8,0,12,0,10,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71370 : Forces 17 181 14 [1,3,0,0,0,8,0,12,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step87930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87931⟩, step87932⟩, step87933⟩, True.intro⟩, step87934⟩, True.intro⟩, step87935⟩, True.intro⟩, step87936⟩, True.intro⟩, step87937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52555 : Forces 17 181 13 [1,3,0,0,0,8,0,12,0,10,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71370
  decide +kernel

end Pure17L181
