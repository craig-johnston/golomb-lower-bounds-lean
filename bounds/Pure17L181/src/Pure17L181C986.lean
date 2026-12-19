import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88546 : Forces 17 181 15 [1,3,0,0,0,12,8,0,0,10,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step88547 : Forces 17 181 15 [1,3,14,0,0,12,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step109871 : Forces 17 181 16 [1,3,0,14,0,12,8,0,0,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109872 : Forces 17 181 16 [1,3,15,14,0,12,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step109873 : Forces 17 181 16 [1,3,0,14,15,12,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(256,p 0x2141ac4282d46592d0714830941442083c718838c2),(257,p 0x2141ac4272d46592d0714830941442083c718838c2),(256,p 0x10a0d61b316a32a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step138809 : Forces 17 181 17 [1,3,0,14,0,12,8,15,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step138810 : Forces 17 181 17 [1,3,16,14,0,12,8,15,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138811 : Forces 17 181 17 [1,3,0,14,16,12,8,15,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step162660 : Forces 17 181 18 [1,3,0,14,0,12,8,15,16,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step162661 : Forces 17 181 18 [1,3,17,14,0,12,8,15,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step162662 : Forces 17 181 18 [1,3,0,14,17,12,8,15,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step162663 : Forces 17 181 18 [1,3,0,14,0,12,8,15,16,10,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162664 : Forces 17 181 18 [1,3,0,14,0,12,8,15,16,10,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step138812 : Forces 17 181 17 [1,3,0,14,0,12,8,15,16,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162661⟩, True.intro⟩, step162662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162663⟩, True.intro⟩, step162664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138813 : Forces 17 181 17 [1,3,0,14,0,12,8,15,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step138814 : Forces 17 181 17 [1,3,0,14,0,12,8,15,0,10,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step109874 : Forces 17 181 16 [1,3,0,14,0,12,8,15,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138810⟩, True.intro⟩, step138811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138812⟩, True.intro⟩, step138813⟩, True.intro⟩, step138814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138815 : Forces 17 181 17 [1,3,0,14,0,12,8,0,15,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step138816 : Forces 17 181 17 [1,3,16,14,0,12,8,0,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138817 : Forces 17 181 17 [1,3,0,14,16,12,8,0,15,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step162665 : Forces 17 181 18 [1,3,0,14,0,12,8,16,15,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step162666 : Forces 17 181 18 [1,3,17,14,0,12,8,16,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step162667 : Forces 17 181 18 [1,3,0,14,17,12,8,16,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step162668 : Forces 17 181 18 [1,3,0,14,0,12,8,16,15,10,17,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step162669 : Forces 17 181 18 [1,3,0,14,0,12,8,16,15,10,0,9,17,6,5,2] [] Required := by
  refine collision 6 9 11 16 39 ?_
  decide +kernel

theorem step138818 : Forces 17 181 17 [1,3,0,14,0,12,8,16,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162666⟩, True.intro⟩, step162667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162668⟩, True.intro⟩, step162669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138819 : Forces 17 181 17 [1,3,0,14,0,12,8,0,15,10,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138820 : Forces 17 181 17 [1,3,0,14,0,12,8,0,15,10,0,9,16,6,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step109875 : Forces 17 181 16 [1,3,0,14,0,12,8,0,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138816⟩, True.intro⟩, step138817⟩, True.intro⟩, True.intro⟩, step138818⟩, True.intro⟩, True.intro⟩, step138819⟩, True.intro⟩, step138820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138821 : Forces 17 181 17 [1,3,0,14,0,12,8,0,0,10,15,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step138822 : Forces 17 181 17 [1,3,16,14,0,12,8,0,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step138823 : Forces 17 181 17 [1,3,0,14,16,12,8,0,0,10,15,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step138824 : Forces 17 181 17 [1,3,0,14,0,12,8,16,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step162670 : Forces 17 181 18 [1,3,0,14,0,12,8,0,16,10,15,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162671 : Forces 17 181 18 [1,3,17,14,0,12,8,0,16,10,15,9,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step162672 : Forces 17 181 18 [1,3,0,14,17,12,8,0,16,10,15,9,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835641aa1ad4992d0714830941442083c718838c2),(1177,p 0x842018c6)] ?_
  decide +kernel

theorem step162673 : Forces 17 181 18 [1,3,0,14,0,12,8,17,16,10,15,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step162674 : Forces 17 181 18 [1,3,0,14,0,12,8,0,16,10,15,9,17,6,5,2] [] Required := by
  refine collision 8 10 11 13 26 ?_
  decide +kernel

theorem step138825 : Forces 17 181 17 [1,3,0,14,0,12,8,0,16,10,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162671⟩, True.intro⟩, step162672⟩, True.intro⟩, True.intro⟩, step162673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138826 : Forces 17 181 17 [1,3,0,14,0,12,8,0,0,10,15,9,16,6,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step109876 : Forces 17 181 16 [1,3,0,14,0,12,8,0,0,10,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138822⟩, True.intro⟩, step138823⟩, True.intro⟩, True.intro⟩, step138824⟩, step138825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109877 : Forces 17 181 16 [1,3,0,14,0,12,8,0,0,10,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step88548 : Forces 17 181 15 [1,3,0,14,0,12,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step109871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109872⟩, True.intro⟩, step109873⟩, True.intro⟩, True.intro⟩, step109874⟩, step109875⟩, True.intro⟩, step109876⟩, True.intro⟩, step109877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109878 : Forces 17 181 16 [1,3,0,0,14,12,8,0,0,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step109879 : Forces 17 181 16 [1,3,15,0,14,12,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step109880 : Forces 17 181 16 [1,3,0,15,14,12,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(256,p 0x2141ac4282d46592d0714830941442083c718838c2),(257,p 0x2141ac4272d46592d0714830941442083c718838c2),(256,p 0x10a0d61b316a32a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step138827 : Forces 17 181 17 [1,3,0,0,14,12,8,15,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138828 : Forces 17 181 17 [1,3,16,0,14,12,8,15,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138829 : Forces 17 181 17 [1,3,0,16,14,12,8,15,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step138830 : Forces 17 181 17 [1,3,0,0,14,12,8,15,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step138831 : Forces 17 181 17 [1,3,0,0,14,12,8,15,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step138832 : Forces 17 181 17 [1,3,0,0,14,12,8,15,0,10,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292612928f34618830c2),(4,p 0x21356a325a502d2714930f34618830c2),(12,p 0x1d356a325a50292712930f34518828c2),(8,p 0xc98b517292812938b24418820c2),(4,p 0x192d6a1494891c318818c2),(2,p 0x2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step109881 : Forces 17 181 16 [1,3,0,0,14,12,8,15,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138828⟩, step138829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138830⟩, True.intro⟩, step138831⟩, True.intro⟩, step138832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138833 : Forces 17 181 17 [1,3,0,0,14,12,8,0,15,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step138834 : Forces 17 181 17 [1,3,16,0,14,12,8,0,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138835 : Forces 17 181 17 [1,3,0,16,14,12,8,0,15,10,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x10a0d621416a1ab4992d0714830a41442083c718838c2),(492,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(328,p 0x16b58842018c6),(327,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step162675 : Forces 17 181 18 [1,3,0,0,14,12,8,16,15,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step162676 : Forces 17 181 18 [1,3,17,0,14,12,8,16,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162677 : Forces 17 181 18 [1,3,0,17,14,12,8,16,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step162678 : Forces 17 181 18 [1,3,0,0,14,12,8,16,15,10,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step162679 : Forces 17 181 18 [1,3,0,0,14,12,8,16,15,10,0,9,17,6,5,2] [] Required := by
  refine collision 6 9 11 16 39 ?_
  decide +kernel

theorem step138836 : Forces 17 181 17 [1,3,0,0,14,12,8,16,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162676⟩, step162677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162678⟩, True.intro⟩, step162679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138837 : Forces 17 181 17 [1,3,0,0,14,12,8,0,15,10,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138838 : Forces 17 181 17 [1,3,0,0,14,12,8,0,15,10,0,9,16,6,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step109882 : Forces 17 181 16 [1,3,0,0,14,12,8,0,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138834⟩, step138835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138836⟩, True.intro⟩, True.intro⟩, step138837⟩, True.intro⟩, step138838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109883 : Forces 17 181 16 [1,3,0,0,14,12,8,0,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 34 ?_
  decide +kernel

theorem step109884 : Forces 17 181 16 [1,3,0,0,14,12,8,0,0,10,0,9,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step88549 : Forces 17 181 15 [1,3,0,0,14,12,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step109878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109879⟩, step109880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109881⟩, step109882⟩, True.intro⟩, step109883⟩, True.intro⟩, step109884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109885 : Forces 17 181 16 [1,3,0,0,0,12,8,14,0,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step109886 : Forces 17 181 16 [1,3,15,0,0,12,8,14,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step138839 : Forces 17 181 17 [1,3,0,15,0,12,8,14,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step138840 : Forces 17 181 17 [1,3,16,15,0,12,8,14,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step138841 : Forces 17 181 17 [1,3,0,15,16,12,8,14,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step162680 : Forces 17 181 18 [1,3,0,15,0,12,8,14,16,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step162681 : Forces 17 181 18 [1,3,17,15,0,12,8,14,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162682 : Forces 17 181 18 [1,3,0,15,17,12,8,14,16,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step162683 : Forces 17 181 18 [1,3,0,15,0,12,8,14,16,10,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162684 : Forces 17 181 18 [1,3,0,15,0,12,8,14,16,10,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138842 : Forces 17 181 17 [1,3,0,15,0,12,8,14,16,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162681⟩, True.intro⟩, step162682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162683⟩, True.intro⟩, step162684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162685 : Forces 17 181 18 [1,3,0,15,0,12,8,14,0,10,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162686 : Forces 17 181 18 [1,3,17,15,0,12,8,14,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step174072 : Forces 17 181 19 [1,3,0,15,17,12,8,14,0,10,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174073 : Forces 17 181 19 [1,3,18,15,17,12,8,14,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step174074 : Forces 17 181 19 [1,3,0,15,17,12,8,14,18,10,16,9,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 44 ?_
  decide +kernel

theorem step174075 : Forces 17 181 19 [1,3,0,15,17,12,8,14,0,10,16,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162687 : Forces 17 181 18 [1,3,0,15,17,12,8,14,0,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step174072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174076 : Forces 17 181 19 [1,3,0,15,0,12,8,14,17,10,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174077 : Forces 17 181 19 [1,3,18,15,0,12,8,14,17,10,16,9,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step174078 : Forces 17 181 19 [1,3,0,15,18,12,8,14,17,10,16,9,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step174079 : Forces 17 181 19 [1,3,0,15,0,12,8,14,17,10,16,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step162688 : Forces 17 181 18 [1,3,0,15,0,12,8,14,17,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step174076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174077⟩, True.intro⟩, step174078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162689 : Forces 17 181 18 [1,3,0,15,0,12,8,14,0,10,16,9,17,6,5,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step138843 : Forces 17 181 17 [1,3,0,15,0,12,8,14,0,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162686⟩, True.intro⟩, step162687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138844 : Forces 17 181 17 [1,3,0,15,0,12,8,14,0,10,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109887 : Forces 17 181 16 [1,3,0,15,0,12,8,14,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138840⟩, True.intro⟩, step138841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138842⟩, True.intro⟩, step138843⟩, True.intro⟩, step138844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138845 : Forces 17 181 17 [1,3,0,0,15,12,8,14,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138846 : Forces 17 181 17 [1,3,16,0,15,12,8,14,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138847 : Forces 17 181 17 [1,3,0,16,15,12,8,14,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step162690 : Forces 17 181 18 [1,3,0,0,15,12,8,14,16,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step162691 : Forces 17 181 18 [1,3,17,0,15,12,8,14,16,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162692 : Forces 17 181 18 [1,3,0,17,15,12,8,14,16,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step162693 : Forces 17 181 18 [1,3,0,0,15,12,8,14,16,10,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162694 : Forces 17 181 18 [1,3,0,0,15,12,8,14,16,10,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138848 : Forces 17 181 17 [1,3,0,0,15,12,8,14,16,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162691⟩, step162692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162693⟩, True.intro⟩, step162694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138849 : Forces 17 181 17 [1,3,0,0,15,12,8,14,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step138850 : Forces 17 181 17 [1,3,0,0,15,12,8,14,0,10,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109888 : Forces 17 181 16 [1,3,0,0,15,12,8,14,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138846⟩, step138847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138848⟩, True.intro⟩, step138849⟩, True.intro⟩, step138850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138851 : Forces 17 181 17 [1,3,0,0,0,12,8,14,15,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step138852 : Forces 17 181 17 [1,3,16,0,0,12,8,14,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138853 : Forces 17 181 17 [1,3,0,16,0,12,8,14,15,10,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(556,p 0x42835874c5a862d22d682239482c518828c2),(555,p 0x2141ac3262d42d691e314824418820c2),(1667,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step162695 : Forces 17 181 18 [1,3,0,0,16,12,8,14,15,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step162696 : Forces 17 181 18 [1,3,17,0,16,12,8,14,15,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162697 : Forces 17 181 18 [1,3,0,17,16,12,8,14,15,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step162698 : Forces 17 181 18 [1,3,0,0,16,12,8,14,15,10,17,9,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step162699 : Forces 17 181 18 [1,3,0,0,16,12,8,14,15,10,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138854 : Forces 17 181 17 [1,3,0,0,16,12,8,14,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162696⟩, step162697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162698⟩, True.intro⟩, step162699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138855 : Forces 17 181 17 [1,3,0,0,0,12,8,14,15,10,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138856 : Forces 17 181 17 [1,3,0,0,0,12,8,14,15,10,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step109889 : Forces 17 181 16 [1,3,0,0,0,12,8,14,15,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138852⟩, step138853⟩, step138854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138855⟩, True.intro⟩, step138856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109890 : Forces 17 181 16 [1,3,0,0,0,12,8,14,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step109891 : Forces 17 181 16 [1,3,0,0,0,12,8,14,0,10,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step88550 : Forces 17 181 15 [1,3,0,0,0,12,8,14,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step109885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109886⟩, step109887⟩, step109888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109889⟩, True.intro⟩, step109890⟩, True.intro⟩, step109891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109892 : Forces 17 181 16 [1,3,0,0,0,12,8,0,14,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step109893 : Forces 17 181 16 [1,3,15,0,0,12,8,0,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step138857 : Forces 17 181 17 [1,3,0,15,0,12,8,0,14,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step138858 : Forces 17 181 17 [1,3,16,15,0,12,8,0,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138859 : Forces 17 181 17 [1,3,0,15,16,12,8,0,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step138860 : Forces 17 181 17 [1,3,0,15,0,12,8,16,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step162700 : Forces 17 181 18 [1,3,0,15,0,12,8,0,14,10,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162701 : Forces 17 181 18 [1,3,17,15,0,12,8,0,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step174080 : Forces 17 181 19 [1,3,0,15,17,12,8,0,14,10,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174081 : Forces 17 181 19 [1,3,18,15,17,12,8,0,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step174082 : Forces 17 181 19 [1,3,0,15,17,12,8,18,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step174083 : Forces 17 181 19 [1,3,0,15,17,12,8,0,14,10,16,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162702 : Forces 17 181 18 [1,3,0,15,17,12,8,0,14,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step174080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162703 : Forces 17 181 18 [1,3,0,15,0,12,8,17,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162704 : Forces 17 181 18 [1,3,0,15,0,12,8,0,14,10,16,9,17,6,5,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step138861 : Forces 17 181 17 [1,3,0,15,0,12,8,0,14,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162701⟩, True.intro⟩, step162702⟩, True.intro⟩, True.intro⟩, step162703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138862 : Forces 17 181 17 [1,3,0,15,0,12,8,0,14,10,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step109894 : Forces 17 181 16 [1,3,0,15,0,12,8,0,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138858⟩, True.intro⟩, step138859⟩, True.intro⟩, True.intro⟩, step138860⟩, True.intro⟩, True.intro⟩, step138861⟩, True.intro⟩, step138862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138863 : Forces 17 181 17 [1,3,0,0,15,12,8,0,14,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step138864 : Forces 17 181 17 [1,3,16,0,15,12,8,0,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138865 : Forces 17 181 17 [1,3,0,16,15,12,8,0,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step138866 : Forces 17 181 17 [1,3,0,0,15,12,8,16,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step138867 : Forces 17 181 17 [1,3,0,0,15,12,8,0,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step138868 : Forces 17 181 17 [1,3,0,0,15,12,8,0,14,10,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109895 : Forces 17 181 16 [1,3,0,0,15,12,8,0,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138864⟩, step138865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138866⟩, True.intro⟩, True.intro⟩, step138867⟩, True.intro⟩, step138868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138869 : Forces 17 181 17 [1,3,0,0,0,12,8,15,14,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step138870 : Forces 17 181 17 [1,3,16,0,0,12,8,15,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138871 : Forces 17 181 17 [1,3,0,16,0,12,8,15,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(556,p 0x42835874c5a862d22d682239482c518828c2),(555,p 0x2141ac3262d42d691e314824418820c2),(1667,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step162705 : Forces 17 181 18 [1,3,0,0,16,12,8,15,14,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step162706 : Forces 17 181 18 [1,3,17,0,16,12,8,15,14,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162707 : Forces 17 181 18 [1,3,0,17,16,12,8,15,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step162708 : Forces 17 181 18 [1,3,0,0,16,12,8,15,14,10,17,9,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step162709 : Forces 17 181 18 [1,3,0,0,16,12,8,15,14,10,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138872 : Forces 17 181 17 [1,3,0,0,16,12,8,15,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162706⟩, step162707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162708⟩, True.intro⟩, step162709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138873 : Forces 17 181 17 [1,3,0,0,0,12,8,15,14,10,16,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step138874 : Forces 17 181 17 [1,3,0,0,0,12,8,15,14,10,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step109896 : Forces 17 181 16 [1,3,0,0,0,12,8,15,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138870⟩, step138871⟩, step138872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138873⟩, True.intro⟩, step138874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109897 : Forces 17 181 16 [1,3,0,0,0,12,8,0,14,10,15,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step109898 : Forces 17 181 16 [1,3,0,0,0,12,8,0,14,10,0,9,15,6,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step88551 : Forces 17 181 15 [1,3,0,0,0,12,8,0,14,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step109892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109893⟩, step109894⟩, step109895⟩, True.intro⟩, True.intro⟩, step109896⟩, True.intro⟩, True.intro⟩, step109897⟩, True.intro⟩, step109898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88552 : Forces 17 181 15 [1,3,0,0,0,12,8,0,0,10,14,9,0,6,5,2] [] Required := by
  refine priced 10000 [(452,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(113,p 0x42835841ab1cd5195ca41c4a0c44f2c518828c2),(452,p 0xd6b4aa2420e2c91c318818c2),(282,p 0x35ad2642102c91c318818c2)] ?_
  decide +kernel

theorem step88553 : Forces 17 181 15 [1,3,0,0,0,12,8,0,0,10,0,9,14,6,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step71447 : Forces 17 181 14 [1,3,0,0,0,12,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step88546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88547⟩, step88548⟩, step88549⟩, True.intro⟩, True.intro⟩, step88550⟩, step88551⟩, True.intro⟩, step88552⟩, True.intro⟩, step88553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52806 : Forces 17 181 13 [1,3,0,0,0,12,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71447
  decide +kernel

theorem step88554 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,10,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step88555 : Forces 17 181 15 [1,3,14,0,0,0,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step88556 : Forces 17 181 15 [1,3,0,14,0,0,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(75,p 0x4283587cd5a8c96940a49c9a239482c518828c2),(821,p 0x42835874c5a8c96940a49c9a239482c518828c2),(149,p 0x42735864c5a8a94940949c89e294824418820c2),(298,p 0x5ad625291a294a1c318818c2),(150,p 0x5ad634529418c6),(746,p 0xb5ac318c)] ?_
  decide +kernel

theorem step88557 : Forces 17 181 15 [1,3,0,0,14,0,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835874c5a8c96940a49c990628f2c518828c2),(477,p 0x35ad325ad425290e63091c318818c2)] ?_
  decide +kernel

theorem step109899 : Forces 17 181 16 [1,3,0,0,0,14,8,12,0,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step109900 : Forces 17 181 16 [1,3,15,0,0,14,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step138875 : Forces 17 181 17 [1,3,0,15,0,14,8,12,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step138876 : Forces 17 181 17 [1,3,16,15,0,14,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step138877 : Forces 17 181 17 [1,3,0,15,16,14,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step138878 : Forces 17 181 17 [1,3,0,15,0,14,8,12,16,10,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(556,p 0x42835874c5a862d22d682239482c518828c2),(555,p 0x2141ac3262d42d691e314824418820c2),(1667,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step162710 : Forces 17 181 18 [1,3,0,15,0,14,8,12,0,10,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162711 : Forces 17 181 18 [1,3,17,15,0,14,8,12,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step174084 : Forces 17 181 19 [1,3,0,15,17,14,8,12,0,10,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174085 : Forces 17 181 19 [1,3,18,15,17,14,8,12,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step174086 : Forces 17 181 19 [1,3,0,15,17,14,8,12,18,10,16,9,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b073562c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step174087 : Forces 17 181 19 [1,3,0,15,17,14,8,12,0,10,16,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step162712 : Forces 17 181 18 [1,3,0,15,17,14,8,12,0,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step174084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162713 : Forces 17 181 18 [1,3,0,15,0,14,8,12,17,10,16,9,0,6,5,2] [] Required := by
  refine priced 10000 [(769,p 0x42835839ab2239482c518828c2),(385,p 0x2139ac1e294824418820c2),(769,p 0x529418c6)] ?_
  decide +kernel

theorem step162714 : Forces 17 181 18 [1,3,0,15,0,14,8,12,0,10,16,9,17,6,5,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step138879 : Forces 17 181 17 [1,3,0,15,0,14,8,12,0,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162711⟩, True.intro⟩, step162712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138880 : Forces 17 181 17 [1,3,0,15,0,14,8,12,0,10,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109901 : Forces 17 181 16 [1,3,0,15,0,14,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138876⟩, True.intro⟩, step138877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138878⟩, True.intro⟩, step138879⟩, True.intro⟩, step138880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138881 : Forces 17 181 17 [1,3,0,0,15,14,8,12,0,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138882 : Forces 17 181 17 [1,3,16,0,15,14,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step138883 : Forces 17 181 17 [1,3,0,16,15,14,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step138884 : Forces 17 181 17 [1,3,0,0,15,14,8,12,16,10,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x2141ac3a62d4316916b40f2c518828c2),(477,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step162715 : Forces 17 181 18 [1,3,0,0,15,14,8,12,0,10,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step162716 : Forces 17 181 18 [1,3,17,0,15,14,8,12,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step174088 : Forces 17 181 19 [1,3,0,17,15,14,8,12,0,10,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174089 : Forces 17 181 19 [1,3,18,17,15,14,8,12,0,10,16,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 35 ?_
  decide +kernel

theorem step174090 : Forces 17 181 19 [1,3,0,17,15,14,8,12,18,10,16,9,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b073562c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step174091 : Forces 17 181 19 [1,3,0,17,15,14,8,12,0,10,16,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162717 : Forces 17 181 18 [1,3,0,17,15,14,8,12,0,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step174088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162718 : Forces 17 181 18 [1,3,0,0,15,14,8,12,17,10,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step162719 : Forces 17 181 18 [1,3,0,0,15,14,8,12,0,10,16,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 37 ?_
  decide +kernel

theorem step138885 : Forces 17 181 17 [1,3,0,0,15,14,8,12,0,10,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step162715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162716⟩, step162717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138886 : Forces 17 181 17 [1,3,0,0,15,14,8,12,0,10,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109902 : Forces 17 181 16 [1,3,0,0,15,14,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138882⟩, step138883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138884⟩, True.intro⟩, step138885⟩, True.intro⟩, step138886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109903 : Forces 17 181 16 [1,3,0,0,0,14,8,12,15,10,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x8506b0e98b50c5a45ad044f2c518828c2),(477,p 0x35ad325ad42c91c318818c2)] ?_
  decide +kernel

theorem step109904 : Forces 17 181 16 [1,3,0,0,0,14,8,12,0,10,15,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step109905 : Forces 17 181 16 [1,3,0,0,0,14,8,12,0,10,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step88558 : Forces 17 181 15 [1,3,0,0,0,14,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step109899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109900⟩, step109901⟩, step109902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109903⟩, True.intro⟩, step109904⟩, True.intro⟩, step109905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88559 : Forces 17 181 15 [1,3,0,0,0,0,8,12,14,10,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(155,p 0x42835884e5a862d2316816b3954cf2c518828c2),(388,p 0x2141ac3662d4316916b41344f2c518828c2),(542,p 0x10a0d619316a16b4913cb24418820c2),(1861,p 0x2d6b1a59218c6),(232,p 0x1a294a)] ?_
  decide +kernel

theorem step88560 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,10,14,9,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x42835841ab1cd519312816939545134518828c2),(2,p 0x4283583dab1ad5192d2814939344f2c518828c2),(2,p 0x35ad12948f2c91c318818c2),(5,p 0x25291a59218c6),(1,p 0x1a59218c6)] ?_
  decide +kernel

theorem step88561 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,10,0,9,14,6,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step71448 : Forces 17 181 14 [1,3,0,0,0,0,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step88554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88555⟩, step88556⟩, step88557⟩, step88558⟩, True.intro⟩, True.intro⟩, step88559⟩, True.intro⟩, step88560⟩, True.intro⟩, step88561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52807 : Forces 17 181 13 [1,3,0,0,0,0,8,12,0,10,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71448
  decide +kernel

end Pure17L181
