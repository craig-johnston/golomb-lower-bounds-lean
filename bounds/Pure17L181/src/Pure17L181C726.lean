import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47690 : Forces 17 181 13 [1,3,0,0,0,11,0,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step47691 : Forces 17 181 13 [1,3,12,0,0,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step83935 : Forces 17 181 15 [1,3,0,12,0,11,0,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step83936 : Forces 17 181 15 [1,3,14,12,0,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x213dac3262d45ca4a0890730f18a40a51852882942),(476,p 0x426b5864c5a8a94941120e61a3148),(1429,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step83937 : Forces 17 181 15 [1,3,0,12,14,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131635 : Forces 17 181 17 [1,3,0,12,0,11,14,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131636 : Forces 17 181 17 [1,3,16,12,0,11,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x7cd6b0c98b51529281e3148),(1,p 0x7cd6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step131637 : Forces 17 181 17 [1,3,0,12,16,11,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x8506b109ab519312816938a4984a4a34618830c2),(209,p 0x42835884d5a8c96940b49c524c34618830c2),(416,p 0x42835874d5a8c96940a49c524c34618830c2)] ?_
  decide +kernel

theorem step131638 : Forces 17 181 17 [1,3,0,12,0,11,14,9,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step131639 : Forces 17 181 17 [1,3,0,12,0,11,14,9,0,6,16,10,0,8,5,2] [] Required := by
  refine priced 10001 [(500,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(167,p 0x8506b06b5664b4a0524e25262239482c518828c2),(83,p 0x2139ac2e525025271a314824418820c2),(333,p 0xe9ad61529281a294824418820c2)] ?_
  decide +kernel

theorem step131640 : Forces 17 181 17 [1,3,0,12,0,11,14,9,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step104350 : Forces 17 181 16 [1,3,0,12,0,11,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131636⟩, True.intro⟩, step131637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131638⟩, True.intro⟩, step131639⟩, True.intro⟩, step131640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83938 : Forces 17 181 15 [1,3,0,12,0,11,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104350
  decide +kernel

theorem step83939 : Forces 17 181 15 [1,3,0,12,0,11,0,9,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(288,p 0x2141ac4272d4316918b41728e626414834618830c2),(225,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(192,p 0x109cd619316a16b49520e61e314824418820c2),(96,p 0x109cd619316a16b49320e61a314824418820c2),(257,p 0x109ad619316a16b49320e61a314824418820c2),(96,p 0x109ad619316a16b49120e61a314824418820c2)] ?_
  decide +kernel

theorem step83940 : Forces 17 181 15 [1,3,0,12,0,11,0,9,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(104,p 0x84d6b0b94941120e61a294824418820c2),(104,p 0x74d6b0b94941120e61a294824418820c2),(105,p 0x74d6b0b9494111ce61a294824418820c2),(104,p 0xd6b4a9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step83941 : Forces 17 181 15 [1,3,0,12,0,11,0,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67896 : Forces 17 181 14 [1,3,0,12,0,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83936⟩, True.intro⟩, step83937⟩, True.intro⟩, step83938⟩, True.intro⟩, step83939⟩, True.intro⟩, step83940⟩, True.intro⟩, step83941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47692 : Forces 17 181 13 [1,3,0,12,0,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67896
  decide +kernel

theorem step83942 : Forces 17 181 15 [1,3,0,0,12,11,0,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step131641 : Forces 17 181 17 [1,3,14,0,12,11,0,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step131642 : Forces 17 181 17 [1,3,14,16,12,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 5002 [(435,p 0x2141ac3a6ad464b4a0a92730839439c8),(217,p 0x35ad325ad429292239cc)] ?_
  decide +kernel

theorem step176985 : Forces 17 181 20 [1,3,14,0,12,11,16,9,0,6,0,10,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step176986 : Forces 17 181 20 [1,3,14,19,12,11,16,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step176987 : Forces 17 181 20 [1,3,14,0,12,11,16,9,19,6,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step176988 : Forces 17 181 20 [1,3,14,0,12,11,16,9,0,6,19,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step176989 : Forces 17 181 20 [1,3,14,0,12,11,16,9,0,6,0,10,19,8,5,2] [] Required := by
  refine collision 5 7 12 14 27 ?_
  decide +kernel

theorem step172519 : Forces 17 181 19 [1,3,14,0,12,11,16,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step176985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176987⟩, True.intro⟩, step176988⟩, True.intro⟩, step176989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157329 : Forces 17 181 18 [1,3,14,0,12,11,16,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 0 3 ?_ step172519
  decide +kernel

theorem step131643 : Forces 17 181 17 [1,3,14,0,12,11,16,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 1 3 ?_ step157329
  decide +kernel

theorem step131644 : Forces 17 181 17 [1,3,14,0,12,11,0,9,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step131645 : Forces 17 181 17 [1,3,14,0,12,11,0,9,0,6,16,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step131646 : Forces 17 181 17 [1,3,14,0,12,11,0,9,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 9999 [(278,p 0x4272d464c4a0a94730839478c41862083102),(555,p 0x366ad464b4a0a92730839468a41852082902),(278,p 0x3262d454a4a0890730739458841842082102)] ?_
  decide +kernel

theorem step104351 : Forces 17 181 16 [1,3,14,0,12,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131642⟩, True.intro⟩, True.intro⟩, step131643⟩, True.intro⟩, step131644⟩, True.intro⟩, step131645⟩, True.intro⟩, step131646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83943 : Forces 17 181 15 [1,3,14,0,12,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104351
  decide +kernel

theorem step83944 : Forces 17 181 15 [1,3,0,14,12,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step83945 : Forces 17 181 15 [1,3,0,0,12,11,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step83946 : Forces 17 181 15 [1,3,0,0,12,11,0,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step83947 : Forces 17 181 15 [1,3,0,0,12,11,0,9,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(74,p 0x2141ac20d5906a8c98941728e61472913c718838c2),(355,p 0x2141ac20d5906a8c98941728e612729134618830c2),(24,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(197,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(24,p 0x2141ac1cd58d6a8c98941524e610728f34618830c2),(564,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step83948 : Forces 17 181 15 [1,3,0,0,12,11,0,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step67897 : Forces 17 181 14 [1,3,0,0,12,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83943⟩, step83944⟩, True.intro⟩, True.intro⟩, step83945⟩, True.intro⟩, step83946⟩, True.intro⟩, step83947⟩, True.intro⟩, step83948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47693 : Forces 17 181 13 [1,3,0,0,12,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67897
  decide +kernel

theorem step83949 : Forces 17 181 15 [1,3,0,0,0,11,12,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step83950 : Forces 17 181 15 [1,3,14,0,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step131647 : Forces 17 181 17 [1,3,0,14,0,11,12,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157330 : Forces 17 181 18 [1,3,16,14,0,11,12,9,0,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step172520 : Forces 17 181 19 [1,3,16,14,17,11,12,9,0,6,0,10,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step172521 : Forces 17 181 19 [1,3,16,14,17,11,12,9,18,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 33 ?_
  decide +kernel

theorem step172522 : Forces 17 181 19 [1,3,16,14,17,11,12,9,0,6,18,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step172523 : Forces 17 181 19 [1,3,16,14,17,11,12,9,0,6,0,10,18,8,5,2] [] Required := by
  refine collision 1 4 12 16 33 ?_
  decide +kernel

theorem step157331 : Forces 17 181 18 [1,3,16,14,17,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172521⟩, True.intro⟩, step172522⟩, True.intro⟩, step172523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157332 : Forces 17 181 18 [1,3,16,14,0,11,12,9,17,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157333 : Forces 17 181 18 [1,3,16,14,0,11,12,9,0,6,17,10,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 33 ?_
  decide +kernel

theorem step157334 : Forces 17 181 18 [1,3,16,14,0,11,12,9,0,6,0,10,17,8,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step131648 : Forces 17 181 17 [1,3,16,14,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157332⟩, True.intro⟩, step157333⟩, True.intro⟩, step157334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157335 : Forces 17 181 18 [1,3,0,14,16,11,12,9,0,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step157336 : Forces 17 181 18 [1,3,17,14,16,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step157337 : Forces 17 181 18 [1,3,0,14,16,11,12,9,17,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157338 : Forces 17 181 18 [1,3,0,14,16,11,12,9,0,6,17,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step157339 : Forces 17 181 18 [1,3,0,14,16,11,12,9,0,6,0,10,17,8,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step131649 : Forces 17 181 17 [1,3,0,14,16,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157337⟩, True.intro⟩, step157338⟩, True.intro⟩, step157339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131650 : Forces 17 181 17 [1,3,0,14,0,11,12,9,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x8506b0e9ab50c5a462d02d6722394834518828c2),(2,p 0x4283586cc5a862d231682239482c518828c2),(1,p 0x2139ac3262d42d691e314824418820c2),(1,p 0x2135ac3262d42d691a314824418820c2)] ?_
  decide +kernel

theorem step131651 : Forces 17 181 17 [1,3,0,14,0,11,12,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step131652 : Forces 17 181 17 [1,3,0,14,0,11,12,9,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step104352 : Forces 17 181 16 [1,3,0,14,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131648⟩, True.intro⟩, step131649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131650⟩, True.intro⟩, step131651⟩, True.intro⟩, step131652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83951 : Forces 17 181 15 [1,3,0,14,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104352
  decide +kernel

theorem step131653 : Forces 17 181 17 [1,3,0,0,14,11,12,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157340 : Forces 17 181 18 [1,3,16,0,14,11,12,9,0,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157341 : Forces 17 181 18 [1,3,16,17,14,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step157342 : Forces 17 181 18 [1,3,16,0,14,11,12,9,17,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157343 : Forces 17 181 18 [1,3,16,0,14,11,12,9,0,6,17,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157344 : Forces 17 181 18 [1,3,16,0,14,11,12,9,0,6,0,10,17,8,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step131654 : Forces 17 181 17 [1,3,16,0,14,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157342⟩, True.intro⟩, step157343⟩, True.intro⟩, step157344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131655 : Forces 17 181 17 [1,3,0,16,14,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(385,p 0x8506b10a0b519312816938a498524a3c718838c2),(192,p 0x42835874d5a8c96940a49c524c34618830c2),(192,p 0x4283586cc5a8c96940a49c524c34518828c2)] ?_
  decide +kernel

theorem step131656 : Forces 17 181 17 [1,3,0,0,14,11,12,9,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step131657 : Forces 17 181 17 [1,3,0,0,14,11,12,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step131658 : Forces 17 181 17 [1,3,0,0,14,11,12,9,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292612928f34618830c2),(4,p 0x21356a325a502d2714930f34618830c2),(12,p 0x1d356a325a50292712930f34518828c2),(8,p 0xc98b517292812938b24418820c2),(4,p 0x192d6a1494891c318818c2),(2,p 0x2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step104353 : Forces 17 181 16 [1,3,0,0,14,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131654⟩, step131655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131656⟩, True.intro⟩, step131657⟩, True.intro⟩, step131658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83952 : Forces 17 181 15 [1,3,0,0,14,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104353
  decide +kernel

theorem step83953 : Forces 17 181 15 [1,3,0,0,0,11,12,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step83954 : Forces 17 181 15 [1,3,0,0,0,11,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10005 [(155,p 0x2141ac20d5906a8d98940c49c5a4c4d134618830c2),(388,p 0x2141ac20d5906a8c98940b49c524c45134618830c2),(1085,p 0xd6b452523491c318818c2),(77,p 0xd6b452522c91c318818c2),(1241,p 0x2108)] ?_
  decide +kernel

theorem step83955 : Forces 17 181 15 [1,3,0,0,0,11,12,9,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 11 14 32 ?_
  decide +kernel

theorem step67898 : Forces 17 181 14 [1,3,0,0,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83950⟩, step83951⟩, step83952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83953⟩, True.intro⟩, step83954⟩, True.intro⟩, step83955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47694 : Forces 17 181 13 [1,3,0,0,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67898
  decide +kernel

theorem step47695 : Forces 17 181 13 [1,3,0,0,0,11,0,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(317,p 0x42835874d5a862d231682a51cc44f34618830c2),(635,p 0x4283586cd5a862d231682a51cc44d2c518828c2),(159,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step47696 : Forces 17 181 13 [1,3,0,0,0,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10001 [(336,p 0x42835841ab20d51b31283259cc4d13c618830c2),(268,p 0x42835841ab20d51931282e51cc45134618830c2),(805,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step47697 : Forces 17 181 13 [1,3,0,0,0,11,0,9,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step25749 : Forces 17 181 12 [1,3,0,0,0,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47691⟩, step47692⟩, step47693⟩, True.intro⟩, step47694⟩, True.intro⟩, step47695⟩, True.intro⟩, step47696⟩, True.intro⟩, step47697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47698 : Forces 17 181 13 [1,3,0,0,0,0,11,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47699 : Forces 17 181 13 [1,3,12,0,0,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step83956 : Forces 17 181 15 [1,3,0,12,0,0,11,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83957 : Forces 17 181 15 [1,3,14,12,0,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step83958 : Forces 17 181 15 [1,3,0,12,14,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131659 : Forces 17 181 17 [1,3,0,12,0,14,11,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131660 : Forces 17 181 17 [1,3,16,12,0,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step157345 : Forces 17 181 18 [1,3,0,12,16,14,11,9,0,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step157346 : Forces 17 181 18 [1,3,17,12,16,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step157347 : Forces 17 181 18 [1,3,0,12,16,14,11,9,17,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step157348 : Forces 17 181 18 [1,3,0,12,16,14,11,9,0,6,17,10,0,8,5,2] [] Required := by
  refine priced 23 [(1,p 0x2141ac20d58e6a8c98940b49c524c34618830c2),(1,p 0x10a0d60d6acc96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step157349 : Forces 17 181 18 [1,3,0,12,16,14,11,9,0,6,0,10,17,8,5,2] [] Required := by
  refine collision 4 6 12 15 30 ?_
  decide +kernel

theorem step131661 : Forces 17 181 17 [1,3,0,12,16,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157347⟩, True.intro⟩, step157348⟩, True.intro⟩, step157349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131662 : Forces 17 181 17 [1,3,0,12,0,14,11,9,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step157350 : Forces 17 181 18 [1,3,0,12,0,14,11,9,0,6,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157351 : Forces 17 181 18 [1,3,17,12,0,14,11,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step172524 : Forces 17 181 19 [1,3,0,12,17,14,11,9,0,6,16,10,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step172525 : Forces 17 181 19 [1,3,18,12,17,14,11,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step172526 : Forces 17 181 19 [1,3,0,12,17,14,11,9,18,6,16,10,0,8,5,2] [] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step172527 : Forces 17 181 19 [1,3,0,12,17,14,11,9,0,6,16,10,18,8,5,2] [] Required := by
  refine collision 4 6 12 15 31 ?_
  decide +kernel

theorem step157352 : Forces 17 181 18 [1,3,0,12,17,14,11,9,0,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157353 : Forces 17 181 18 [1,3,0,12,0,14,11,9,17,6,16,10,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step157354 : Forces 17 181 18 [1,3,0,12,0,14,11,9,0,6,16,10,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step131663 : Forces 17 181 17 [1,3,0,12,0,14,11,9,0,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157351⟩, True.intro⟩, step157352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131664 : Forces 17 181 17 [1,3,0,12,0,14,11,9,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step104354 : Forces 17 181 16 [1,3,0,12,0,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131660⟩, True.intro⟩, step131661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131662⟩, True.intro⟩, step131663⟩, True.intro⟩, step131664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83959 : Forces 17 181 15 [1,3,0,12,0,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104354
  decide +kernel

theorem step83960 : Forces 17 181 15 [1,3,0,12,0,0,11,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83961 : Forces 17 181 15 [1,3,0,12,0,0,11,9,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step83962 : Forces 17 181 15 [1,3,0,12,0,0,11,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67899 : Forces 17 181 14 [1,3,0,12,0,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83957⟩, True.intro⟩, step83958⟩, step83959⟩, True.intro⟩, True.intro⟩, step83960⟩, True.intro⟩, step83961⟩, True.intro⟩, step83962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47700 : Forces 17 181 13 [1,3,0,12,0,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67899
  decide +kernel

theorem step83963 : Forces 17 181 15 [1,3,0,0,12,0,11,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step83964 : Forces 17 181 15 [1,3,14,0,12,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(789,p 0x2141ac3662d464b4a0524e44831468a41852082902),(264,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(526,p 0x6b5a5cb5a852523c63142108),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step83965 : Forces 17 181 15 [1,3,0,14,12,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131665 : Forces 17 181 17 [1,3,0,0,12,14,11,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step131666 : Forces 17 181 17 [1,3,16,0,12,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131667 : Forces 17 181 17 [1,3,0,16,12,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131668 : Forces 17 181 17 [1,3,0,0,12,14,11,9,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step131669 : Forces 17 181 17 [1,3,0,0,12,14,11,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step131670 : Forces 17 181 17 [1,3,0,0,12,14,11,9,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step104355 : Forces 17 181 16 [1,3,0,0,12,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131666⟩, step131667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131668⟩, True.intro⟩, step131669⟩, True.intro⟩, step131670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83966 : Forces 17 181 15 [1,3,0,0,12,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104355
  decide +kernel

theorem step83967 : Forces 17 181 15 [1,3,0,0,12,0,11,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83968 : Forces 17 181 15 [1,3,0,0,12,0,11,9,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step83969 : Forces 17 181 15 [1,3,0,0,12,0,11,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step67900 : Forces 17 181 14 [1,3,0,0,12,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83964⟩, step83965⟩, True.intro⟩, step83966⟩, True.intro⟩, True.intro⟩, step83967⟩, True.intro⟩, step83968⟩, True.intro⟩, step83969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47701 : Forces 17 181 13 [1,3,0,0,12,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67900
  decide +kernel

theorem step83970 : Forces 17 181 15 [1,3,0,0,0,12,11,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step83971 : Forces 17 181 15 [1,3,14,0,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step131671 : Forces 17 181 17 [1,3,0,14,0,12,11,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131672 : Forces 17 181 17 [1,3,16,14,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step157355 : Forces 17 181 18 [1,3,0,14,16,12,11,9,0,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step157356 : Forces 17 181 18 [1,3,17,14,16,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step157357 : Forces 17 181 18 [1,3,0,14,16,12,11,9,17,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157358 : Forces 17 181 18 [1,3,0,14,16,12,11,9,0,6,17,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157359 : Forces 17 181 18 [1,3,0,14,16,12,11,9,0,6,0,10,17,8,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step131673 : Forces 17 181 17 [1,3,0,14,16,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157357⟩, True.intro⟩, step157358⟩, True.intro⟩, step157359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131674 : Forces 17 181 17 [1,3,0,14,0,12,11,9,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x8506b0e9ab50c5a462d02d6722394834518828c2),(2,p 0x4283586cc5a862d231682239482c518828c2),(1,p 0x2139ac3262d42d691e314824418820c2),(1,p 0x2135ac3262d42d691a314824418820c2)] ?_
  decide +kernel

theorem step131675 : Forces 17 181 17 [1,3,0,14,0,12,11,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step131676 : Forces 17 181 17 [1,3,0,14,0,12,11,9,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step104356 : Forces 17 181 16 [1,3,0,14,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131672⟩, True.intro⟩, step131673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131674⟩, True.intro⟩, step131675⟩, True.intro⟩, step131676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83972 : Forces 17 181 15 [1,3,0,14,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104356
  decide +kernel

theorem step131677 : Forces 17 181 17 [1,3,0,0,14,12,11,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step131678 : Forces 17 181 17 [1,3,16,0,14,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131679 : Forces 17 181 17 [1,3,0,16,14,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131680 : Forces 17 181 17 [1,3,0,0,14,12,11,9,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(326,p 0x42835884f5a862d2316816b39134618830c2),(109,p 0x42835874d5a862d2316816b39134618830c2),(435,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step131681 : Forces 17 181 17 [1,3,0,0,14,12,11,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step131682 : Forces 17 181 17 [1,3,0,0,14,12,11,9,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step104357 : Forces 17 181 16 [1,3,0,0,14,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131678⟩, step131679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131680⟩, True.intro⟩, step131681⟩, True.intro⟩, step131682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83973 : Forces 17 181 15 [1,3,0,0,14,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104357
  decide +kernel

theorem step83974 : Forces 17 181 15 [1,3,0,0,0,12,11,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83975 : Forces 17 181 15 [1,3,0,0,0,12,11,9,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step83976 : Forces 17 181 15 [1,3,0,0,0,12,11,9,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 11 14 32 ?_
  decide +kernel

theorem step67901 : Forces 17 181 14 [1,3,0,0,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83971⟩, step83972⟩, step83973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83974⟩, True.intro⟩, step83975⟩, True.intro⟩, step83976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47702 : Forces 17 181 13 [1,3,0,0,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67901
  decide +kernel

theorem step47703 : Forces 17 181 13 [1,3,0,0,0,0,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x42835874d5a862d2316818b3954cf34518828c2),(218,p 0x2141ac3a6ad4316916b41544f2c518828c2),(217,p 0x2141ac3662d4316916b41344f2c518828c2),(652,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step47704 : Forces 17 181 13 [1,3,0,0,0,0,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x42835841ab20d51b31281893974d134618830c2),(1282,p 0x35ad12948d2c91c318818c2),(513,p 0x63182108)] ?_
  decide +kernel

theorem step47705 : Forces 17 181 13 [1,3,0,0,0,0,11,9,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step25750 : Forces 17 181 12 [1,3,0,0,0,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47699⟩, step47700⟩, step47701⟩, step47702⟩, True.intro⟩, True.intro⟩, step47703⟩, True.intro⟩, step47704⟩, True.intro⟩, step47705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25751 : Forces 17 181 12 [1,3,0,0,0,0,0,9,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(374,p 0x8506b109ab50c5a462d05d54cf34618830c2),(187,p 0x8506b0e9ab50c5a462d055544f34518828c2),(187,p 0x8506b0d98b50c5a45ad055344d2c518828c2),(187,p 0x42735864c5a85ad255134d24418820c2),(280,p 0xd6b45ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step25752 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 10003 [(333,p 0x8506b0835641aa3262506554d134618830c2),(334,p 0x8506b0835635aa3262505d544f34618830c2),(333,p 0xd6b44a5244d2c91c318818c2),(333,p 0x4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step25753 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step10422 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 10004 [(35,p 0x861416a3662505d54d134618830c2),(182,p 0x861416a325a505d54d134618830c2),(35,p 0x861416a325a505d54cf34618830c2),(147,p 0x85b356a2e5a5055344d2c518828c2),(235,p 0x85b356a2e5a505513cd2c518828c2),(399,p 0x759316a2e52504d13cd24418820c2),(87,p 0x6592d6a2a4a5044f34b1c318818c2),(208,p 0x6572d6a2a4a5044f34b1c318818c2),(87,p 0x195cb5a8525244f3491c318818c2)] ?_
  decide +kernel

theorem step3691 : Forces 17 181 10 [1,3,0,0,0,0,0,0,9,6,0,0,0,8,5,2] [] Required := by
  refine collision 8 10 13 16 15 ?_
  decide +kernel

theorem step3692 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,6,9,0,0,8,5,2] [] Required := by
  refine collision 9 11 13 16 15 ?_
  decide +kernel

theorem step10423 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,6,0,9,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46595d54cf34618830c2),(4,p 0x2141ac426ad46575d544f34618830c2),(12,p 0x2141ac3a6ad465755344f34518828c2),(8,p 0x2135ac3262d45d54d13cb24418820c2),(4,p 0x35ad325ad455144f3491c318818c2),(2,p 0xd6b45ad64d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step10424 : Forces 17 181 11 [1,3,10,0,0,0,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

end Pure17L181
