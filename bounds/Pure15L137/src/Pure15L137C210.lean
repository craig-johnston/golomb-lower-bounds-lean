import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6226 : Forces 15 137 11 [1,3,0,0,0,8,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14439 : Forces 15 137 12 [1,3,10,0,0,8,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step14440 : Forces 15 137 12 [1,3,10,11,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(519,p 0xeba72d464b4a0a9473111ca40c51862883142),(130,p 0x1d74e5a8b94941120e61a3148),(909,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step14441 : Forces 15 137 12 [1,3,10,0,11,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xeba72d464b4a0a92730839478c41862083102),(1,p 0xeba72d45cb4a0a92730839468c41852082902),(2,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step25680 : Forces 15 137 13 [1,3,10,0,0,8,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step25681 : Forces 15 137 13 [1,3,10,12,0,8,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x75d396a2e5a5029271493111ca40c51852882942),(299,p 0xeb25ad454a4a0314a),(298,p 0x3ac96b50a4a4314a),(299,p 0x3ab96b50a4a4314a),(149,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step25682 : Forces 15 137 13 [1,3,10,0,12,8,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step25683 : Forces 15 137 13 [1,3,10,0,0,8,11,9,12,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b162108)] ?_
  decide +kernel

theorem step25684 : Forces 15 137 13 [1,3,10,0,0,8,11,9,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step25685 : Forces 15 137 13 [1,3,10,0,0,8,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14442 : Forces 15 137 12 [1,3,10,0,0,8,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25681⟩, step25682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25683⟩, True.intro⟩, step25684⟩, step25685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14443 : Forces 15 137 12 [1,3,10,0,0,8,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 9996 [(361,p 0xeba72d4396918b41728e62678c41862083102),(241,p 0xeba72d4316916b41528e62278c41862083102),(402,p 0x3ab96b5111ce61a48841842082102),(442,p 0x3ab96b5111ce61a2108),(120,p 0xeae5ad41ce7162108)] ?_
  decide +kernel

theorem step14444 : Forces 15 137 12 [1,3,10,0,0,8,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step14445 : Forces 15 137 12 [1,3,10,0,0,8,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 73 [(3,p 0x74e5a8b94941320e61e68a41852082902),(2,p 0x74c5a8b94941120e61a58841842082102),(2,p 0x64b5a8a9494111ce61a58841842082102),(11,p 0x2d6b14948f1ce61a2108),(4,p 0x2d6b12948f1ce6162108),(11,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step6227 : Forces 15 137 11 [1,3,10,0,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14440⟩, step14441⟩, True.intro⟩, step14442⟩, True.intro⟩, step14443⟩, True.intro⟩, step14444⟩, step14445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14446 : Forces 15 137 12 [1,3,0,10,0,8,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14447 : Forces 15 137 12 [1,3,11,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(519,p 0xeba72d464b4a0a9473111ca40c51862883142),(130,p 0x1d74e5a8b94941120e61a3148),(909,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step14448 : Forces 15 137 12 [1,3,0,10,11,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xeba72d464b4a0a94730939441c834618830c2),(625,p 0xeba72d464b4a0a92730839439c834518828c2),(89,p 0x3ab96b51529282239cc24418820c2),(179,p 0xc6304a52)] ?_
  decide +kernel

theorem step25686 : Forces 15 137 13 [1,3,0,10,0,8,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25687 : Forces 15 137 13 [1,3,12,10,0,8,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x75d396a2e5a5029271493111ca40c51852882942),(299,p 0xeb25ad454a4a0314a),(298,p 0x3ac96b50a4a4314a),(299,p 0x3ab96b50a4a4314a),(149,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step25688 : Forces 15 137 13 [1,3,0,10,12,8,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step25689 : Forces 15 137 13 [1,3,0,10,0,8,11,9,12,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25690 : Forces 15 137 13 [1,3,0,10,0,8,11,9,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(541,p 0x74e62c731464b4a0524e292622394834518828c2),(270,p 0x74e62c73145cb4a0524e25262239482c518828c2),(270,p 0x3a7316358a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step25691 : Forces 15 137 13 [1,3,0,10,0,8,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14449 : Forces 15 137 12 [1,3,0,10,0,8,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25687⟩, True.intro⟩, step25688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25689⟩, True.intro⟩, step25690⟩, step25691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25692 : Forces 15 137 13 [1,3,0,10,0,8,0,9,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step25693 : Forces 15 137 13 [1,3,12,10,0,8,0,9,11,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step25694 : Forces 15 137 13 [1,3,0,10,12,8,0,9,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step25695 : Forces 15 137 13 [1,3,0,10,0,8,12,9,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step25696 : Forces 15 137 13 [1,3,0,10,0,8,0,9,11,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step25697 : Forces 15 137 13 [1,3,0,10,0,8,0,9,11,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step14450 : Forces 15 137 12 [1,3,0,10,0,8,0,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25693⟩, True.intro⟩, step25694⟩, True.intro⟩, step25695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25696⟩, step25697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14451 : Forces 15 137 12 [1,3,0,10,0,8,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cc58e628c96941524e622394834518828c2),(527,p 0xe9cc58e628b96941524e61e31482c518828c2)] ?_
  decide +kernel

theorem step25698 : Forces 15 137 13 [1,3,0,10,0,8,0,9,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25699 : Forces 15 137 13 [1,3,12,10,0,8,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25700 : Forces 15 137 13 [1,3,0,10,12,8,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33397 : Forces 15 137 14 [1,3,0,10,0,8,12,9,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33398 : Forces 15 137 14 [1,3,13,10,0,8,12,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33399 : Forces 15 137 14 [1,3,0,10,13,8,12,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step37622 : Forces 15 137 15 [1,3,0,10,0,8,12,9,13,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37623 : Forces 15 137 15 [1,3,14,10,0,8,12,9,13,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37624 : Forces 15 137 15 [1,3,0,10,14,8,12,9,13,6,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step37625 : Forces 15 137 15 [1,3,0,10,0,8,12,9,13,6,14,11,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step33400 : Forces 15 137 14 [1,3,0,10,0,8,12,9,13,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step37622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37623⟩, True.intro⟩, step37624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33401 : Forces 15 137 14 [1,3,0,10,0,8,12,9,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step25701 : Forces 15 137 13 [1,3,0,10,0,8,12,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33398⟩, True.intro⟩, step33399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33400⟩, True.intro⟩, step33401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25702 : Forces 15 137 13 [1,3,0,10,0,8,0,9,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25703 : Forces 15 137 13 [1,3,0,10,0,8,0,9,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14452 : Forces 15 137 12 [1,3,0,10,0,8,0,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25699⟩, True.intro⟩, step25700⟩, True.intro⟩, step25701⟩, True.intro⟩, step25702⟩, True.intro⟩, step25703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6228 : Forces 15 137 11 [1,3,0,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14447⟩, True.intro⟩, step14448⟩, True.intro⟩, step14449⟩, True.intro⟩, step14450⟩, True.intro⟩, step14451⟩, step14452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14453 : Forces 15 137 12 [1,3,0,0,10,8,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25704 : Forces 15 137 13 [1,3,11,0,10,8,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step25705 : Forces 15 137 13 [1,3,11,12,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step25706 : Forces 15 137 13 [1,3,11,0,10,8,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 5002 [(86,p 0x75d396a325a502d2714930949478c41862083102),(259,p 0x3ae9cb5192d2814938a49878c41862083102),(517,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25707 : Forces 15 137 13 [1,3,11,0,10,8,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step25708 : Forces 15 137 13 [1,3,11,0,10,8,0,9,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step25709 : Forces 15 137 13 [1,3,11,0,10,8,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step14454 : Forces 15 137 12 [1,3,11,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25705⟩, True.intro⟩, True.intro⟩, step25706⟩, True.intro⟩, step25707⟩, True.intro⟩, step25708⟩, step25709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14455 : Forces 15 137 12 [1,3,0,11,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xeba72d464b4a0a94730939441c834618830c2),(625,p 0xeba72d464b4a0a92730839439c834518828c2),(89,p 0x3ab96b51529282239cc24418820c2),(179,p 0xc6304a52)] ?_
  decide +kernel

theorem step25710 : Forces 15 137 13 [1,3,0,0,10,8,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step25711 : Forces 15 137 13 [1,3,12,0,10,8,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 5002 [(86,p 0x75d396a325a502d2714930949478c41862083102),(259,p 0x3ae9cb5192d2814938a49878c41862083102),(517,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25712 : Forces 15 137 13 [1,3,0,12,10,8,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c96940a49c4a4c34518828c2),(434,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step25713 : Forces 15 137 13 [1,3,0,0,10,8,11,9,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step25714 : Forces 15 137 13 [1,3,0,0,10,8,11,9,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step25715 : Forces 15 137 13 [1,3,0,0,10,8,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14456 : Forces 15 137 12 [1,3,0,0,10,8,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25711⟩, step25712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25713⟩, True.intro⟩, step25714⟩, step25715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14457 : Forces 15 137 12 [1,3,0,0,10,8,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d4396918b41528e612729134618830c2),(172,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step14458 : Forces 15 137 12 [1,3,0,0,10,8,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628c96941524e610728f34518828c2),(1,p 0xe9cc58e628c96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step14459 : Forces 15 137 12 [1,3,0,0,10,8,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6229 : Forces 15 137 11 [1,3,0,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14454⟩, step14455⟩, True.intro⟩, True.intro⟩, step14456⟩, True.intro⟩, step14457⟩, True.intro⟩, step14458⟩, step14459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14460 : Forces 15 137 12 [1,3,0,0,0,8,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step25716 : Forces 15 137 13 [1,3,11,0,0,8,10,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step25717 : Forces 15 137 13 [1,3,11,12,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step25718 : Forces 15 137 13 [1,3,11,0,12,8,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 5002 [(86,p 0x75d396a325a502d2714930949478c41862083102),(259,p 0x3ae9cb5192d2814938a49878c41862083102),(517,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25719 : Forces 15 137 13 [1,3,11,0,0,8,10,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step25720 : Forces 15 137 13 [1,3,11,0,0,8,10,9,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step25721 : Forces 15 137 13 [1,3,11,0,0,8,10,9,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14461 : Forces 15 137 12 [1,3,11,0,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25717⟩, step25718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25719⟩, True.intro⟩, step25720⟩, step25721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25722 : Forces 15 137 13 [1,3,0,11,0,8,10,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25723 : Forces 15 137 13 [1,3,12,11,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step25724 : Forces 15 137 13 [1,3,0,11,12,8,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(454,p 0x1d74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step25725 : Forces 15 137 13 [1,3,0,11,0,8,10,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step25726 : Forces 15 137 13 [1,3,0,11,0,8,10,9,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step25727 : Forces 15 137 13 [1,3,0,11,0,8,10,9,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14462 : Forces 15 137 12 [1,3,0,11,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25723⟩, True.intro⟩, step25724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25725⟩, True.intro⟩, step25726⟩, step25727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14463 : Forces 15 137 12 [1,3,0,0,11,8,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step14464 : Forces 15 137 12 [1,3,0,0,0,8,10,9,11,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step14465 : Forces 15 137 12 [1,3,0,0,0,8,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(172,p 0xe9cc58e628b96940a49c4a4c44d2c418820c2)] ?_
  decide +kernel

theorem step14466 : Forces 15 137 12 [1,3,0,0,0,8,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6230 : Forces 15 137 11 [1,3,0,0,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14461⟩, step14462⟩, step14463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14464⟩, True.intro⟩, step14465⟩, step14466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14467 : Forces 15 137 12 [1,3,0,0,0,8,0,9,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step14468 : Forces 15 137 12 [1,3,11,0,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 9996 [(361,p 0xeba72d4396918b41728e62678c41862083102),(241,p 0xeba72d4316916b41528e62278c41862083102),(402,p 0x3ab96b5111ce61a48841842082102),(442,p 0x3ab96b5111ce61a2108),(120,p 0xeae5ad41ce7162108)] ?_
  decide +kernel

theorem step25728 : Forces 15 137 13 [1,3,0,11,0,8,0,9,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step25729 : Forces 15 137 13 [1,3,12,11,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25730 : Forces 15 137 13 [1,3,0,11,12,8,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x75d396a18b48b5a0a94730839439c834618830c2),(454,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step25731 : Forces 15 137 13 [1,3,0,11,0,8,12,9,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25732 : Forces 15 137 13 [1,3,0,11,0,8,0,9,10,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step25733 : Forces 15 137 13 [1,3,0,11,0,8,0,9,10,6,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step14469 : Forces 15 137 12 [1,3,0,11,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25729⟩, True.intro⟩, step25730⟩, True.intro⟩, step25731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25732⟩, step25733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14470 : Forces 15 137 12 [1,3,0,0,11,8,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step14471 : Forces 15 137 12 [1,3,0,0,0,8,11,9,10,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step14472 : Forces 15 137 12 [1,3,0,0,0,8,0,9,10,6,11,0,5,2] [] Required := by
  refine priced 14 [(1,p 0xe9cc58e628731231882e59cc4cf34618830c2)] ?_
  decide +kernel

theorem step14473 : Forces 15 137 12 [1,3,0,0,0,8,0,9,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6231 : Forces 15 137 11 [1,3,0,0,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14468⟩, step14469⟩, step14470⟩, True.intro⟩, step14471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14472⟩, step14473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6232 : Forces 15 137 11 [1,3,0,0,0,8,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a49cc44d2c518828c2)] ?_
  decide +kernel

theorem step14474 : Forces 15 137 12 [1,3,0,0,0,8,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14475 : Forces 15 137 12 [1,3,11,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step25734 : Forces 15 137 13 [1,3,0,11,0,8,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25735 : Forces 15 137 13 [1,3,12,11,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25736 : Forces 15 137 13 [1,3,0,11,12,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33402 : Forces 15 137 14 [1,3,0,11,0,8,12,9,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33403 : Forces 15 137 14 [1,3,13,11,0,8,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33404 : Forces 15 137 14 [1,3,0,11,13,8,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step37626 : Forces 15 137 15 [1,3,0,11,0,8,12,9,13,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37627 : Forces 15 137 15 [1,3,14,11,0,8,12,9,13,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37628 : Forces 15 137 15 [1,3,0,11,14,8,12,9,13,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step37629 : Forces 15 137 15 [1,3,0,11,0,8,12,9,13,6,14,10,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step33405 : Forces 15 137 14 [1,3,0,11,0,8,12,9,13,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37627⟩, True.intro⟩, step37628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33406 : Forces 15 137 14 [1,3,0,11,0,8,12,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step25737 : Forces 15 137 13 [1,3,0,11,0,8,12,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33403⟩, True.intro⟩, step33404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33405⟩, True.intro⟩, step33406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33407 : Forces 15 137 14 [1,3,0,11,0,8,0,9,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33408 : Forces 15 137 14 [1,3,13,11,0,8,0,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33409 : Forces 15 137 14 [1,3,0,11,13,8,0,9,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step33410 : Forces 15 137 14 [1,3,0,11,0,8,13,9,12,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step33411 : Forces 15 137 14 [1,3,0,11,0,8,0,9,12,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step25738 : Forces 15 137 13 [1,3,0,11,0,8,0,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33408⟩, True.intro⟩, step33409⟩, True.intro⟩, step33410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25739 : Forces 15 137 13 [1,3,0,11,0,8,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14476 : Forces 15 137 12 [1,3,0,11,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25735⟩, True.intro⟩, step25736⟩, True.intro⟩, step25737⟩, True.intro⟩, step25738⟩, True.intro⟩, step25739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25740 : Forces 15 137 13 [1,3,0,0,11,8,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25741 : Forces 15 137 13 [1,3,12,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25742 : Forces 15 137 13 [1,3,0,12,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33412 : Forces 15 137 14 [1,3,0,0,11,8,12,9,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33413 : Forces 15 137 14 [1,3,13,0,11,8,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33414 : Forces 15 137 14 [1,3,0,13,11,8,12,9,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step33415 : Forces 15 137 14 [1,3,0,0,11,8,12,9,13,6,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step33416 : Forces 15 137 14 [1,3,0,0,11,8,12,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step25743 : Forces 15 137 13 [1,3,0,0,11,8,12,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33413⟩, step33414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33415⟩, True.intro⟩, step33416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25744 : Forces 15 137 13 [1,3,0,0,11,8,0,9,12,6,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e614729134618830c2),(666,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step25745 : Forces 15 137 13 [1,3,0,0,11,8,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14477 : Forces 15 137 12 [1,3,0,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25741⟩, step25742⟩, True.intro⟩, True.intro⟩, step25743⟩, True.intro⟩, step25744⟩, True.intro⟩, step25745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25746 : Forces 15 137 13 [1,3,0,0,0,8,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step25747 : Forces 15 137 13 [1,3,12,0,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step33417 : Forces 15 137 14 [1,3,0,12,0,8,11,9,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33418 : Forces 15 137 14 [1,3,13,12,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33419 : Forces 15 137 14 [1,3,0,12,13,8,11,9,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33420 : Forces 15 137 14 [1,3,0,12,0,8,11,9,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33421 : Forces 15 137 14 [1,3,0,12,0,8,11,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 8 10 13 28 ?_
  decide +kernel

theorem step25748 : Forces 15 137 13 [1,3,0,12,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33418⟩, True.intro⟩, step33419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33420⟩, True.intro⟩, step33421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25749 : Forces 15 137 13 [1,3,0,0,12,8,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step25750 : Forces 15 137 13 [1,3,0,0,0,8,11,9,12,6,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step25751 : Forces 15 137 13 [1,3,0,0,0,8,11,9,0,6,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step14478 : Forces 15 137 12 [1,3,0,0,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25747⟩, step25748⟩, step25749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25750⟩, True.intro⟩, step25751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14479 : Forces 15 137 12 [1,3,0,0,0,8,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14480 : Forces 15 137 12 [1,3,0,0,0,8,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6233 : Forces 15 137 11 [1,3,0,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14475⟩, step14476⟩, step14477⟩, True.intro⟩, step14478⟩, True.intro⟩, step14479⟩, True.intro⟩, step14480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2594 : Forces 15 137 10 [1,3,0,0,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6227⟩, step6228⟩, step6229⟩, True.intro⟩, step6230⟩, True.intro⟩, step6231⟩, True.intro⟩, step6232⟩, step6233⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
