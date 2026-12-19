import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step61866 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,0,0,10,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b10b6629264b41caa678c41862083102),(4,p 0x218506b10b662925cb41caa278c41862083102),(12,p 0x218506b0eb662925ca41c9a278c41852082902),(8,p 0x2184d6b0cb25a9254941c89e58841842082102),(4,p 0x84d6b4cae529244841c79a2108),(2,p 0x84d6b4b94a5084206962108)] ?_
  decide +kernel

theorem step61867 : Forces 17 181 14 [1,3,8,13,0,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b31492e520e4d11ca40c51852882942),(769,p 0x85b35ac32b94a49321071e314a)] ?_
  decide +kernel

theorem step78647 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,0,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e54931478c41862083102),(4,p 0x10c2835885b31492e5a0e54831478c41862083102),(12,p 0x10c2835875b31492e520e4c831478c41852082902),(8,p 0x10c26b586592d492a4a0e44731458841842082102),(4,p 0x426b5a657294922420e3c63142108),(2,p 0x109ad697294a1084063182108)] ?_
  decide +kernel

theorem step78648 : Forces 17 181 15 [1,3,8,14,13,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac42d98a4992d072a498a1cc40c61863083182),(4,p 0x86141ac42d98a4972d072a418a1cc40c61863083182),(12,p 0x218506b0eb662925ca41c99062873103186),(8,p 0x86135ac32c96a495250722398a),(4,p 0x2135ad32b94a49121071e318a),(2,p 0x84d6b4b94a508420318c)] ?_
  decide +kernel

theorem step78649 : Forces 17 181 15 [1,3,8,0,13,14,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(488,p 0x86141ac42d9aa4992d0714830941478e41872083902),(244,p 0x86141ac36c98a495290712830841468a41852082902),(975,p 0x3e6b5a5ca5284210)] ?_
  decide +kernel

theorem step78650 : Forces 17 181 15 [1,3,8,0,13,0,6,14,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x86141ac36c98a48b520528e4c831468a41852082902)] ?_
  decide +kernel

theorem step78651 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,14,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0x86141ac4272d4356932620e54931478e41872083902),(193,p 0x86141ac3662d431692e520e4c831468a41852082902),(577,p 0x86141ac3662d431692a520e4c831468a41852082902),(192,p 0xe9ad68b5ac318c),(384,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step98280 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,14,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step98281 : Forces 17 181 16 [1,3,8,15,13,0,6,0,9,0,14,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a4992d072a498a1cc40c61863083182),(4,p 0x430a0d6106acd98a4972d072a418a1cc40c61863083182),(12,p 0x10c2835839ab3662925ca41c99062873103186),(8,p 0x2184d6b0c96a495250722398a),(4,p 0x84d6b4b94a49121071e318a),(2,p 0x2135ad14a508420318c)] ?_
  decide +kernel

theorem step98282 : Forces 17 181 16 [1,3,8,0,13,15,6,0,9,0,14,10,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step98283 : Forces 17 181 16 [1,3,8,0,13,0,6,15,9,0,14,10,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step98284 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,15,14,10,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step98285 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,14,10,15,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0x42839a41cc20e59b3549325a0e54931478e41872083902),(697,p 0x2141cd20e61931492a520e4c831468a41852082902),(465,p 0x39ce14a508420318c)] ?_
  decide +kernel

theorem step98286 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,14,10,0,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac1ad59931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step78652 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,0,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98281⟩, True.intro⟩, step98282⟩, True.intro⟩, step98283⟩, True.intro⟩, step98284⟩, True.intro⟩, True.intro⟩, step98285⟩, step98286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78653 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,0,0,10,14,0,5,2] [] Required := by
  refine priced 10000 [(233,p 0x850734839885b3549325a0e54931478e41862083102),(232,p 0x850734839875b31492e520e4c831478c41852082902),(465,p 0x850734839875b31492a520e4c831468a41852082902),(233,p 0x39ce14a508420318c)] ?_
  decide +kernel

theorem step78654 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,0,0,10,0,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586d931492a520e4c831468a41852082902),(1,p 0x5ca528318c)] ?_
  decide +kernel

theorem step61868 : Forces 17 181 14 [1,3,8,0,13,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step78647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78648⟩, True.intro⟩, step78649⟩, True.intro⟩, step78650⟩, True.intro⟩, step78651⟩, step78652⟩, True.intro⟩, step78653⟩, step78654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78655 : Forces 17 181 15 [1,3,8,0,0,13,6,0,9,0,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e29062678c41862083102),(4,p 0x10c2835885b31492e5a0e29062278c41862083102),(12,p 0x10c2835875b31492e520e25062278c41852082902),(8,p 0x10c26b586592d492a4a0e21061e58841842082102),(4,p 0x2135ad32b94a49121071a2108),(2,p 0x2135ad2e52942108162108)] ?_
  decide +kernel

theorem step78656 : Forces 17 181 15 [1,3,8,14,0,13,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3ad98a49729071283111ca40c51852882942),(769,p 0x216cd6b0cae52924c841c314a)] ?_
  decide +kernel

theorem step78657 : Forces 17 181 15 [1,3,8,0,14,13,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(488,p 0x86141ac42d9aa4992d0714830941478e41872083902),(244,p 0x86141ac36c98a495290712830841468a41852082902),(975,p 0x3e6b5a5ca5284210)] ?_
  decide +kernel

theorem step78658 : Forces 17 181 15 [1,3,8,0,0,13,6,14,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 9998 [(270,p 0x86141ac42d9aa48c520628e2d462678e41872083902),(135,p 0x430a0d61b64c524529029472268a41852082902),(136,p 0x4309cd61b64b524529029471e58841842082102),(945,p 0x10ba6b5865729491e48841842082102),(811,p 0x3a6b5a5ca528294a)] ?_
  decide +kernel

theorem step98287 : Forces 17 181 16 [1,3,8,0,0,13,6,0,9,14,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step98288 : Forces 17 181 16 [1,3,8,15,0,13,6,0,9,14,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step98289 : Forces 17 181 16 [1,3,8,0,15,13,6,0,9,14,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(465,p 0x430a0d621356a1ab4992d0714830941478e41872083902),(233,p 0x430a0d61b316a18b495290712830841468a41852082902),(465,p 0x2135ad16b5884202108),(930,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step98290 : Forces 17 181 16 [1,3,8,0,0,13,6,15,9,14,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(328,p 0x430a0d621356a1ab48c5a062ce2d662a88e41872083902),(656,p 0x86139ac3662d42d691e58a41842082102),(491,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step123696 : Forces 17 181 17 [1,3,8,0,0,13,6,0,9,14,15,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step123697 : Forces 17 181 17 [1,3,8,16,0,13,6,0,9,14,15,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835839ab1ad51729071283111ca40c51852882942),(769,p 0x10b66b584c841c314a)] ?_
  decide +kernel

theorem step123698 : Forces 17 181 17 [1,3,8,0,16,13,6,0,9,14,15,10,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 29 ?_
  decide +kernel

theorem step123699 : Forces 17 181 17 [1,3,8,0,0,13,6,16,9,14,15,10,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step152265 : Forces 17 181 18 [1,3,8,0,0,13,6,0,9,14,15,10,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step152266 : Forces 17 181 18 [1,3,8,17,0,13,6,0,9,14,15,10,16,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152267 : Forces 17 181 18 [1,3,8,0,17,13,6,0,9,14,15,10,16,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x42839a41cc20e5992d0714830941478e41872083902),(2,p 0xe7384210)] ?_
  decide +kernel

theorem step152268 : Forces 17 181 18 [1,3,8,0,0,13,6,17,9,14,15,10,16,0,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step152269 : Forces 17 181 18 [1,3,8,0,0,13,6,0,9,14,15,10,16,17,5,2] [] Required := by
  refine collision 8 11 12 15 38 ?_
  decide +kernel

theorem step123700 : Forces 17 181 17 [1,3,8,0,0,13,6,0,9,14,15,10,16,0,5,2] [] Required := by
  refine splitGap ?_ step152265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152266⟩, step152267⟩, True.intro⟩, True.intro⟩, step152268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123701 : Forces 17 181 17 [1,3,8,0,0,13,6,0,9,14,15,10,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98291 : Forces 17 181 16 [1,3,8,0,0,13,6,0,9,14,15,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step123696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123697⟩, step123698⟩, True.intro⟩, True.intro⟩, step123699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123700⟩, step123701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123702 : Forces 17 181 17 [1,3,8,0,0,13,6,0,9,14,0,10,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step123703 : Forces 17 181 17 [1,3,8,16,0,13,6,0,9,14,0,10,15,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141cd20e61d356a18b49729071283111ca40c51852882942),(769,p 0x41ce325ad44c841c314a)] ?_
  decide +kernel

theorem step123704 : Forces 17 181 17 [1,3,8,0,16,13,6,0,9,14,0,10,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e61b316a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step123705 : Forces 17 181 17 [1,3,8,0,0,13,6,16,9,14,0,10,15,0,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step152270 : Forces 17 181 18 [1,3,8,0,0,13,6,0,9,14,16,10,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step152271 : Forces 17 181 18 [1,3,8,17,0,13,6,0,9,14,16,10,15,0,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step152272 : Forces 17 181 18 [1,3,8,0,17,13,6,0,9,14,16,10,15,0,5,2] [] Required := by
  refine collision 4 6 9 11 30 ?_
  decide +kernel

theorem step152273 : Forces 17 181 18 [1,3,8,0,0,13,6,17,9,14,16,10,15,0,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step152274 : Forces 17 181 18 [1,3,8,0,0,13,6,0,9,14,16,10,15,17,5,2] [] Required := by
  refine collision 8 11 12 16 39 ?_
  decide +kernel

theorem step123706 : Forces 17 181 17 [1,3,8,0,0,13,6,0,9,14,16,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step152270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152271⟩, step152272⟩, True.intro⟩, True.intro⟩, step152273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123707 : Forces 17 181 17 [1,3,8,0,0,13,6,0,9,14,0,10,15,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98292 : Forces 17 181 16 [1,3,8,0,0,13,6,0,9,14,0,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step123702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123703⟩, step123704⟩, True.intro⟩, True.intro⟩, step123705⟩, True.intro⟩, True.intro⟩, step123706⟩, True.intro⟩, True.intro⟩, step123707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98293 : Forces 17 181 16 [1,3,8,0,0,13,6,0,9,14,0,10,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step78659 : Forces 17 181 15 [1,3,8,0,0,13,6,0,9,14,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98288⟩, step98289⟩, True.intro⟩, True.intro⟩, step98290⟩, True.intro⟩, True.intro⟩, step98291⟩, True.intro⟩, step98292⟩, step98293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98294 : Forces 17 181 16 [1,3,8,0,0,13,6,0,9,0,14,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e29062678c41862083102),(4,p 0x86141ac20d59b31492e5a0e29062278c41862083102),(12,p 0x86141ac1cd59b31492e520e25062278c41852082902),(8,p 0x4309ad6192d492a4a0e21061e58841842082102),(4,p 0x84d6b4b94a49121071a2108),(2,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step98295 : Forces 17 181 16 [1,3,8,15,0,13,6,0,9,0,14,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d60e6acd98a49729071283111ca40c51852882942),(769,p 0x85b35ac2e52924c841c314a)] ?_
  decide +kernel

theorem step98296 : Forces 17 181 16 [1,3,8,0,15,13,6,0,9,0,14,10,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step98297 : Forces 17 181 16 [1,3,8,0,0,13,6,15,9,0,14,10,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step98298 : Forces 17 181 16 [1,3,8,0,0,13,6,0,9,15,14,10,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step98299 : Forces 17 181 16 [1,3,8,0,0,13,6,0,9,0,14,10,15,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x42839a41cc20e59b3549325a0e29062678e41872083902),(4,p 0x2141cd1ce6192d492a4a0e21061e58841842082102),(1,p 0x2141cd1ce6192d49264a0e21061e58841842082102),(2,p 0x39ce14a508420294a)] ?_
  decide +kernel

theorem step98300 : Forces 17 181 16 [1,3,8,0,0,13,6,0,9,0,14,10,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step78660 : Forces 17 181 15 [1,3,8,0,0,13,6,0,9,0,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98295⟩, step98296⟩, True.intro⟩, True.intro⟩, step98297⟩, True.intro⟩, step98298⟩, True.intro⟩, True.intro⟩, step98299⟩, step98300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78661 : Forces 17 181 15 [1,3,8,0,0,13,6,0,9,0,0,10,14,0,5,2] [] Required := by
  refine priced 10004 [(331,p 0x850734839885b3549325a0e29062678e41872083902),(82,p 0x85073483986d931492a520e25062268a41852082902),(166,p 0x85073483986d931492a520e25061e68a41852082902),(495,p 0x85073473986d92d492a4a0e21061e58841842082102),(331,p 0xe738b94a508420294a)] ?_
  decide +kernel

theorem step78662 : Forces 17 181 15 [1,3,8,0,0,13,6,0,9,0,0,10,0,14,5,2] [] Required := by
  refine collision 5 7 13 15 19 ?_
  decide +kernel

theorem step61869 : Forces 17 181 14 [1,3,8,0,0,13,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step78655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78656⟩, step78657⟩, True.intro⟩, True.intro⟩, step78658⟩, True.intro⟩, step78659⟩, step78660⟩, True.intro⟩, step78661⟩, step78662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61870 : Forces 17 181 14 [1,3,8,0,0,0,6,13,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(176,p 0x10c2835885b354918a40c51caa688e41872083902),(176,p 0x10c283586d9314916a40a51c9a268a41852082902),(441,p 0x10c283586d9314916a40a51c9a258a41852082902),(176,p 0x10c283586d9314914a40a51c9a258a41852082902),(88,p 0x42e9ad6195ca52489a48841842082102),(132,p 0x426b5a64a5287962108),(485,p 0xb5ac318c)] ?_
  decide +kernel

theorem step78663 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,13,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step78664 : Forces 17 181 15 [1,3,8,14,0,0,6,0,9,13,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step98301 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,13,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step98302 : Forces 17 181 16 [1,3,8,15,14,0,6,0,9,13,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d25ca41c99062873103186),(769,p 0x216cd6b0c96b51321071e318a)] ?_
  decide +kernel

theorem step98303 : Forces 17 181 16 [1,3,8,0,14,15,6,0,9,13,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(339,p 0x430a0d621356a1ab4992d0714830941478e41872083902),(508,p 0x430a0d61b316a18b495290712830841468a41852082902),(678,p 0xe9ad68b5ac4210),(678,p 0xe7385ad6)] ?_
  decide +kernel

theorem step98304 : Forces 17 181 16 [1,3,8,0,14,0,6,15,9,13,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(189,p 0x430a0d621396a1ab48c5a062ce54a31488e41872083902),(754,p 0x218506b0d98b50c5a45ad04c831468a41852082902),(378,p 0xe9ad68b5ac318c)] ?_
  decide +kernel

theorem step123708 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,13,15,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123709 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,13,15,10,0,0,5,2] [] Required := by
  refine collision 2 5 9 12 38 ?_
  decide +kernel

theorem step123710 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,13,15,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step123711 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,13,15,10,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step123712 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,13,15,10,16,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x10a0e690730839639ca325a0e54931478e41872083902),(2,p 0x850734839839cb2e520e4c831468a41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step123713 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,13,15,10,0,16,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42835835ab2e520e4c831468a41852082902),(555,p 0x42835835ab2a520e4c731468a41852082902)] ?_
  decide +kernel

theorem step98305 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,13,15,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step123708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123709⟩, True.intro⟩, step123710⟩, True.intro⟩, step123711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123712⟩, step123713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98306 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,13,0,10,15,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x42839a41cc4272d43569325a0e54931478e41872083902),(574,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(246,p 0x42839a41cc3662d431692a520e4c731468a41852082902),(491,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step98307 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,13,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step78665 : Forces 17 181 15 [1,3,8,0,14,0,6,0,9,13,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98302⟩, True.intro⟩, step98303⟩, True.intro⟩, step98304⟩, True.intro⟩, True.intro⟩, step98305⟩, True.intro⟩, step98306⟩, step98307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98308 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,13,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step98309 : Forces 17 181 16 [1,3,8,15,0,14,6,0,9,13,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1177,p 0x85b35ac325ad44c841c314a),(1176,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step123714 : Forces 17 181 17 [1,3,8,0,15,14,6,0,9,13,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step123715 : Forces 17 181 17 [1,3,8,16,15,14,6,0,9,13,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step123716 : Forces 17 181 17 [1,3,8,0,15,14,6,16,9,13,0,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step123717 : Forces 17 181 17 [1,3,8,0,15,14,6,0,9,13,16,10,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 29 ?_
  decide +kernel

theorem step123718 : Forces 17 181 17 [1,3,8,0,15,14,6,0,9,13,0,10,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e61b316a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step123719 : Forces 17 181 17 [1,3,8,0,15,14,6,0,9,13,0,10,0,16,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step98310 : Forces 17 181 16 [1,3,8,0,15,14,6,0,9,13,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step123714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123716⟩, True.intro⟩, True.intro⟩, step123717⟩, True.intro⟩, step123718⟩, step123719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98311 : Forces 17 181 16 [1,3,8,0,0,14,6,15,9,13,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(328,p 0x430a0d621356a1ab48c5a062ce2d662a88e41872083902),(656,p 0x86139ac3662d42d691e58a41842082102),(491,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step123720 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,13,15,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step123721 : Forces 17 181 17 [1,3,8,16,0,14,6,0,9,13,15,10,0,0,5,2] [] Required := by
  refine collision 0 4 9 11 28 ?_
  decide +kernel

theorem step123722 : Forces 17 181 17 [1,3,8,0,16,14,6,0,9,13,15,10,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step123723 : Forces 17 181 17 [1,3,8,0,0,14,6,16,9,13,15,10,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step152275 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,13,15,10,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step152276 : Forces 17 181 18 [1,3,8,17,0,14,6,0,9,13,15,10,16,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152277 : Forces 17 181 18 [1,3,8,0,17,14,6,0,9,13,15,10,16,0,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step152278 : Forces 17 181 18 [1,3,8,0,0,14,6,17,9,13,15,10,16,0,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step152279 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,13,15,10,16,17,5,2] [] Required := by
  refine collision 8 10 13 15 22 ?_
  decide +kernel

theorem step123724 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,13,15,10,16,0,5,2] [] Required := by
  refine splitGap ?_ step152275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152276⟩, step152277⟩, True.intro⟩, True.intro⟩, step152278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152280 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,13,15,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e29062678c41862083102),(4,p 0x8506b0835635aa2e5a0e29062278c41862083102),(12,p 0x8506b0735635aa2e520e25062278c41852082902),(8,p 0x2135ac2a4a0e21061e58841842082102),(4,p 0x1ad69121071a2108),(2,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step152281 : Forces 17 181 18 [1,3,8,17,0,14,6,0,9,13,15,10,0,16,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152282 : Forces 17 181 18 [1,3,8,0,17,14,6,0,9,13,15,10,0,16,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step152283 : Forces 17 181 18 [1,3,8,0,0,14,6,17,9,13,15,10,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step152284 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,13,15,10,17,16,5,2] [] Required := by
  refine collision 9 12 12 15 38 ?_
  decide +kernel

theorem step123725 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,13,15,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step152280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152281⟩, step152282⟩, True.intro⟩, True.intro⟩, step152283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98312 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,13,15,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step123720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123721⟩, step123722⟩, True.intro⟩, True.intro⟩, step123723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123724⟩, step123725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98313 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,13,0,10,15,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x42839a41cc4272d4356932620e29062678e41872083902),(516,p 0x42839a41cc366ad431692e520e25062268a41852082902),(412,p 0x42839a41cc366ad431692a520e25061e68a41852082902),(309,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step98314 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,13,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step78666 : Forces 17 181 15 [1,3,8,0,0,14,6,0,9,13,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98309⟩, step98310⟩, True.intro⟩, True.intro⟩, step98311⟩, True.intro⟩, True.intro⟩, step98312⟩, True.intro⟩, step98313⟩, step98314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78667 : Forces 17 181 15 [1,3,8,0,0,0,6,14,9,13,0,10,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x430a0d61b316a18b48b5a09a268a41852082902)] ?_
  decide +kernel

theorem step98315 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,13,14,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464b41caa678c41862083102),(4,p 0x430a0d6106ac6b545cb41caa278c41862083102),(12,p 0x430a0d60e6ac6b545ca41c9a278c41852082902),(8,p 0x10c26b5854941c89e58841842082102),(4,p 0x426b5a44841c79a2108),(2,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step98316 : Forces 17 181 16 [1,3,8,15,0,0,6,0,9,13,14,10,0,0,5,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step123726 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,13,14,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123727 : Forces 17 181 17 [1,3,8,16,15,0,6,0,9,13,14,10,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step123728 : Forces 17 181 17 [1,3,8,0,15,16,6,0,9,13,14,10,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step123729 : Forces 17 181 17 [1,3,8,0,15,0,6,16,9,13,14,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step123730 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,13,14,10,16,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x10a0e690730839639ca325a0e54931478e41872083902),(2,p 0x850734839839cb2e520e4c831468a41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step152285 : Forces 17 181 18 [1,3,8,0,15,0,6,0,9,13,14,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152286 : Forces 17 181 18 [1,3,8,17,15,0,6,0,9,13,14,10,0,16,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d60e6ac6b545ca41c99062873103186),(769,p 0xd9ad61321071e318a)] ?_
  decide +kernel

theorem step152287 : Forces 17 181 18 [1,3,8,0,15,17,6,0,9,13,14,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step152288 : Forces 17 181 18 [1,3,8,0,15,0,6,17,9,13,14,10,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step152289 : Forces 17 181 18 [1,3,8,0,15,0,6,0,9,13,14,10,17,16,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step123731 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,13,14,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step152285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152286⟩, True.intro⟩, step152287⟩, True.intro⟩, step152288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98317 : Forces 17 181 16 [1,3,8,0,15,0,6,0,9,13,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step123726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123727⟩, True.intro⟩, step123728⟩, True.intro⟩, step123729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123730⟩, step123731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123732 : Forces 17 181 17 [1,3,8,0,0,15,6,0,9,13,14,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step123733 : Forces 17 181 17 [1,3,8,16,0,15,6,0,9,13,14,10,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step123734 : Forces 17 181 17 [1,3,8,0,16,15,6,0,9,13,14,10,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step123735 : Forces 17 181 17 [1,3,8,0,0,15,6,16,9,13,14,10,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step123736 : Forces 17 181 17 [1,3,8,0,0,15,6,0,9,13,14,10,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc2e520e25061e68a41852082902)] ?_
  decide +kernel

theorem step123737 : Forces 17 181 17 [1,3,8,0,0,15,6,0,9,13,14,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98318 : Forces 17 181 16 [1,3,8,0,0,15,6,0,9,13,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step123732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123733⟩, step123734⟩, True.intro⟩, True.intro⟩, step123735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123736⟩, step123737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98319 : Forces 17 181 16 [1,3,8,0,0,0,6,15,9,13,14,10,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step98320 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,13,14,10,15,0,5,2] [] Required := by
  refine priced 10003 [(455,p 0x2141cd20e61072c739464b41caa678e41862083102),(454,p 0x850734839854a41c99e58a41852082902)] ?_
  decide +kernel

theorem step98321 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,13,14,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step78668 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,13,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98316⟩, step98317⟩, step98318⟩, True.intro⟩, step98319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98320⟩, step98321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78669 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,13,0,10,14,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a862d25ca41c9a268a41852082902),(555,p 0x85073483986cd5a862d254a41c99e68a41852082902),(556,p 0x1a294a)] ?_
  decide +kernel

theorem step78670 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,13,0,10,0,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x4283586cc5a862d254a41c99e68a41852082902),(1,p 0xd6b462d644841c7962108),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step61871 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,13,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step78663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78664⟩, step78665⟩, step78666⟩, True.intro⟩, step78667⟩, True.intro⟩, True.intro⟩, step78668⟩, True.intro⟩, step78669⟩, step78670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78671 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,0,13,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36629264b41caa678c41862083102),(4,p 0x10c2835841ab3662925cb41caa278c41862083102),(12,p 0x10c2835839ab3662925ca41c9a278c41852082902),(8,p 0x86135ac325a9254941c89e58841842082102),(4,p 0x2135ad2e529244841c79a2108),(2,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step78672 : Forces 17 181 15 [1,3,8,14,0,0,6,0,9,0,13,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac1cd59b31492e520e4d11ca40c51852882942),(769,p 0x216cd6b0b94a49321071e314a)] ?_
  decide +kernel

theorem step98322 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,0,13,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step98323 : Forces 17 181 16 [1,3,8,15,14,0,6,0,9,0,13,10,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step98324 : Forces 17 181 16 [1,3,8,0,14,15,6,0,9,0,13,10,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step98325 : Forces 17 181 16 [1,3,8,0,14,0,6,15,9,0,13,10,0,0,5,2] [] Required := by
  refine priced 10000 [(189,p 0x430a0d6106acd9aa48c520628e54931478e41872083902),(566,p 0x430a0d60d6acc98a48b520528e4c831468a41852082902),(188,p 0x430a0d60d6acc98a48a520528e4c831468a41852082902),(189,p 0x2135ad14a5073182108),(377,p 0xe9ad68a528318c)] ?_
  decide +kernel

theorem step123738 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,15,13,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123739 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,15,13,10,0,0,5,2] [] Required := by
  refine collision 2 5 9 12 38 ?_
  decide +kernel

theorem step123740 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,15,13,10,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step123741 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,15,13,10,0,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0x86141ac20d58d6a86b5254931478e41872083902),(697,p 0x218506b06b564c831468a41852082902),(465,p 0x74d6b4318c)] ?_
  decide +kernel

theorem step123742 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,15,13,10,16,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x10a0e690730839639ca325a0e54931478e41872083902),(2,p 0x850734839839cb2e520e4c831468a41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step123743 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,15,13,10,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98326 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,15,13,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step123738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123739⟩, True.intro⟩, step123740⟩, True.intro⟩, step123741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123742⟩, step123743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98327 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,0,13,10,15,0,5,2] [] Required := by
  refine priced 10002 [(260,p 0x42839a41cc20e59b3549325a0e54931478e41872083902),(130,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902),(519,p 0x42839a41cc1ce59b31492a520e4c831468a41852082902),(390,p 0x39ce14a508420318c)] ?_
  decide +kernel

theorem step123744 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,0,13,10,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step123745 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,0,13,10,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step123746 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,0,13,10,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step123747 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,0,13,10,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step152290 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,16,13,10,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152291 : Forces 17 181 18 [1,3,8,17,14,0,6,0,9,16,13,10,0,15,5,2] [] Required := by
  refine collision 2 5 9 12 39 ?_
  decide +kernel

theorem step152292 : Forces 17 181 18 [1,3,8,0,14,17,6,0,9,16,13,10,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step152293 : Forces 17 181 18 [1,3,8,0,14,0,6,17,9,16,13,10,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step152294 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,16,13,10,17,15,5,2] [] Required := by
  refine collision 9 12 12 16 39 ?_
  decide +kernel

theorem step123748 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,16,13,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step152290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152291⟩, True.intro⟩, step152292⟩, True.intro⟩, step152293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123749 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,0,13,10,16,15,5,2] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c731458a41852082902)] ?_
  decide +kernel

theorem step98328 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,0,13,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step123744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123745⟩, True.intro⟩, step123746⟩, True.intro⟩, step123747⟩, True.intro⟩, step123748⟩, True.intro⟩, True.intro⟩, step123749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78673 : Forces 17 181 15 [1,3,8,0,14,0,6,0,9,0,13,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98323⟩, True.intro⟩, step98324⟩, True.intro⟩, step98325⟩, True.intro⟩, step98326⟩, True.intro⟩, True.intro⟩, step98327⟩, step98328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98329 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,0,13,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e29062678c41862083102),(4,p 0x86141ac20d59b31492e5a0e29062278c41862083102),(12,p 0x86141ac1cd59b31492e520e25062278c41852082902),(8,p 0x4309ad6192d492a4a0e21061e58841842082102),(4,p 0x84d6b4b94a49121071a2108),(2,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step98330 : Forces 17 181 16 [1,3,8,15,0,14,6,0,9,0,13,10,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step98331 : Forces 17 181 16 [1,3,8,0,15,14,6,0,9,0,13,10,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step98332 : Forces 17 181 16 [1,3,8,0,0,14,6,15,9,0,13,10,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x430a0d6106acd9aa48c520628e29462688e41872083902),(1,p 0x10c2735835ab325a9229481e58a41842082102),(2,p 0x42d9ad6152949162108)] ?_
  decide +kernel

theorem step123750 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,15,13,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step123751 : Forces 17 181 17 [1,3,8,16,0,14,6,0,9,15,13,10,0,0,5,2] [] Required := by
  refine collision 0 4 9 11 28 ?_
  decide +kernel

theorem step123752 : Forces 17 181 17 [1,3,8,0,16,14,6,0,9,15,13,10,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step123753 : Forces 17 181 17 [1,3,8,0,0,14,6,16,9,15,13,10,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x430a0d6106ac6b5435a92678e41862083102),(2,p 0x216cd6b05922106),(1,p 0x2135ad162108)] ?_
  decide +kernel

theorem step123754 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,15,13,10,16,0,5,2] [] Required := by
  refine priced 21 [(1,p 0x10a0e690730839639ca32620e29062678e41872083902),(1,p 0x42839a39cc2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step123755 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,15,13,10,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98333 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,15,13,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step123750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123751⟩, step123752⟩, True.intro⟩, True.intro⟩, step123753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123754⟩, step123755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98334 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,0,13,10,15,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x42839a41cc20e59b3549325a0e29062678e41862083102),(527,p 0x2141cd1ce6192d49264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step98335 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,0,13,10,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78674 : Forces 17 181 15 [1,3,8,0,0,14,6,0,9,0,13,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98330⟩, step98331⟩, True.intro⟩, True.intro⟩, step98332⟩, True.intro⟩, step98333⟩, True.intro⟩, True.intro⟩, step98334⟩, step98335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78675 : Forces 17 181 15 [1,3,8,0,0,0,6,14,9,0,13,10,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step78676 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,14,13,10,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step78677 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,0,13,10,14,0,5,2] [] Required := by
  refine priced 9996 [(377,p 0x850734839841cb366a9264b41caa678e41862083102),(189,p 0x85073483983dcb36629254a41c9a268a41852082902),(377,p 0x42839a41cc32629254a41c99e58a41852082902)] ?_
  decide +kernel

theorem step78678 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,0,13,10,0,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835835ab32629254a41c99e68a41852082902),(1,p 0x35ad2a529244841c7962108),(1,p 0x35ad14a5084207962108)] ?_
  decide +kernel

theorem step61872 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,0,13,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step78671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78672⟩, step78673⟩, step78674⟩, True.intro⟩, step78675⟩, True.intro⟩, step78676⟩, True.intro⟩, True.intro⟩, step78677⟩, step78678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61873 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,0,0,10,13,0,5,2] [] Required := by
  refine priced 10000 [(90,p 0x10a0e6907310ba6a9264c41caa678e41872083902),(45,p 0x10a0e6907310ba6a9264b41caa678e41872083902),(90,p 0x10a0e6907310b66a9264b41caa678e41862083102),(45,p 0x10a0e690730eb662925ca41c9a268a41852082902),(361,p 0x10a0e690730eb6629254a41c9a268a41852082902),(45,p 0x10a0e690730db6629254a41c9a268a41852082902),(135,p 0x10a0e690730db2629254a41c9a268a41852082902),(45,p 0x10a0e690730db2629254a41c99e68a41852082902),(180,p 0x850734db25a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step61874 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,0,0,10,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4b94a5084206962108)] ?_
  decide +kernel

theorem step39435 : Forces 17 181 13 [1,3,8,0,0,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61867⟩, step61868⟩, step61869⟩, True.intro⟩, step61870⟩, True.intro⟩, step61871⟩, step61872⟩, True.intro⟩, step61873⟩, step61874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20224 : Forces 17 181 12 [1,3,8,0,0,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39435
  decide +kernel

theorem step8380 : Forces 17 181 11 [1,3,8,0,0,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20224
  decide +kernel

theorem step8381 : Forces 17 181 11 [1,3,8,0,0,0,6,0,9,0,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(68,p 0x2141cd430b66a925cb41caa678e41872083902),(202,p 0x2141cd430b66a925cb41caa678e41862083102),(271,p 0x2141cd42db6629254a41c9a268a41852082902),(270,p 0x2141cd3adb25a9254941c89e58a41842082102),(405,p 0x2141cd36dae5a9254941c89e58841842082102),(270,p 0x657294a1a294a),(136,p 0x5ca528294a)] ?_
  decide +kernel

end Pure17L181
