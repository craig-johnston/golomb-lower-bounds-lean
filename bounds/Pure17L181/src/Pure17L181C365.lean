import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78727 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,9,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step78728 : Forces 17 181 15 [1,3,8,14,0,0,6,0,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692e520e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51321071e314a)] ?_
  decide +kernel

theorem step98434 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,9,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step98435 : Forces 17 181 16 [1,3,8,15,14,0,6,0,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d25ca41c99062873103186),(769,p 0x216cd6b0c96b51321071e318a)] ?_
  decide +kernel

theorem step123900 : Forces 17 181 17 [1,3,8,0,14,15,6,0,10,9,0,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step123901 : Forces 17 181 17 [1,3,8,16,14,15,6,0,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step123902 : Forces 17 181 17 [1,3,8,0,14,15,6,16,10,9,0,13,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step123903 : Forces 17 181 17 [1,3,8,0,14,15,6,0,10,9,16,13,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step123904 : Forces 17 181 17 [1,3,8,0,14,15,6,0,10,9,0,13,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step123905 : Forces 17 181 17 [1,3,8,0,14,15,6,0,10,9,0,13,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98436 : Forces 17 181 16 [1,3,8,0,14,15,6,0,10,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123902⟩, True.intro⟩, True.intro⟩, step123903⟩, True.intro⟩, step123904⟩, step123905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98437 : Forces 17 181 16 [1,3,8,0,14,0,6,15,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 10001 [(189,p 0x430a0d621396a1ab48c5a062ce54a31488e41872083902),(754,p 0x218506b0d98b50c5a45ad04c831468a41852082902),(378,p 0xe9ad68b5ac318c)] ?_
  decide +kernel

theorem step123906 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,9,15,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123907 : Forces 17 181 17 [1,3,8,16,14,0,6,0,10,9,15,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step152400 : Forces 17 181 18 [1,3,8,0,14,16,6,0,10,9,15,13,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad5192d0714830941478c41862083102),(4,p 0x10c2835841ab1ad5172d0714830841478c41862083102),(12,p 0x10c2835839ab1ad517290712830841478c41852082902),(8,p 0x2184d6b0a92838841858841842082102),(4,p 0x426b5a44841c2108),(2,p 0x109ad6884202108)] ?_
  decide +kernel

theorem step152401 : Forces 17 181 18 [1,3,8,17,14,16,6,0,10,9,15,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 28 ?_
  decide +kernel

theorem step152402 : Forces 17 181 18 [1,3,8,0,14,16,6,17,10,9,15,13,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step152403 : Forces 17 181 18 [1,3,8,0,14,16,6,0,10,9,15,13,17,0,5,2] [] Required := by
  refine collision 4 6 11 13 30 ?_
  decide +kernel

theorem step152404 : Forces 17 181 18 [1,3,8,0,14,16,6,0,10,9,15,13,0,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step123908 : Forces 17 181 17 [1,3,8,0,14,16,6,0,10,9,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step152400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152403⟩, step152404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123909 : Forces 17 181 17 [1,3,8,0,14,0,6,16,10,9,15,13,0,0,5,2] [] Required := by
  refine priced 10003 [(331,p 0x86141ac20d58f6a86b5254a31488e41872083902),(413,p 0x430a0d60d6ac6b544c831468a41852082902),(82,p 0x2184e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step123910 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,9,15,13,16,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x42839a39cc2a520e44731458a41852082902),(1,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step123911 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,9,15,13,0,16,5,2] [] Required := by
  refine priced 8 [(1,p 0x42735835ab2a520e44731458a41852082902),(1,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step98438 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,9,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123907⟩, True.intro⟩, step123908⟩, True.intro⟩, step123909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123910⟩, step123911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98439 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,9,0,13,15,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc366ad431692e520e4c831478c41852082902),(1,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(2,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step98440 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,9,0,13,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step78729 : Forces 17 181 15 [1,3,8,0,14,0,6,0,10,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98435⟩, True.intro⟩, step98436⟩, True.intro⟩, step98437⟩, True.intro⟩, True.intro⟩, step98438⟩, True.intro⟩, step98439⟩, step98440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98441 : Forces 17 181 16 [1,3,8,0,0,14,6,0,10,9,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step98442 : Forces 17 181 16 [1,3,8,15,0,14,6,0,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1177,p 0x85b35ac325ad44c841c314a),(1176,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step98443 : Forces 17 181 16 [1,3,8,0,15,14,6,0,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 9998 [(408,p 0x430a0d621356a1ab4992d0714830941478e41872083902),(204,p 0x430a0d61b356a18b497290714830841478c41852082902),(1225,p 0x1f35ad16b5884202108),(816,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step98444 : Forces 17 181 16 [1,3,8,0,0,14,6,15,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 10003 [(328,p 0x430a0d621356a1ab48c5a062ce2d662a88e41872083902),(656,p 0x86139ac3662d42d691e58a41842082102),(491,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step123912 : Forces 17 181 17 [1,3,8,0,0,14,6,0,10,9,15,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step123913 : Forces 17 181 17 [1,3,8,16,0,14,6,0,10,9,15,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step123914 : Forces 17 181 17 [1,3,8,0,16,14,6,0,10,9,15,13,0,0,5,2] [] Required := by
  refine priced 10007 [(185,p 0x218506b0835639aa1ad499310716830a41478e41872083902),(371,p 0x218506b0835639aa1ad4992d0714830941478e41872083902),(1111,p 0xf9ad6884202108),(555,p 0x74d6b44210)] ?_
  decide +kernel

theorem step123915 : Forces 17 181 17 [1,3,8,0,0,14,6,16,10,9,15,13,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x430a0d6106ac6b5435a92678e41862083102),(2,p 0x216cd6b05922106),(1,p 0x2135ad162108)] ?_
  decide +kernel

theorem step152405 : Forces 17 181 18 [1,3,8,0,0,14,6,0,10,9,15,13,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step152406 : Forces 17 181 18 [1,3,8,17,0,14,6,0,10,9,15,13,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step152407 : Forces 17 181 18 [1,3,8,0,17,14,6,0,10,9,15,13,16,0,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step152408 : Forces 17 181 18 [1,3,8,0,0,14,6,17,10,9,15,13,16,0,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step152409 : Forces 17 181 18 [1,3,8,0,0,14,6,0,10,9,15,13,16,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step123916 : Forces 17 181 17 [1,3,8,0,0,14,6,0,10,9,15,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step152405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152406⟩, step152407⟩, True.intro⟩, True.intro⟩, step152408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123917 : Forces 17 181 17 [1,3,8,0,0,14,6,0,10,9,15,13,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step98445 : Forces 17 181 16 [1,3,8,0,0,14,6,0,10,9,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123913⟩, step123914⟩, True.intro⟩, True.intro⟩, step123915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123916⟩, step123917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123918 : Forces 17 181 17 [1,3,8,0,0,14,6,0,10,9,0,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step123919 : Forces 17 181 17 [1,3,8,16,0,14,6,0,10,9,0,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step152410 : Forces 17 181 18 [1,3,8,0,16,14,6,0,10,9,0,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e621356a18b4992d0714830941478c41862083102),(4,p 0x2141cd20e621356a18b4972d0714830841478c41862083102),(12,p 0x2141cd20e61d356a18b497290712830841478c41852082902),(8,p 0x850734c98b50b5a4a92838841858841842082102),(4,p 0x41ce325ad444841c2108),(2,p 0x41ce16b5884202108)] ?_
  decide +kernel

theorem step152411 : Forces 17 181 18 [1,3,8,17,16,14,6,0,10,9,0,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step152412 : Forces 17 181 18 [1,3,8,0,16,14,6,17,10,9,0,13,15,0,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step152413 : Forces 17 181 18 [1,3,8,0,16,14,6,0,10,9,17,13,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 30 ?_
  decide +kernel

theorem step152414 : Forces 17 181 18 [1,3,8,0,16,14,6,0,10,9,0,13,15,17,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step123920 : Forces 17 181 17 [1,3,8,0,16,14,6,0,10,9,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step152410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152412⟩, True.intro⟩, True.intro⟩, step152413⟩, True.intro⟩, True.intro⟩, step152414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123921 : Forces 17 181 17 [1,3,8,0,0,14,6,16,10,9,0,13,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x850734839874d5a862d22d682278c41852082902),(1,p 0x2141cd3262d42d691e58841842082102)] ?_
  decide +kernel

theorem step152415 : Forces 17 181 18 [1,3,8,0,0,14,6,0,10,9,16,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step152416 : Forces 17 181 18 [1,3,8,17,0,14,6,0,10,9,16,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step171031 : Forces 17 181 19 [1,3,8,0,17,14,6,0,10,9,16,13,15,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e5992d0714830941478c41862083102),(4,p 0x42839a41cc20e5972d0714830841478c41862083102),(12,p 0x42839a41cc1ce597290712830841478c41852082902),(8,p 0x850734a92838841858841842082102),(4,p 0x839c44841c2108),(2,p 0x20e7084202108)] ?_
  decide +kernel

theorem step171032 : Forces 17 181 19 [1,3,8,18,17,14,6,0,10,9,16,13,15,0,5,2] [] Required := by
  refine collision 1 4 10 12 29 ?_
  decide +kernel

theorem step171033 : Forces 17 181 19 [1,3,8,0,17,14,6,18,10,9,16,13,15,0,5,2] [] Required := by
  refine collision 7 9 11 13 28 ?_
  decide +kernel

theorem step171034 : Forces 17 181 19 [1,3,8,0,17,14,6,0,10,9,16,13,15,18,5,2] [] Required := by
  refine collision 9 11 13 16 25 ?_
  decide +kernel

theorem step152417 : Forces 17 181 18 [1,3,8,0,17,14,6,0,10,9,16,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step171031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152418 : Forces 17 181 18 [1,3,8,0,0,14,6,17,10,9,16,13,15,0,5,2] [] Required := by
  refine priced 10005 [(340,p 0x10a0e690730839639ca2678e41872083902),(213,p 0x42839a41cc2258a41852082902),(89,p 0x42839a39cc1e58a41852082902),(138,p 0x42839a39cc1e58a41842082102),(88,p 0x2141cd1e58a41842082102),(126,p 0x2141cd1e58841842082102),(163,p 0x41ce162108),(101,p 0x10738294a)] ?_
  decide +kernel

theorem step152419 : Forces 17 181 18 [1,3,8,0,0,14,6,0,10,9,16,13,15,17,5,2] [] Required := by
  refine priced 1 [(1,p 0x2108162108)] ?_
  decide +kernel

theorem step123922 : Forces 17 181 17 [1,3,8,0,0,14,6,0,10,9,16,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step152415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152416⟩, step152417⟩, True.intro⟩, True.intro⟩, step152418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123923 : Forces 17 181 17 [1,3,8,0,0,14,6,0,10,9,0,13,15,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step98446 : Forces 17 181 16 [1,3,8,0,0,14,6,0,10,9,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step123918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123919⟩, step123920⟩, True.intro⟩, True.intro⟩, step123921⟩, True.intro⟩, True.intro⟩, step123922⟩, True.intro⟩, True.intro⟩, step123923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98447 : Forces 17 181 16 [1,3,8,0,0,14,6,0,10,9,0,13,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78730 : Forces 17 181 15 [1,3,8,0,0,14,6,0,10,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98442⟩, step98443⟩, True.intro⟩, True.intro⟩, step98444⟩, True.intro⟩, True.intro⟩, step98445⟩, True.intro⟩, step98446⟩, step98447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78731 : Forces 17 181 15 [1,3,8,0,0,0,6,14,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x430a0d61b316a18b48b5a09a268a41852082902)] ?_
  decide +kernel

theorem step98448 : Forces 17 181 16 [1,3,8,0,0,0,6,0,10,9,14,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464b41caa678c41862083102),(4,p 0x430a0d6106ac6b545cb41caa278c41862083102),(12,p 0x430a0d60e6ac6b545ca41c9a278c41852082902),(8,p 0x10c26b5854941c89e58841842082102),(4,p 0x426b5a44841c79a2108),(2,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step98449 : Forces 17 181 16 [1,3,8,15,0,0,6,0,10,9,14,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step123924 : Forces 17 181 17 [1,3,8,0,15,0,6,0,10,9,14,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123925 : Forces 17 181 17 [1,3,8,16,15,0,6,0,10,9,14,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step123926 : Forces 17 181 17 [1,3,8,0,15,16,6,0,10,9,14,13,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x218506b0835641aa1ad499310716830a41478e41872083902),(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(2,p 0x109ad6884202108)] ?_
  decide +kernel

theorem step123927 : Forces 17 181 17 [1,3,8,0,15,0,6,16,10,9,14,13,0,0,5,2] [] Required := by
  refine priced 10003 [(331,p 0x86141ac20d58f6a86b5254a31488e41872083902),(413,p 0x430a0d60d6ac6b544c831468a41852082902),(82,p 0x2184e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step123928 : Forces 17 181 17 [1,3,8,0,15,0,6,0,10,9,14,13,16,0,5,2] [] Required := by
  refine priced 10000 [(290,p 0x10a0e690730839639ca32620e54931478e41872083902),(435,p 0x42839a41cc2e520e4c731468a41852082902),(289,p 0x2141cd2a4a0e44731458841842082102),(580,p 0xe738318c)] ?_
  decide +kernel

theorem step123929 : Forces 17 181 17 [1,3,8,0,15,0,6,0,10,9,14,13,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98450 : Forces 17 181 16 [1,3,8,0,15,0,6,0,10,9,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123925⟩, True.intro⟩, step123926⟩, True.intro⟩, step123927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123928⟩, step123929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98451 : Forces 17 181 16 [1,3,8,0,0,15,6,0,10,9,14,13,0,0,5,2] [] Required := by
  refine priced 10001 [(377,p 0x430a0d6106ac735435a932620e2d062678e41872083902),(378,p 0x218506b06b5635aa2e520e25061e68a41852082902),(566,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step98452 : Forces 17 181 16 [1,3,8,0,0,0,6,15,10,9,14,13,0,0,5,2] [] Required := by
  refine priced 10001 [(85,p 0x10c2835841ab20d50d6a4baa78e41872083902),(129,p 0x10c2835841ab1cd50d6a4aa278e41862083102),(42,p 0x86141ac1cd58d6a89a278c41862083102),(428,p 0x86141ac1ad58d6a89a268c41852082902),(256,p 0x2184d6b089e58a41842082102),(43,p 0x2174d6b089a48841842082102),(299,p 0x84d6b47962108),(171,p 0x1d35ad1a294a)] ?_
  decide +kernel

theorem step98453 : Forces 17 181 16 [1,3,8,0,0,0,6,0,10,9,14,13,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x8507347b985ca41c99e68a41852082902),(1,p 0x39ce1a294a)] ?_
  decide +kernel

theorem step98454 : Forces 17 181 16 [1,3,8,0,0,0,6,0,10,9,14,13,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884206962108)] ?_
  decide +kernel

theorem step78732 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,9,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98449⟩, step98450⟩, step98451⟩, True.intro⟩, step98452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98453⟩, step98454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78733 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,9,0,13,14,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a862d25ca41c9a268a41852082902),(555,p 0x85073483986cd5a862d254a41c99e68a41852082902),(556,p 0x1a294a)] ?_
  decide +kernel

theorem step78734 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,9,0,13,0,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step61890 : Forces 17 181 14 [1,3,8,0,0,0,6,0,10,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step78727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78728⟩, step78729⟩, step78730⟩, True.intro⟩, step78731⟩, True.intro⟩, True.intro⟩, step78732⟩, True.intro⟩, step78733⟩, step78734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78735 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,9,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a862d264b41caa678c41862083102),(4,p 0x10a0e6a184d5a862d25cb41caa278c41862083102),(12,p 0x10a0e6a174d5a862d25ca41c9a278c41852082902),(8,p 0x10a0e69b64c5a85ad254941c89e58841842082102),(4,p 0x10738cb25ad444841c79a2108),(2,p 0x10738c96b5884206962108)] ?_
  decide +kernel

theorem step78736 : Forces 17 181 15 [1,3,8,14,0,0,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 20 [(2,p 0x850734eb662d431692a520e44f18a40a51852882942),(1,p 0x10a0e69b64c5a85ad254941c89e2948),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step98455 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,9,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step98456 : Forces 17 181 16 [1,3,8,15,14,0,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 10004 [(233,p 0x42839a861396a1ab49931072a498a1cc40e61873083982),(25,p 0x42839a861396a1ab4992d072a498a1cc40e61873083982),(56,p 0x42839a861396a1ab4972d072a498a1cc40e61873083982),(26,p 0x42839a861396a18b4972d072a498a1cc40e61873083982),(213,p 0x42839a85b316a16b495290726418a),(227,p 0x42839a75b316a16b495250722398a),(88,p 0x42839a6db316a16b495250722398a),(126,p 0x42839a6d9316a16b495250722398a),(163,p 0x10738cb25ad444841c398c),(51,p 0x10738cae5ad444841c398c),(50,p 0x41ce325ad644841c398c)] ?_
  decide +kernel

theorem step123930 : Forces 17 181 17 [1,3,8,0,14,15,6,0,10,9,0,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step123931 : Forces 17 181 17 [1,3,8,16,14,15,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab50c5a4c96838a4184a0a),(4,p 0x2141cd4309ab50c5a4b96838a418420a),(12,p 0x2141cd42e9ab50c5a4b948389418420a),(8,p 0x10a0e69b64c5a85ad254941c420c),(4,p 0x839c6592d6a22420e),(2,p 0x839c64b5ac4210)] ?_
  decide +kernel

theorem step123932 : Forces 17 181 17 [1,3,8,0,14,15,6,16,10,9,0,0,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step123933 : Forces 17 181 17 [1,3,8,0,14,15,6,0,10,9,16,0,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step123934 : Forces 17 181 17 [1,3,8,0,14,15,6,0,10,9,0,16,13,0,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step123935 : Forces 17 181 17 [1,3,8,0,14,15,6,0,10,9,0,0,13,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98457 : Forces 17 181 16 [1,3,8,0,14,15,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step123930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123932⟩, True.intro⟩, True.intro⟩, step123933⟩, step123934⟩, True.intro⟩, step123935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98458 : Forces 17 181 16 [1,3,8,0,14,0,6,15,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 5000 [(35,p 0x42839a85d356a1ab48c5a062ce5ca31488e41872083902),(106,p 0x2141cd36d98b50c5a45ad04c831478a41852082902),(669,p 0x10a0e69b64c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step98459 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,9,15,0,13,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141cd3a6b16318a2a520e44731458a41852082902),(769,p 0x2141cd366316318a2a4a0e44731458841842082102),(2308,p 0xc630318c)] ?_
  decide +kernel

theorem step98460 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,9,0,15,13,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc366ad431692e520e4c831478c41852082902),(1,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(2,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step98461 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,9,0,0,13,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step78737 : Forces 17 181 15 [1,3,8,0,14,0,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step98455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98456⟩, True.intro⟩, step98457⟩, True.intro⟩, step98458⟩, True.intro⟩, True.intro⟩, step98459⟩, step98460⟩, True.intro⟩, step98461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98462 : Forces 17 181 16 [1,3,8,0,0,14,6,0,10,9,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e29062678c41862083102),(4,p 0x8507350c26ad431692e5a0e29062278c41862083102),(12,p 0x8507350ba6ad431692e520e25062278c41852082902),(8,p 0x850734db262d42d692a4a0e21061e58841842082102),(4,p 0x41ce32c96b51121071a2108),(2,p 0x41ce325ad62108162108)] ?_
  decide +kernel

theorem step98463 : Forces 17 181 16 [1,3,8,15,0,14,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x42839a85d356a1ab4972d071483111ca40e51872883942),(1000,p 0x850734db262d42d692a4a0e21061e2948),(667,p 0x739c64b5ac294a)] ?_
  decide +kernel

theorem step123936 : Forces 17 181 17 [1,3,8,0,15,14,6,0,10,9,0,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step123937 : Forces 17 181 17 [1,3,8,16,15,14,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab50c5a4c96838a4184a0a),(4,p 0x2141cd4309ab50c5a4b96838a418420a),(12,p 0x2141cd42e9ab50c5a4b948389418420a),(8,p 0x10a0e69b64c5a85ad254941c420c),(4,p 0x839c6592d6a22420e),(2,p 0x839c64b5ac4210)] ?_
  decide +kernel

theorem step123938 : Forces 17 181 17 [1,3,8,0,15,14,6,16,10,9,0,0,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step123939 : Forces 17 181 17 [1,3,8,0,15,14,6,0,10,9,16,0,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step123940 : Forces 17 181 17 [1,3,8,0,15,14,6,0,10,9,0,16,13,0,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step123941 : Forces 17 181 17 [1,3,8,0,15,14,6,0,10,9,0,0,13,16,5,2] [] Required := by
  refine collision 4 6 12 14 29 ?_
  decide +kernel

theorem step98464 : Forces 17 181 16 [1,3,8,0,15,14,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step123936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123938⟩, True.intro⟩, True.intro⟩, step123939⟩, step123940⟩, True.intro⟩, step123941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98465 : Forces 17 181 16 [1,3,8,0,0,14,6,15,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e6a16cd5a85ad22d682268a41852082902)] ?_
  decide +kernel

theorem step98466 : Forces 17 181 16 [1,3,8,0,0,14,6,0,10,9,15,0,13,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x42839a85062c73143589325a0e29062678e41872083902),(937,p 0x2141cd366316318a2a4a0e21061e58841842082102),(312,p 0x739c318c162108),(625,p 0xc630294a)] ?_
  decide +kernel

theorem step123942 : Forces 17 181 17 [1,3,8,0,0,14,6,0,10,9,0,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step123943 : Forces 17 181 17 [1,3,8,16,0,14,6,0,10,9,0,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step152420 : Forces 17 181 18 [1,3,8,0,16,14,6,0,10,9,0,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e621356a18b4992d0714830941478c41862083102),(4,p 0x2141cd20e621356a18b4972d0714830841478c41862083102),(12,p 0x2141cd20e61d356a18b497290712830841478c41852082902),(8,p 0x850734c98b50b5a4a92838841858841842082102),(4,p 0x41ce325ad444841c2108),(2,p 0x41ce16b5884202108)] ?_
  decide +kernel

theorem step152421 : Forces 17 181 18 [1,3,8,17,16,14,6,0,10,9,0,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step152422 : Forces 17 181 18 [1,3,8,0,16,14,6,17,10,9,0,15,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step152423 : Forces 17 181 18 [1,3,8,0,16,14,6,0,10,9,17,15,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step152424 : Forces 17 181 18 [1,3,8,0,16,14,6,0,10,9,0,15,13,17,5,2] [] Required := by
  refine collision 4 6 12 14 30 ?_
  decide +kernel

theorem step123944 : Forces 17 181 17 [1,3,8,0,16,14,6,0,10,9,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step152420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152422⟩, True.intro⟩, True.intro⟩, step152423⟩, True.intro⟩, True.intro⟩, step152424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123945 : Forces 17 181 17 [1,3,8,0,0,14,6,16,10,9,0,15,13,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x850734839874d5a862d22d682278c41852082902),(1,p 0x2141cd3262d42d691e58841842082102)] ?_
  decide +kernel

theorem step152425 : Forces 17 181 18 [1,3,8,0,0,14,6,0,10,9,16,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step152426 : Forces 17 181 18 [1,3,8,17,0,14,6,0,10,9,16,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step152427 : Forces 17 181 18 [1,3,8,0,17,14,6,0,10,9,16,15,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 31 ?_
  decide +kernel

theorem step152428 : Forces 17 181 18 [1,3,8,0,0,14,6,17,10,9,16,15,13,0,5,2] [] Required := by
  refine priced 10005 [(340,p 0x10a0e690730839639ca2678e41872083902),(213,p 0x42839a41cc2258a41852082902),(89,p 0x42839a39cc1e58a41852082902),(138,p 0x42839a39cc1e58a41842082102),(88,p 0x2141cd1e58a41842082102),(126,p 0x2141cd1e58841842082102),(163,p 0x41ce162108),(101,p 0x10738294a)] ?_
  decide +kernel

theorem step152429 : Forces 17 181 18 [1,3,8,0,0,14,6,0,10,9,16,15,13,17,5,2] [] Required := by
  refine collision 8 11 12 15 35 ?_
  decide +kernel

theorem step123946 : Forces 17 181 17 [1,3,8,0,0,14,6,0,10,9,16,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step152425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152426⟩, step152427⟩, True.intro⟩, True.intro⟩, step152428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123947 : Forces 17 181 17 [1,3,8,0,0,14,6,0,10,9,0,15,13,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step98467 : Forces 17 181 16 [1,3,8,0,0,14,6,0,10,9,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step123942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123943⟩, step123944⟩, True.intro⟩, True.intro⟩, step123945⟩, True.intro⟩, True.intro⟩, step123946⟩, True.intro⟩, True.intro⟩, step123947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98468 : Forces 17 181 16 [1,3,8,0,0,14,6,0,10,9,0,0,13,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78738 : Forces 17 181 15 [1,3,8,0,0,14,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step98462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98463⟩, step98464⟩, True.intro⟩, True.intro⟩, step98465⟩, True.intro⟩, True.intro⟩, step98466⟩, step98467⟩, True.intro⟩, step98468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78739 : Forces 17 181 15 [1,3,8,0,0,0,6,14,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x8507350c26ad4316918b40b59caa678c41862083102),(1,p 0x42839a85d356a18b48b5a09a278c41852082902),(2,p 0x2141cd36c98b50b5a489e58841842082102)] ?_
  decide +kernel

theorem step78740 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,9,14,0,13,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42839a6cd62c631454941c89e58a41842082102),(1666,p 0x318c1a294a)] ?_
  decide +kernel

theorem step78741 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,9,0,14,13,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a862d25ca41c9a268a41852082902),(555,p 0x85073483986cd5a862d254a41c99e68a41852082902),(556,p 0x1a294a)] ?_
  decide +kernel

theorem step78742 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,9,0,0,13,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step61891 : Forces 17 181 14 [1,3,8,0,0,0,6,0,10,9,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step78735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78736⟩, step78737⟩, step78738⟩, True.intro⟩, step78739⟩, True.intro⟩, True.intro⟩, step78740⟩, step78741⟩, True.intro⟩, step78742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61892 : Forces 17 181 14 [1,3,8,0,0,0,6,0,10,9,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884206962108)] ?_
  decide +kernel

theorem step61893 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,9,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51964b41caa678c41862083102),(4,p 0x21861418b1ac5195cb41caa278c41862083102),(12,p 0x21861398b1ac5195ca41c9a278c41852082902),(8,p 0x2185b318b18c51754941c89e58841842082102),(4,p 0x10b6c98c59544841c79a2108),(2,p 0x10b663184c84206962108)] ?_
  decide +kernel

theorem step61894 : Forces 17 181 14 [1,3,8,13,0,0,6,0,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x10c2d9ac58c628bae520e44f18a40a51852882942),(1667,p 0x42db2631655121071e314a)] ?_
  decide +kernel

theorem step78743 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,9,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step78744 : Forces 17 181 15 [1,3,8,14,13,0,6,0,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b146592d072a498a1cc40c61863083182),(4,p 0x86185062c6b146572d072a418a1cc40c61863083182),(12,p 0x21861398b1ac5195ca41c99062873103186),(8,p 0x8616cc62c63145d5250722398a),(4,p 0x42db2631655121071e318a),(2,p 0x10b663184c8420318c)] ?_
  decide +kernel

theorem step78745 : Forces 17 181 15 [1,3,8,0,13,14,6,0,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(344,p 0x86185062c83146d9310716830a41488e41872083902),(57,p 0x86184f62c6b14657290712830841478e41872083902),(459,p 0x430b66b16318a2ea92838841858a41842082102),(487,p 0x10b663184c84202108)] ?_
  decide +kernel

theorem step78746 : Forces 17 181 15 [1,3,8,0,13,0,6,14,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10007 [(323,p 0x86185062c83146cc4a0624e5c931488e41872083902),(645,p 0x8616cd62c63145ca4a04a4e44731458a41842082102),(645,p 0x7db318c1294863182108)] ?_
  decide +kernel

theorem step98469 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,9,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step98470 : Forces 17 181 16 [1,3,8,15,13,0,6,0,14,9,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step98471 : Forces 17 181 16 [1,3,8,0,13,15,6,0,14,9,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(465,p 0x430c28316398a1ac4992d0716830941478e41872083902),(465,p 0x10c2d98c58c628a92838841858841842082102),(233,p 0x42d98c6084202108),(465,p 0xeb66318)] ?_
  decide +kernel

theorem step98472 : Forces 17 181 16 [1,3,8,0,13,0,6,15,14,9,10,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x8616cd62c631444831458a41852082902),(2,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step98473 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,9,10,15,0,0,5,2] [] Required := by
  refine priced 9997 [(170,p 0x430a0d6106ac835435a932620e5ca31488e41872083902),(199,p 0x430a0d6106ac835435a9325a0e54931478e41872083902),(100,p 0x2184e6b06b5635aa2e520e44731468a41852082902),(213,p 0x2184e6b06b5635aa2e520e44731458a41852082902),(99,p 0x10c2735835ab2a4a0e44731458a41852082902),(526,p 0x84d6b489083873182108)] ?_
  decide +kernel

theorem step98474 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,9,10,0,15,0,5,2] [] Required := by
  refine priced 10000 [(61,p 0x42839a85062c8314358932620e5ca31488e41872083902),(212,p 0x42839a85062c8314358932620e5c931478e41872083902),(30,p 0x42839a85062c83143589325a0e54931478e41872083902),(818,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(182,p 0x839c318c1084073182108)] ?_
  decide +kernel

theorem step98475 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,9,10,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step78747 : Forces 17 181 15 [1,3,8,0,13,0,6,0,14,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98470⟩, True.intro⟩, step98471⟩, True.intro⟩, step98472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98473⟩, step98474⟩, step98475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78748 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,9,10,14,0,0,5,2] [] Required := by
  refine priced 9999 [(377,p 0x86141ac20d5906a8db2620e54931488e41872083902),(189,p 0x8613dac1ad58d6a8cae520e44831458a41852082902),(189,p 0x4309ad60d6acbaa4a0e44731458a41852082902),(566,p 0x2135ad2a89083873182108)] ?_
  decide +kernel

theorem step98476 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,9,10,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step98477 : Forces 17 181 16 [1,3,8,15,13,0,6,0,0,9,10,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step98478 : Forces 17 181 16 [1,3,8,0,13,15,6,0,0,9,10,0,14,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x42839a85062c7b146d92d0716830941488e41872083902),(540,p 0x41ce18c61544841c2108),(270,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step98479 : Forces 17 181 16 [1,3,8,0,13,0,6,15,0,9,10,0,14,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x42839a85062c83146cc4a0624e5c931488e41872083902),(833,p 0x42839a6cd62c63145ca4a04a4e44731458a41842082102),(278,p 0x839c318c1294873182108)] ?_
  decide +kernel

theorem step98480 : Forces 17 181 16 [1,3,8,0,13,0,6,0,15,9,10,0,14,0,5,2] [] Required := by
  refine priced 10000 [(61,p 0x42839a85062c8314358932620e5ca31488e41872083902),(212,p 0x42839a85062c8314358932620e5c931478e41872083902),(30,p 0x42839a85062c83143589325a0e54931478e41872083902),(818,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(182,p 0x839c318c1084073182108)] ?_
  decide +kernel

theorem step98481 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,9,10,15,14,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x42839a41cc20e590728db2620e54931488e41872083902),(1,p 0x10a0e68e730baa4a0e44731458a41852082902),(2,p 0x739c4c8420318c),(1,p 0x39ce264210)] ?_
  decide +kernel

theorem step98482 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,9,10,0,14,15,5,2] [] Required := by
  refine priced 8 [(1,p 0xe9ac58c628baa4a0e44731458a41852082902),(2,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step78749 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,9,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step98476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98477⟩, True.intro⟩, step98478⟩, True.intro⟩, step98479⟩, step98480⟩, True.intro⟩, True.intro⟩, step98481⟩, True.intro⟩, step98482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78750 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,9,10,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step61895 : Forces 17 181 14 [1,3,8,0,13,0,6,0,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78744⟩, True.intro⟩, step78745⟩, True.intro⟩, step78746⟩, step78747⟩, True.intro⟩, True.intro⟩, step78748⟩, step78749⟩, step78750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61896 : Forces 17 181 14 [1,3,8,0,0,13,6,0,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step61897 : Forces 17 181 14 [1,3,8,0,0,0,6,13,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step61898 : Forces 17 181 14 [1,3,8,0,0,0,6,0,13,9,10,0,0,0,5,2] [] Required := by
  refine priced 4998 [(78,p 0x10c30a0c5906286b1264c41cba678e41872083902),(78,p 0x10c30a0c58e6286b1264b41caa678e41872083902),(391,p 0x8616cd62c631454941c89e58a41842082102),(156,p 0x42db2631644841c7962108)] ?_
  decide +kernel

theorem step61899 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,9,10,13,0,0,5,2] [] Required := by
  refine priced 9998 [(321,p 0x10c2835841ab20d51b64c41cba688e41872083902),(80,p 0x10c2835841ab20d51b64c41caa678e41872083902),(160,p 0x10c2835839ab1ad5195ca41c8a268a41852082902),(134,p 0x86139ac1ad59954a41c89e58a41852082902),(268,p 0x426b5a55121071e5922106),(213,p 0x109ad69344841c6962108)] ?_
  decide +kernel

theorem step61900 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,9,10,0,13,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e6a1418b20c51b64b41caa688e41872083902),(1,p 0x10a0e69b358b18c51754941c89e58a41842082102),(2,p 0x10a0e69b358b18c51754941c89e58841842082102)] ?_
  decide +kernel

theorem step61901 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,9,10,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c84206962108)] ?_
  decide +kernel

theorem step39438 : Forces 17 181 13 [1,3,8,0,0,0,6,0,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61894⟩, step61895⟩, step61896⟩, True.intro⟩, step61897⟩, step61898⟩, True.intro⟩, True.intro⟩, step61899⟩, step61900⟩, step61901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20227 : Forces 17 181 12 [1,3,8,0,0,0,6,0,0,9,10,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39438
  decide +kernel

theorem step8389 : Forces 17 181 11 [1,3,8,0,0,0,6,0,0,9,10,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20227
  decide +kernel

theorem step61902 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,9,0,10,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step61903 : Forces 17 181 14 [1,3,8,13,0,0,6,0,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

end Pure17L181
