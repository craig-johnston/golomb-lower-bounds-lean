import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78599 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,10,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step78600 : Forces 17 181 15 [1,3,8,14,0,0,6,0,9,10,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692e520e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51321071e314a)] ?_
  decide +kernel

theorem step98168 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,10,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step98169 : Forces 17 181 16 [1,3,8,15,14,0,6,0,9,10,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d25ca41c99062873103186),(769,p 0x216cd6b0c96b51321071e318a)] ?_
  decide +kernel

theorem step123510 : Forces 17 181 17 [1,3,8,0,14,15,6,0,9,10,0,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step123511 : Forces 17 181 17 [1,3,8,16,14,15,6,0,9,10,0,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step123512 : Forces 17 181 17 [1,3,8,0,14,15,6,16,9,10,0,13,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step123513 : Forces 17 181 17 [1,3,8,0,14,15,6,0,9,10,16,13,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step123514 : Forces 17 181 17 [1,3,8,0,14,15,6,0,9,10,0,13,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step123515 : Forces 17 181 17 [1,3,8,0,14,15,6,0,9,10,0,13,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98170 : Forces 17 181 16 [1,3,8,0,14,15,6,0,9,10,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123512⟩, True.intro⟩, True.intro⟩, step123513⟩, True.intro⟩, step123514⟩, step123515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98171 : Forces 17 181 16 [1,3,8,0,14,0,6,15,9,10,0,13,0,0,5,2] [] Required := by
  refine priced 10001 [(189,p 0x430a0d621396a1ab48c5a062ce54a31488e41872083902),(754,p 0x218506b0d98b50c5a45ad04c831468a41852082902),(378,p 0xe9ad68b5ac318c)] ?_
  decide +kernel

theorem step123516 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,10,15,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123517 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,10,15,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step152125 : Forces 17 181 18 [1,3,8,0,14,16,6,0,9,10,15,13,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad5192d0714830941478c41862083102),(4,p 0x10c2835841ab1ad5172d0714830841478c41862083102),(12,p 0x10c2835839ab1ad517290712830841478c41852082902),(8,p 0x2184d6b0a92838841858841842082102),(4,p 0x426b5a44841c2108),(2,p 0x109ad6884202108)] ?_
  decide +kernel

theorem step152126 : Forces 17 181 18 [1,3,8,17,14,16,6,0,9,10,15,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 28 ?_
  decide +kernel

theorem step152127 : Forces 17 181 18 [1,3,8,0,14,16,6,17,9,10,15,13,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step152128 : Forces 17 181 18 [1,3,8,0,14,16,6,0,9,10,15,13,17,0,5,2] [] Required := by
  refine collision 4 6 11 13 30 ?_
  decide +kernel

theorem step152129 : Forces 17 181 18 [1,3,8,0,14,16,6,0,9,10,15,13,0,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step123518 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,10,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step152125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152128⟩, step152129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123519 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,10,15,13,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step123520 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,10,15,13,16,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x42839a39cc2a520e44731458a41852082902),(1,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step123521 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,10,15,13,0,16,5,2] [] Required := by
  refine priced 8 [(1,p 0x42735835ab2a520e44731458a41852082902),(1,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step98172 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,10,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123517⟩, True.intro⟩, step123518⟩, True.intro⟩, step123519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123520⟩, step123521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98173 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,10,0,13,15,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x42839a41cc4272d43569325a0e54931478e41872083902),(574,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(246,p 0x42839a41cc3662d431692a520e4c731468a41852082902),(491,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step98174 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,10,0,13,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step78601 : Forces 17 181 15 [1,3,8,0,14,0,6,0,9,10,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98169⟩, True.intro⟩, step98170⟩, True.intro⟩, step98171⟩, True.intro⟩, True.intro⟩, step98172⟩, True.intro⟩, step98173⟩, step98174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98175 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,10,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step98176 : Forces 17 181 16 [1,3,8,15,0,14,6,0,9,10,0,13,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1177,p 0x85b35ac325ad44c841c314a),(1176,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step98177 : Forces 17 181 16 [1,3,8,0,15,14,6,0,9,10,0,13,0,0,5,2] [] Required := by
  refine priced 10002 [(465,p 0x430a0d621356a1ab4992d0714830941478e41872083902),(233,p 0x430a0d61b316a18b495290712830841468a41852082902),(465,p 0x2135ad16b5884202108),(930,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step98178 : Forces 17 181 16 [1,3,8,0,0,14,6,15,9,10,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(83,p 0x10c283586cd5a862d231682278c41862083102),(743,p 0x10c283586cd5a862d22d682268c41852082902),(248,p 0x42e9ad619316a1a48841842082102),(496,p 0x42d9ad6192d6a1a2108)] ?_
  decide +kernel

theorem step123522 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,10,15,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step123523 : Forces 17 181 17 [1,3,8,16,0,14,6,0,9,10,15,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step123524 : Forces 17 181 17 [1,3,8,0,16,14,6,0,9,10,15,13,0,0,5,2] [] Required := by
  refine priced 10007 [(185,p 0x218506b0835639aa1ad499310716830a41478e41872083902),(371,p 0x218506b0835639aa1ad4992d0714830941478e41872083902),(1111,p 0xf9ad6884202108),(555,p 0x74d6b44210)] ?_
  decide +kernel

theorem step123525 : Forces 17 181 17 [1,3,8,0,0,14,6,16,9,10,15,13,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step152130 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,10,15,13,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step152131 : Forces 17 181 18 [1,3,8,17,0,14,6,0,9,10,15,13,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step170963 : Forces 17 181 19 [1,3,8,0,17,14,6,0,9,10,15,13,16,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e5992d0714830941478c41862083102),(4,p 0x42839a41cc20e5972d0714830841478c41862083102),(12,p 0x42839a41cc1ce597290712830841478c41852082902),(8,p 0x850734a92838841858841842082102),(4,p 0x839c44841c2108),(2,p 0x20e7084202108)] ?_
  decide +kernel

theorem step170964 : Forces 17 181 19 [1,3,8,18,17,14,6,0,9,10,15,13,16,0,5,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step170965 : Forces 17 181 19 [1,3,8,0,17,14,6,18,9,10,15,13,16,0,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step170966 : Forces 17 181 19 [1,3,8,0,17,14,6,0,9,10,15,13,16,18,5,2] [] Required := by
  refine collision 9 11 13 16 25 ?_
  decide +kernel

theorem step152132 : Forces 17 181 18 [1,3,8,0,17,14,6,0,9,10,15,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step170963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152133 : Forces 17 181 18 [1,3,8,0,0,14,6,17,9,10,15,13,16,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb2678c41862083102),(4,p 0x850734839841cb2278c41862083102),(12,p 0x850734839839cb2278c41852082902),(8,p 0x2141cd1e58841842082102),(4,p 0x41ce1a2108),(2,p 0x41ce162108)] ?_
  decide +kernel

theorem step152134 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,10,15,13,16,17,5,2] [] Required := by
  refine collision 9 12 12 15 38 ?_
  decide +kernel

theorem step123526 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,10,15,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step152130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152131⟩, step152132⟩, True.intro⟩, True.intro⟩, step152133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123527 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,10,15,13,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step98179 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,10,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123523⟩, step123524⟩, True.intro⟩, True.intro⟩, step123525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123526⟩, step123527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123528 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,10,0,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step123529 : Forces 17 181 17 [1,3,8,16,0,14,6,0,9,10,0,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step152135 : Forces 17 181 18 [1,3,8,0,16,14,6,0,9,10,0,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e621356a18b4992d0714830941478c41862083102),(4,p 0x2141cd20e621356a18b4972d0714830841478c41862083102),(12,p 0x2141cd20e61d356a18b497290712830841478c41852082902),(8,p 0x850734c98b50b5a4a92838841858841842082102),(4,p 0x41ce325ad444841c2108),(2,p 0x41ce16b5884202108)] ?_
  decide +kernel

theorem step152136 : Forces 17 181 18 [1,3,8,17,16,14,6,0,9,10,0,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step152137 : Forces 17 181 18 [1,3,8,0,16,14,6,17,9,10,0,13,15,0,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step152138 : Forces 17 181 18 [1,3,8,0,16,14,6,0,9,10,17,13,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 30 ?_
  decide +kernel

theorem step152139 : Forces 17 181 18 [1,3,8,0,16,14,6,0,9,10,0,13,15,17,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step123530 : Forces 17 181 17 [1,3,8,0,16,14,6,0,9,10,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step152135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152137⟩, True.intro⟩, True.intro⟩, step152138⟩, True.intro⟩, True.intro⟩, step152139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123531 : Forces 17 181 17 [1,3,8,0,0,14,6,16,9,10,0,13,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x85073483986cd5a862d22d682268a41852082902)] ?_
  decide +kernel

theorem step152140 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,10,16,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step152141 : Forces 17 181 18 [1,3,8,17,0,14,6,0,9,10,16,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step170967 : Forces 17 181 19 [1,3,8,0,17,14,6,0,9,10,16,13,15,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e5992d0714830941478c41862083102),(4,p 0x42839a41cc20e5972d0714830841478c41862083102),(12,p 0x42839a41cc1ce597290712830841478c41852082902),(8,p 0x850734a92838841858841842082102),(4,p 0x839c44841c2108),(2,p 0x20e7084202108)] ?_
  decide +kernel

theorem step170968 : Forces 17 181 19 [1,3,8,18,17,14,6,0,9,10,16,13,15,0,5,2] [] Required := by
  refine collision 1 4 10 12 29 ?_
  decide +kernel

theorem step170969 : Forces 17 181 19 [1,3,8,0,17,14,6,18,9,10,16,13,15,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step177941 : Forces 17 181 22 [1,3,8,0,17,14,6,0,9,10,16,13,15,18,5,2] [21] Required := by
  refine priced 282 [(4,p 0x192d0714830941478c41862083102),(4,p 0x172d0714830841478c41862083102),(12,p 0x17290712830841478c41852082902),(8,p 0xa92838841858841842082102),(4,p 0x44841c2108),(2,p 0x84202108)] ?_
  decide +kernel

theorem step177942 : Forces 17 181 22 [1,3,8,21,17,14,6,0,9,10,16,13,15,18,5,2] [] Required := by
  refine collision 3 5 12 15 38 ?_
  decide +kernel

theorem step177943 : Forces 17 181 22 [1,3,8,0,17,14,6,21,9,10,16,13,15,18,5,2] [] Required := by
  refine collision 7 10 12 16 40 ?_
  decide +kernel

theorem step177711 : Forces 17 181 21 [1,3,8,0,17,14,6,0,9,10,16,13,15,18,5,2] [] Required := by
  refine splitGap ?_ step177941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176807 : Forces 17 181 20 [1,3,8,0,17,14,6,0,9,10,16,13,15,18,5,2] [] Required := by
  refine advance 5 7 ?_ step177711
  decide +kernel

theorem step170970 : Forces 17 181 19 [1,3,8,0,17,14,6,0,9,10,16,13,15,18,5,2] [] Required := by
  refine advance 8 10 ?_ step176807
  decide +kernel

theorem step152142 : Forces 17 181 18 [1,3,8,0,17,14,6,0,9,10,16,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step170967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152143 : Forces 17 181 18 [1,3,8,0,0,14,6,17,9,10,16,13,15,0,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step152144 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,10,16,13,15,17,5,2] [] Required := by
  refine collision 9 12 12 16 39 ?_
  decide +kernel

theorem step123532 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,10,16,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step152140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152141⟩, step152142⟩, True.intro⟩, True.intro⟩, step152143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123533 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,10,0,13,15,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step98180 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,10,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step123528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123529⟩, step123530⟩, True.intro⟩, True.intro⟩, step123531⟩, True.intro⟩, True.intro⟩, step123532⟩, True.intro⟩, True.intro⟩, step123533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98181 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,10,0,13,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78602 : Forces 17 181 15 [1,3,8,0,0,14,6,0,9,10,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98176⟩, step98177⟩, True.intro⟩, True.intro⟩, step98178⟩, True.intro⟩, True.intro⟩, step98179⟩, True.intro⟩, step98180⟩, step98181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78603 : Forces 17 181 15 [1,3,8,0,0,0,6,14,9,10,0,13,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x86141ac426ad4316918b40b59caa678c41862083102),(1,p 0x430a0d61d356a18b48b5a09a278c41852082902),(2,p 0x2184d6b0c98b50b5a489e58841842082102)] ?_
  decide +kernel

theorem step98182 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,10,14,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464b41caa678c41862083102),(4,p 0x430a0d6106ac6b545cb41caa278c41862083102),(12,p 0x430a0d60e6ac6b545ca41c9a278c41852082902),(8,p 0x10c26b5854941c89e58841842082102),(4,p 0x426b5a44841c79a2108),(2,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step98183 : Forces 17 181 16 [1,3,8,15,0,0,6,0,9,10,14,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step123534 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,10,14,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123535 : Forces 17 181 17 [1,3,8,16,15,0,6,0,9,10,14,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step123536 : Forces 17 181 17 [1,3,8,0,15,16,6,0,9,10,14,13,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step123537 : Forces 17 181 17 [1,3,8,0,15,0,6,16,9,10,14,13,0,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x86141ac20d58e6a86b5254a31488e41872083902),(571,p 0x430a0d60d6ac6b544c831468a41852082902)] ?_
  decide +kernel

theorem step123538 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,10,14,13,16,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x42839a39cc2a520e44731458a41852082902),(1,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step123539 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,10,14,13,0,16,5,2] [] Required := by
  refine priced 8 [(1,p 0x42735835ab2a520e44731458a41852082902),(1,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step98184 : Forces 17 181 16 [1,3,8,0,15,0,6,0,9,10,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123535⟩, True.intro⟩, step123536⟩, True.intro⟩, step123537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123538⟩, step123539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123540 : Forces 17 181 17 [1,3,8,0,0,15,6,0,9,10,14,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step123541 : Forces 17 181 17 [1,3,8,16,0,15,6,0,9,10,14,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step123542 : Forces 17 181 17 [1,3,8,0,16,15,6,0,9,10,14,13,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step123543 : Forces 17 181 17 [1,3,8,0,0,15,6,16,9,10,14,13,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step123544 : Forces 17 181 17 [1,3,8,0,0,15,6,0,9,10,14,13,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc2e520e25061e68a41852082902)] ?_
  decide +kernel

theorem step123545 : Forces 17 181 17 [1,3,8,0,0,15,6,0,9,10,14,13,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98185 : Forces 17 181 16 [1,3,8,0,0,15,6,0,9,10,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123541⟩, step123542⟩, True.intro⟩, True.intro⟩, step123543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123544⟩, step123545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98186 : Forces 17 181 16 [1,3,8,0,0,0,6,15,9,10,14,13,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step98187 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,10,14,13,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x8507347b985ca41c99e68a41852082902),(1,p 0x39ce1a294a)] ?_
  decide +kernel

theorem step98188 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,10,14,13,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884206962108)] ?_
  decide +kernel

theorem step78604 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,10,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98183⟩, step98184⟩, step98185⟩, True.intro⟩, step98186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98187⟩, step98188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78605 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,10,0,13,14,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a862d25ca41c9a268a41852082902),(555,p 0x85073483986cd5a862d254a41c99e68a41852082902),(556,p 0x1a294a)] ?_
  decide +kernel

theorem step78606 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,10,0,13,0,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step61854 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,10,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step78599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78600⟩, step78601⟩, step78602⟩, True.intro⟩, step78603⟩, True.intro⟩, True.intro⟩, step78604⟩, True.intro⟩, step78605⟩, step78606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78607 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,10,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a862d264b41caa678c41862083102),(4,p 0x10a0e6a184d5a862d25cb41caa278c41862083102),(12,p 0x10a0e6a174d5a862d25ca41c9a278c41852082902),(8,p 0x10a0e69b64c5a85ad254941c89e58841842082102),(4,p 0x10738cb25ad444841c79a2108),(2,p 0x10738c96b5884206962108)] ?_
  decide +kernel

theorem step78608 : Forces 17 181 15 [1,3,8,14,0,0,6,0,9,10,0,0,13,0,5,2] [] Required := by
  refine priced 20 [(2,p 0x850734eb662d431692a520e44f18a40a51852882942),(1,p 0x10a0e69b64c5a85ad254941c89e2948),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step98189 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,10,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step98190 : Forces 17 181 16 [1,3,8,15,14,0,6,0,9,10,0,0,13,0,5,2] [] Required := by
  refine priced 10004 [(233,p 0x42839a861396a1ab49931072a498a1cc40e61873083982),(25,p 0x42839a861396a1ab4992d072a498a1cc40e61873083982),(56,p 0x42839a861396a1ab4972d072a498a1cc40e61873083982),(26,p 0x42839a861396a18b4972d072a498a1cc40e61873083982),(213,p 0x42839a85b316a16b495290726418a),(227,p 0x42839a75b316a16b495250722398a),(88,p 0x42839a6db316a16b495250722398a),(126,p 0x42839a6d9316a16b495250722398a),(163,p 0x10738cb25ad444841c398c),(51,p 0x10738cae5ad444841c398c),(50,p 0x41ce325ad644841c398c)] ?_
  decide +kernel

theorem step123546 : Forces 17 181 17 [1,3,8,0,14,15,6,0,9,10,0,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step123547 : Forces 17 181 17 [1,3,8,16,14,15,6,0,9,10,0,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab50c5a4c96838a4184a0a),(4,p 0x2141cd4309ab50c5a4b96838a418420a),(12,p 0x2141cd42e9ab50c5a4b948389418420a),(8,p 0x10a0e69b64c5a85ad254941c420c),(4,p 0x839c6592d6a22420e),(2,p 0x839c64b5ac4210)] ?_
  decide +kernel

theorem step123548 : Forces 17 181 17 [1,3,8,0,14,15,6,16,9,10,0,0,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step123549 : Forces 17 181 17 [1,3,8,0,14,15,6,0,9,10,16,0,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step123550 : Forces 17 181 17 [1,3,8,0,14,15,6,0,9,10,0,16,13,0,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step123551 : Forces 17 181 17 [1,3,8,0,14,15,6,0,9,10,0,0,13,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98191 : Forces 17 181 16 [1,3,8,0,14,15,6,0,9,10,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step123546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123548⟩, True.intro⟩, True.intro⟩, step123549⟩, step123550⟩, True.intro⟩, step123551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98192 : Forces 17 181 16 [1,3,8,0,14,0,6,15,9,10,0,0,13,0,5,2] [] Required := by
  refine priced 5000 [(35,p 0x42839a85d356a1ab48c5a062ce5ca31488e41872083902),(106,p 0x2141cd36d98b50c5a45ad04c831478a41852082902),(669,p 0x10a0e69b64c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step98193 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,10,15,0,13,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141cd3a6b16318a2a520e44731458a41852082902),(769,p 0x2141cd366316318a2a4a0e44731458841842082102),(2308,p 0xc630318c)] ?_
  decide +kernel

theorem step98194 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,10,0,15,13,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x42839a41cc4272d43569325a0e54931478e41872083902),(574,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(246,p 0x42839a41cc3662d431692a520e4c731468a41852082902),(491,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step98195 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,10,0,0,13,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step78609 : Forces 17 181 15 [1,3,8,0,14,0,6,0,9,10,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step98189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98190⟩, True.intro⟩, step98191⟩, True.intro⟩, step98192⟩, True.intro⟩, True.intro⟩, step98193⟩, step98194⟩, True.intro⟩, step98195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98196 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,10,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e29062678c41862083102),(4,p 0x8507350c26ad431692e5a0e29062278c41862083102),(12,p 0x8507350ba6ad431692e520e25062278c41852082902),(8,p 0x850734db262d42d692a4a0e21061e58841842082102),(4,p 0x41ce32c96b51121071a2108),(2,p 0x41ce325ad62108162108)] ?_
  decide +kernel

theorem step98197 : Forces 17 181 16 [1,3,8,15,0,14,6,0,9,10,0,0,13,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x42839a85d356a1ab4972d071483111ca40e51872883942),(1000,p 0x850734db262d42d692a4a0e21061e2948),(667,p 0x739c64b5ac294a)] ?_
  decide +kernel

theorem step98198 : Forces 17 181 16 [1,3,8,0,15,14,6,0,9,10,0,0,13,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x42839a861356a1ab4972d0714830941478e41872083902),(454,p 0x2141cd36c98b50b5a4a92838841858841842082102),(455,p 0xf738c96b5884202108),(909,p 0x739c64b5ac4210)] ?_
  decide +kernel

theorem step98199 : Forces 17 181 16 [1,3,8,0,0,14,6,15,9,10,0,0,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e6a16cd5a85ad22d682268a41852082902)] ?_
  decide +kernel

theorem step98200 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,10,15,0,13,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x42839a85062c73143589325a0e29062678e41872083902),(937,p 0x2141cd366316318a2a4a0e21061e58841842082102),(312,p 0x739c318c162108),(625,p 0xc630294a)] ?_
  decide +kernel

theorem step123552 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,10,0,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step123553 : Forces 17 181 17 [1,3,8,16,0,14,6,0,9,10,0,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step152145 : Forces 17 181 18 [1,3,8,0,16,14,6,0,9,10,0,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e621356a18b4992d0714830941478c41862083102),(4,p 0x2141cd20e621356a18b4972d0714830841478c41862083102),(12,p 0x2141cd20e61d356a18b497290712830841478c41852082902),(8,p 0x850734c98b50b5a4a92838841858841842082102),(4,p 0x41ce325ad444841c2108),(2,p 0x41ce16b5884202108)] ?_
  decide +kernel

theorem step152146 : Forces 17 181 18 [1,3,8,17,16,14,6,0,9,10,0,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step152147 : Forces 17 181 18 [1,3,8,0,16,14,6,17,9,10,0,15,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step152148 : Forces 17 181 18 [1,3,8,0,16,14,6,0,9,10,17,15,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step152149 : Forces 17 181 18 [1,3,8,0,16,14,6,0,9,10,0,15,13,17,5,2] [] Required := by
  refine collision 4 6 12 14 30 ?_
  decide +kernel

theorem step123554 : Forces 17 181 17 [1,3,8,0,16,14,6,0,9,10,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step152145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152147⟩, True.intro⟩, True.intro⟩, step152148⟩, True.intro⟩, True.intro⟩, step152149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123555 : Forces 17 181 17 [1,3,8,0,0,14,6,16,9,10,0,15,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x85073483986cd5a862d22d682268a41852082902)] ?_
  decide +kernel

theorem step152150 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,10,16,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step152151 : Forces 17 181 18 [1,3,8,17,0,14,6,0,9,10,16,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step152152 : Forces 17 181 18 [1,3,8,0,17,14,6,0,9,10,16,15,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 31 ?_
  decide +kernel

theorem step152153 : Forces 17 181 18 [1,3,8,0,0,14,6,17,9,10,16,15,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step152154 : Forces 17 181 18 [1,3,8,0,0,14,6,0,9,10,16,15,13,17,5,2] [] Required := by
  refine collision 8 11 12 15 35 ?_
  decide +kernel

theorem step123556 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,10,16,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step152150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152151⟩, step152152⟩, True.intro⟩, True.intro⟩, step152153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123557 : Forces 17 181 17 [1,3,8,0,0,14,6,0,9,10,0,15,13,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step98201 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,10,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step123552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123553⟩, step123554⟩, True.intro⟩, True.intro⟩, step123555⟩, True.intro⟩, True.intro⟩, step123556⟩, True.intro⟩, True.intro⟩, step123557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98202 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,10,0,0,13,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78610 : Forces 17 181 15 [1,3,8,0,0,14,6,0,9,10,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step98196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98197⟩, step98198⟩, True.intro⟩, True.intro⟩, step98199⟩, True.intro⟩, True.intro⟩, step98200⟩, step98201⟩, True.intro⟩, step98202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78611 : Forces 17 181 15 [1,3,8,0,0,0,6,14,9,10,0,0,13,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x8507350c26ad4316918b40b59caa678c41862083102),(1,p 0x42839a85d356a18b48b5a09a278c41852082902),(2,p 0x2141cd36c98b50b5a489e58841842082102)] ?_
  decide +kernel

theorem step78612 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,10,14,0,13,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42839a6cd62c631454941c89e58a41842082102),(1666,p 0x318c1a294a)] ?_
  decide +kernel

theorem step78613 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,10,0,14,13,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a862d25ca41c9a268a41852082902),(555,p 0x85073483986cd5a862d254a41c99e68a41852082902),(556,p 0x1a294a)] ?_
  decide +kernel

theorem step78614 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,10,0,0,13,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step61855 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,10,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step78607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78608⟩, step78609⟩, step78610⟩, True.intro⟩, step78611⟩, True.intro⟩, True.intro⟩, step78612⟩, step78613⟩, True.intro⟩, step78614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61856 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,10,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884206962108)] ?_
  decide +kernel

theorem step61857 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,0,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b36629264b41caa678c41862083102),(4,p 0x21861418b3662925cb41caa278c41862083102),(12,p 0x21861398b3662925ca41c9a278c41852082902),(8,p 0x2185b318b325a9254941c89e58841842082102),(4,p 0x216d9318b2e529244841c79a2108),(2,p 0x85b318c14a5084206962108)] ?_
  decide +kernel

theorem step61858 : Forces 17 181 14 [1,3,8,13,0,0,6,0,9,0,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(117,p 0x10c30a0c59b3549325a0e55320a40e51872883942),(877,p 0x10c2d9ac5992d492a4a0e4cf18a40a51852882942),(176,p 0x85d6cc62cb94a49325071e294a),(526,p 0x85d6cc62cb94a49121071e294a),(175,p 0x85b6cc62cb94a49121071e294a)] ?_
  decide +kernel

end Pure17L181
