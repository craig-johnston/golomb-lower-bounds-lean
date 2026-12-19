import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81913 : Forces 17 181 15 [1,3,8,0,10,0,9,13,0,6,0,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a05a4e54931478c41862083102),(4,p 0x10c30c26ad464b4a05a4e54831478c41862083102),(12,p 0x10c30ba6ad464b4a0524e4c831478c41852082902),(8,p 0x10c2db262d45ca4a04a4e44731458841842082102),(4,p 0x216d964b5a852523c63142108),(2,p 0x216d92d6b1294863182108)] ?_
  decide +kernel

theorem step81914 : Forces 17 181 15 [1,3,8,14,10,0,9,13,0,6,0,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step81915 : Forces 17 181 15 [1,3,8,0,10,14,9,13,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x86185d356a325a502d2714930949478c41862083102),(185,p 0x430c2d9ab5172d2814938949878c41862083102),(370,p 0x42db2b96b50a4a42108),(370,p 0x75b64b5ac4a52),(1297,p 0x3adb25ad6)] ?_
  decide +kernel

theorem step81916 : Forces 17 181 15 [1,3,8,0,10,0,9,13,14,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2185b64c5a85ad244731458a41842082102),(1666,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step102319 : Forces 17 181 16 [1,3,8,0,10,0,9,13,0,6,14,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e54931478c41862083102),(4,p 0x86185062c6b1464b4a05a4e54831478c41862083102),(12,p 0x86184e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x8616cc62c63145ca4a04a4e44731458841842082102),(4,p 0x85b64c62c52523c63142108),(2,p 0x85b318c1294863182108)] ?_
  decide +kernel

theorem step102320 : Forces 17 181 16 [1,3,8,15,10,0,9,13,0,6,14,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a3262502d272a498a1cc40c61863083182),(4,p 0x430c28316358a325a502d272a418a1cc40c61863083182),(12,p 0x10c309cc58d628c96940a49c99062873103186),(8,p 0x430b66316318a2e5250252722398a),(4,p 0x42db2631629291e318a),(2,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step102321 : Forces 17 181 16 [1,3,8,0,10,15,9,13,0,6,14,0,0,0,5,2] [] Required := by
  refine priced 137 [(6,p 0x430c28316418a366250312716930a49489041872083902),(2,p 0x10c2e9ac58c628b96940a49c68a41852082902),(2,p 0x42d98c60a4a42108),(9,p 0x42d98c6094a42108)] ?_
  decide +kernel

theorem step102322 : Forces 17 181 16 [1,3,8,0,10,0,9,13,15,6,14,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x10c2e9ac58d62863124c831468a41852082902),(526,p 0x42d98c6063182108),(1053,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step129285 : Forces 17 181 17 [1,3,8,0,10,0,9,13,0,6,14,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step129286 : Forces 17 181 17 [1,3,8,16,10,0,9,13,0,6,14,15,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d272a498a1cc40c61863083182),(4,p 0x218506b0835635aa325a502d272a418a1cc40c61863083182),(12,p 0x86141ac1cd58d6a8c96940a49c99062873103186),(8,p 0x86135ac2e5250252722398a),(4,p 0x426b5a29291e318a),(2,p 0x109ad6894a4318c)] ?_
  decide +kernel

theorem step129287 : Forces 17 181 17 [1,3,8,0,10,16,9,13,0,6,14,15,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step129288 : Forces 17 181 17 [1,3,8,0,10,0,9,13,16,6,14,15,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step129289 : Forces 17 181 17 [1,3,8,0,10,0,9,13,0,6,14,15,16,0,5,2] [] Required := by
  refine priced 9996 [(112,p 0x2141cd20e61072c83946cc4a0624e5ca31488e41872083902),(562,p 0x850734839864b4a0524e4c831468a41852082902),(337,p 0x85073473985ca4a0524e44831468a41852082902),(899,p 0xe738318c)] ?_
  decide +kernel

theorem step156040 : Forces 17 181 18 [1,3,8,0,10,0,9,13,0,6,14,15,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x10a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x426b585ca4a04a4e44731458841842082102),(4,p 0xd6b452523c63142108),(2,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step156041 : Forces 17 181 18 [1,3,8,17,10,0,9,13,0,6,14,15,0,16,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step172194 : Forces 17 181 19 [1,3,8,0,10,17,9,13,0,6,14,15,0,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172195 : Forces 17 181 19 [1,3,8,18,10,17,9,13,0,6,14,15,0,16,5,2] [] Required := by
  refine collision 1 4 10 12 29 ?_
  decide +kernel

theorem step172196 : Forces 17 181 19 [1,3,8,0,10,17,9,13,18,6,14,15,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b42108)] ?_
  decide +kernel

theorem step172197 : Forces 17 181 19 [1,3,8,0,10,17,9,13,0,6,14,15,18,16,5,2] [] Required := by
  refine collision 5 8 12 15 39 ?_
  decide +kernel

theorem step156042 : Forces 17 181 18 [1,3,8,0,10,17,9,13,0,6,14,15,0,16,5,2] [] Required := by
  refine splitGap ?_ step172194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156043 : Forces 17 181 18 [1,3,8,0,10,0,9,13,17,6,14,15,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step156044 : Forces 17 181 18 [1,3,8,0,10,0,9,13,0,6,14,15,17,16,5,2] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step129290 : Forces 17 181 17 [1,3,8,0,10,0,9,13,0,6,14,15,0,16,5,2] [] Required := by
  refine splitGap ?_ step156040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156041⟩, True.intro⟩, step156042⟩, True.intro⟩, True.intro⟩, step156043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102323 : Forces 17 181 16 [1,3,8,0,10,0,9,13,0,6,14,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step129285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129286⟩, True.intro⟩, step129287⟩, True.intro⟩, True.intro⟩, step129288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129289⟩, step129290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102324 : Forces 17 181 16 [1,3,8,0,10,0,9,13,0,6,14,0,15,0,5,2] [] Required := by
  refine priced 10003 [(70,p 0x42839a85062c83146cc4a0624e5ca31488e41872083902),(350,p 0x42839a84d62c6b1464b4a0524e4c831468a41852082902),(629,p 0x42839a74d62c63145ca4a0524e44831468a41852082902),(839,p 0x39ce18c6094a4318c),(560,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step102325 : Forces 17 181 16 [1,3,8,0,10,0,9,13,0,6,14,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step81917 : Forces 17 181 15 [1,3,8,0,10,0,9,13,0,6,14,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step102319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102320⟩, True.intro⟩, step102321⟩, True.intro⟩, True.intro⟩, step102322⟩, True.intro⟩, True.intro⟩, step102323⟩, step102324⟩, step102325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102326 : Forces 17 181 16 [1,3,8,0,10,0,9,13,0,6,0,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step102327 : Forces 17 181 16 [1,3,8,15,10,0,9,13,0,6,0,14,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d272a498a1cc40c61863083182),(4,p 0x430a0d621356a325a502d272a418a1cc40c61863083182),(12,p 0x10c2835874d5a8c96940a49c99062873103186),(8,p 0x4309ad619316a2e5250252722398a),(4,p 0x2135ad325ad429291e318a),(2,p 0x2135ad16b5894a4318c)] ?_
  decide +kernel

theorem step102328 : Forces 17 181 16 [1,3,8,0,10,15,9,13,0,6,0,14,0,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x430a0d621416a366250312716930a49489041872083902),(727,p 0x10c273586cc5a8b94940a49c68a41852082902),(182,p 0x84d6b4b96b50a4a42108),(1273,p 0xe9ad68b5ac4a52),(363,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step102329 : Forces 17 181 16 [1,3,8,0,10,0,9,13,15,6,0,14,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step129291 : Forces 17 181 17 [1,3,8,0,10,0,9,13,0,6,15,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step129292 : Forces 17 181 17 [1,3,8,16,10,0,9,13,0,6,15,14,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d272a498a1cc40c61863083182),(4,p 0x218506b0835635aa325a502d272a418a1cc40c61863083182),(12,p 0x86141ac1cd58d6a8c96940a49c99062873103186),(8,p 0x86135ac2e5250252722398a),(4,p 0x426b5a29291e318a),(2,p 0x109ad6894a4318c)] ?_
  decide +kernel

theorem step129293 : Forces 17 181 17 [1,3,8,0,10,16,9,13,0,6,15,14,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step129294 : Forces 17 181 17 [1,3,8,0,10,0,9,13,16,6,15,14,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step129295 : Forces 17 181 17 [1,3,8,0,10,0,9,13,0,6,15,14,16,0,5,2] [] Required := by
  refine priced 9996 [(112,p 0x2141cd20e61072c83946cc4a0624e5ca31488e41872083902),(562,p 0x850734839864b4a0524e4c831468a41852082902),(337,p 0x85073473985ca4a0524e44831468a41852082902),(899,p 0xe738318c)] ?_
  decide +kernel

theorem step129296 : Forces 17 181 17 [1,3,8,0,10,0,9,13,0,6,15,14,0,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step102330 : Forces 17 181 16 [1,3,8,0,10,0,9,13,0,6,15,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step129291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129292⟩, True.intro⟩, step129293⟩, True.intro⟩, True.intro⟩, step129294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129295⟩, step129296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102331 : Forces 17 181 16 [1,3,8,0,10,0,9,13,0,6,0,14,15,0,5,2] [] Required := by
  refine priced 10001 [(206,p 0x42839a41cc4282d46cc4a05a4e54a31488e41872083902),(413,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(309,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(412,p 0x39ce16b5894a4318c)] ?_
  decide +kernel

theorem step102332 : Forces 17 181 16 [1,3,8,0,10,0,9,13,0,6,0,14,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step81918 : Forces 17 181 15 [1,3,8,0,10,0,9,13,0,6,0,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step102326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102327⟩, True.intro⟩, step102328⟩, True.intro⟩, True.intro⟩, step102329⟩, True.intro⟩, step102330⟩, True.intro⟩, step102331⟩, step102332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81919 : Forces 17 181 15 [1,3,8,0,10,0,9,13,0,6,0,0,14,0,5,2] [] Required := by
  refine priced 10001 [(167,p 0x8507350b66ad464b4a0524e4c831478c41862083102),(166,p 0x8507350b66ad464b4a0524e4c831468c41852082902),(167,p 0x8507350b66ad45cb4a0524e44831468c41852082902),(167,p 0x8507350b66ad45cb4a0524e44831468a41852082902),(333,p 0x850734eb662d45ca4a0524e44831468a41852082902),(1667,p 0xe738c96b5894a4318c)] ?_
  decide +kernel

theorem step81920 : Forces 17 181 15 [1,3,8,0,10,0,9,13,0,6,0,0,0,14,5,2] [] Required := by
  refine priced 10002 [(247,p 0x430b66ad45ca4a0524e44831468a41852082902),(617,p 0x42eb662d45ca4a0524e44831468a41852082902),(371,p 0x42db262d45ca4a04a4e44731458841842082102),(370,p 0x6d95cb5a852523c63142108),(988,p 0xdb2b96b5094a4318c)] ?_
  decide +kernel

theorem step65590 : Forces 17 181 14 [1,3,8,0,10,0,9,13,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81914⟩, True.intro⟩, step81915⟩, True.intro⟩, True.intro⟩, step81916⟩, True.intro⟩, step81917⟩, step81918⟩, step81919⟩, step81920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65591 : Forces 17 181 14 [1,3,8,0,10,0,9,0,13,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(247,p 0x10c30b66ad431692e520e4c831478c41862083102),(741,p 0x10c2eb662d431692a520e44731468a41852082902),(123,p 0x216d95cb5a842103c63142108),(124,p 0x3adb2b96b508420318c),(2098,p 0xeb6c96b588420318c)] ?_
  decide +kernel

theorem step81921 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,13,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step81922 : Forces 17 181 15 [1,3,8,14,10,0,9,0,0,6,13,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b146592d072a498a1cc40c61863083182),(4,p 0x86185062c6b146572d072a418a1cc40c61863083182),(12,p 0x21861398b1ac5195ca41c99062873103186),(8,p 0x8616cc62c63145d5250722398a),(4,p 0x42db2631655121071e318a),(2,p 0x10b663184c8420318c)] ?_
  decide +kernel

theorem step81923 : Forces 17 181 15 [1,3,8,0,10,14,9,0,0,6,13,0,0,0,5,2] [] Required := by
  refine priced 9998 [(349,p 0x86185062c83146d9310716830a41488e41872083902),(232,p 0x86184e62c6b14657290710830841478e41862083102),(814,p 0x42d98c61544841c2108)] ?_
  decide +kernel

theorem step102333 : Forces 17 181 16 [1,3,8,0,10,0,9,14,0,6,13,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e54931478c41862083102),(4,p 0x86185062c6b1464b4a05a4e54831478c41862083102),(12,p 0x86184e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x8616cc62c63145ca4a04a4e44731458841842082102),(4,p 0x85b64c62c52523c63142108),(2,p 0x85b318c1294863182108)] ?_
  decide +kernel

theorem step102334 : Forces 17 181 16 [1,3,8,15,10,0,9,14,0,6,13,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step102335 : Forces 17 181 16 [1,3,8,0,10,15,9,14,0,6,13,0,0,0,5,2] [] Required := by
  refine priced 137 [(6,p 0x430c28316418a366250312716930a49489041872083902),(2,p 0x10c2e9ac58c628b96940a49c68a41852082902),(2,p 0x42d98c60a4a42108),(9,p 0x42d98c6094a42108)] ?_
  decide +kernel

theorem step102336 : Forces 17 181 16 [1,3,8,0,10,0,9,14,15,6,13,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x10c2e9ac58d62863124c831468a41852082902),(526,p 0x42d98c6063182108),(1053,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step129297 : Forces 17 181 17 [1,3,8,0,10,0,9,14,0,6,13,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step129298 : Forces 17 181 17 [1,3,8,16,10,0,9,14,0,6,13,15,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step129299 : Forces 17 181 17 [1,3,8,0,10,16,9,14,0,6,13,15,0,0,5,2] [] Required := by
  refine priced 10003 [(500,p 0x218506b0835641aa366250312716930a49488e41872083902),(167,p 0x4309cd60d6acb94940949c68a41852082902)] ?_
  decide +kernel

theorem step129300 : Forces 17 181 17 [1,3,8,0,10,0,9,14,16,6,13,15,0,0,5,2] [] Required := by
  refine priced 9999 [(310,p 0x86141ac20d5906a86b525ca31488e41872083902),(465,p 0x4309ed60d6ac6b5444831468a41852082902),(543,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step129301 : Forces 17 181 17 [1,3,8,0,10,0,9,14,0,6,13,15,16,0,5,2] [] Required := by
  refine priced 9996 [(112,p 0x2141cd20e61072c83946cc4a0624e5ca31488e41872083902),(562,p 0x850734839864b4a0524e4c831468a41852082902),(337,p 0x85073473985ca4a0524e44831468a41852082902),(899,p 0xe738318c)] ?_
  decide +kernel

theorem step129302 : Forces 17 181 17 [1,3,8,0,10,0,9,14,0,6,13,15,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102337 : Forces 17 181 16 [1,3,8,0,10,0,9,14,0,6,13,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step129297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129298⟩, True.intro⟩, step129299⟩, True.intro⟩, True.intro⟩, step129300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129301⟩, step129302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102338 : Forces 17 181 16 [1,3,8,0,10,0,9,14,0,6,13,0,15,0,5,2] [] Required := by
  refine priced 10002 [(141,p 0x42839a85062c83146cc4a05a4e54a31488e41872083902),(211,p 0x42839a84d62c6b1464b4a0524e44831468a41852082902),(634,p 0x42839a74d62c63145ca4a0524e44831468a41852082902),(1408,p 0x39ce18c6094a4318c),(141,p 0xe7386318)] ?_
  decide +kernel

theorem step102339 : Forces 17 181 16 [1,3,8,0,10,0,9,14,0,6,13,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step81924 : Forces 17 181 15 [1,3,8,0,10,0,9,14,0,6,13,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step102333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102334⟩, True.intro⟩, step102335⟩, True.intro⟩, True.intro⟩, step102336⟩, True.intro⟩, True.intro⟩, step102337⟩, step102338⟩, step102339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81925 : Forces 17 181 15 [1,3,8,0,10,0,9,0,14,6,13,0,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x86184d62c6b1431892e520e4c831478c41862083102),(416,p 0x86174d62c6b1431892e520e44731468a41852082902),(834,p 0x7db318c1084063182108),(1666,p 0x3ad98c608420318c)] ?_
  decide +kernel

theorem step102340 : Forces 17 181 16 [1,3,8,0,10,0,9,0,0,6,13,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step102341 : Forces 17 181 16 [1,3,8,15,10,0,9,0,0,6,13,14,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step102342 : Forces 17 181 16 [1,3,8,0,10,15,9,0,0,6,13,14,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x430a0d6106ac83546d9310716830a41488e41872083902),(253,p 0x430a0d6106ac83546d92d0714830941478e41872083902),(126,p 0x430a0d60e6ac6b54657290710830841478c41862083102),(538,p 0x109ad69544841c2108)] ?_
  decide +kernel

theorem step102343 : Forces 17 181 16 [1,3,8,0,10,0,9,15,0,6,13,14,0,0,5,2] [] Required := by
  refine priced 10001 [(189,p 0x430a0d6106ac83546cc4a0624e54a31488e41872083902),(754,p 0x4309ed60d6ac6b5464b4a0524e44831468a41852082902),(1132,p 0xe738318c)] ?_
  decide +kernel

theorem step102344 : Forces 17 181 16 [1,3,8,0,10,0,9,0,15,6,13,14,0,0,5,2] [] Required := by
  refine priced 9997 [(318,p 0x430a0d6106ac835435a932620e54a31488e41872083902),(128,p 0x218506b06b5635aa2e520e44831468a41852082902),(382,p 0x10c2735835ab2a520e44731468a41852082902),(637,p 0xf9ad688420318c),(127,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step102345 : Forces 17 181 16 [1,3,8,0,10,0,9,0,0,6,13,14,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730cae520e44831468a41852082902)] ?_
  decide +kernel

theorem step102346 : Forces 17 181 16 [1,3,8,0,10,0,9,0,0,6,13,14,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step81926 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,13,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step102340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102341⟩, True.intro⟩, step102342⟩, True.intro⟩, step102343⟩, step102344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102345⟩, step102346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81927 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,13,0,14,0,5,2] [] Required := by
  refine priced 9997 [(190,p 0x8507350a0c590628db25a0e54a31488e41872083902),(191,p 0x85073509ac58d628cae520e44831478c41852082902),(571,p 0x850734d9ac58c628baa4a0e44731458a41852082902),(96,p 0x20e70c63099084063182108),(1714,p 0xe73863184c8420318c)] ?_
  decide +kernel

theorem step81928 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,13,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step65592 : Forces 17 181 14 [1,3,8,0,10,0,9,0,0,6,13,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81922⟩, True.intro⟩, step81923⟩, True.intro⟩, step81924⟩, step81925⟩, True.intro⟩, True.intro⟩, step81926⟩, step81927⟩, step81928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81929 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e54931478c41862083102),(4,p 0x10c2835884d5a8cae5a0e54831478c41862083102),(12,p 0x10c2835874d5a8cae520e4c831478c41852082902),(8,p 0x10c26b5864c5a8baa4a0e44731458841842082102),(4,p 0x426b5a64b5a8aa2420e3c63142108),(2,p 0x109ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step81930 : Forces 17 181 15 [1,3,8,14,10,0,9,0,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x86141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x218506b0e9ab5195ca41c99062873103186),(8,p 0x86135ac3262d45d5250722398a),(4,p 0x2135ad325ad455121071e318a),(2,p 0x84d6b45ad64c8420318c)] ?_
  decide +kernel

theorem step81931 : Forces 17 181 15 [1,3,8,0,10,14,9,0,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 9998 [(139,p 0x86141ac4282d46d92d0714830a41488e41872083902),(139,p 0x86141ac3a6ad4657290714830841478c41862083102),(278,p 0x86141ac3a6ad4657290712830841478c41862083102),(138,p 0x86141ac366ad4657290712830841478c41862083102),(417,p 0x84d6b4b96b51544841c2108),(1250,p 0x3a6b5a2d6b264210)] ?_
  decide +kernel

theorem step102347 : Forces 17 181 16 [1,3,8,0,10,0,9,14,0,6,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step102348 : Forces 17 181 16 [1,3,8,15,10,0,9,14,0,6,0,13,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step129303 : Forces 17 181 17 [1,3,8,0,10,15,9,14,0,6,0,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129304 : Forces 17 181 17 [1,3,8,16,10,15,9,14,0,6,0,13,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 38 ?_
  decide +kernel

theorem step129305 : Forces 17 181 17 [1,3,8,0,10,15,9,14,16,6,0,13,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x86141ac3a6ad4316916b40b59c78c41862083102),(1539,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step129306 : Forces 17 181 17 [1,3,8,0,10,15,9,14,0,6,16,13,0,0,5,2] [] Required := by
  refine priced 10003 [(500,p 0x218506b0835641aa366250312716930a49488e41872083902),(167,p 0x4309cd60d6acb94940949c68a41852082902)] ?_
  decide +kernel

theorem step129307 : Forces 17 181 17 [1,3,8,0,10,15,9,14,0,6,0,13,16,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730d9ab5192d2814938949878c41862083102),(2308,p 0x1ce70b5ac4a52),(769,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129308 : Forces 17 181 17 [1,3,8,0,10,15,9,14,0,6,0,13,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102349 : Forces 17 181 16 [1,3,8,0,10,15,9,14,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step129303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129305⟩, True.intro⟩, step129306⟩, True.intro⟩, step129307⟩, step129308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102350 : Forces 17 181 16 [1,3,8,0,10,0,9,14,15,6,0,13,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step129309 : Forces 17 181 17 [1,3,8,0,10,0,9,14,0,6,15,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step129310 : Forces 17 181 17 [1,3,8,16,10,0,9,14,0,6,15,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step129311 : Forces 17 181 17 [1,3,8,0,10,16,9,14,0,6,15,13,0,0,5,2] [] Required := by
  refine priced 10003 [(500,p 0x218506b0835641aa366250312716930a49488e41872083902),(167,p 0x4309cd60d6acb94940949c68a41852082902)] ?_
  decide +kernel

theorem step129312 : Forces 17 181 17 [1,3,8,0,10,0,9,14,16,6,15,13,0,0,5,2] [] Required := by
  refine priced 9999 [(310,p 0x86141ac20d5906a86b525ca31488e41872083902),(465,p 0x4309ed60d6ac6b5444831468a41852082902),(543,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step129313 : Forces 17 181 17 [1,3,8,0,10,0,9,14,0,6,15,13,16,0,5,2] [] Required := by
  refine priced 9996 [(112,p 0x2141cd20e61072c83946cc4a0624e5ca31488e41872083902),(562,p 0x850734839864b4a0524e4c831468a41852082902),(337,p 0x85073473985ca4a0524e44831468a41852082902),(899,p 0xe738318c)] ?_
  decide +kernel

theorem step129314 : Forces 17 181 17 [1,3,8,0,10,0,9,14,0,6,15,13,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102351 : Forces 17 181 16 [1,3,8,0,10,0,9,14,0,6,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step129309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129310⟩, True.intro⟩, step129311⟩, True.intro⟩, True.intro⟩, step129312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129313⟩, step129314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102352 : Forces 17 181 16 [1,3,8,0,10,0,9,14,0,6,0,13,15,0,5,2] [] Required := by
  refine priced 10001 [(206,p 0x42839a41cc4282d46cc4a05a4e54a31488e41872083902),(413,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(309,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(412,p 0x39ce16b5894a4318c)] ?_
  decide +kernel

theorem step129315 : Forces 17 181 17 [1,3,8,0,10,0,9,14,0,6,0,13,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x2141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x2141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x2135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x6b5a64b5a852523c63142108),(2,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step129316 : Forces 17 181 17 [1,3,8,16,10,0,9,14,0,6,0,13,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d272a498a1cc40c61863083182),(4,p 0x10a0d621356a325a502d272a418a1cc40c61863083182),(12,p 0x42835874d5a8c96940a49c99062873103186),(8,p 0x109ad619316a2e5250252722398a),(4,p 0x35ad325ad429291e318a),(2,p 0x35ad16b5894a4318c)] ?_
  decide +kernel

theorem step156045 : Forces 17 181 18 [1,3,8,0,10,16,9,14,0,6,0,13,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156046 : Forces 17 181 18 [1,3,8,17,10,16,9,14,0,6,0,13,0,15,5,2] [] Required := by
  refine collision 0 5 5 8 39 ?_
  decide +kernel

theorem step156047 : Forces 17 181 18 [1,3,8,0,10,16,9,14,17,6,0,13,0,15,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step156048 : Forces 17 181 18 [1,3,8,0,10,16,9,14,0,6,17,13,0,15,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step156049 : Forces 17 181 18 [1,3,8,0,10,16,9,14,0,6,0,13,17,15,5,2] [] Required := by
  refine collision 5 8 12 16 39 ?_
  decide +kernel

theorem step129317 : Forces 17 181 17 [1,3,8,0,10,16,9,14,0,6,0,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step156045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156047⟩, True.intro⟩, step156048⟩, True.intro⟩, step156049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129318 : Forces 17 181 17 [1,3,8,0,10,0,9,14,16,6,0,13,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step129319 : Forces 17 181 17 [1,3,8,0,10,0,9,14,0,6,16,13,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step129320 : Forces 17 181 17 [1,3,8,0,10,0,9,14,0,6,0,13,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464b4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step102353 : Forces 17 181 16 [1,3,8,0,10,0,9,14,0,6,0,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step129315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129316⟩, True.intro⟩, step129317⟩, True.intro⟩, True.intro⟩, step129318⟩, True.intro⟩, step129319⟩, True.intro⟩, step129320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81932 : Forces 17 181 15 [1,3,8,0,10,0,9,14,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step102347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102348⟩, True.intro⟩, step102349⟩, True.intro⟩, True.intro⟩, step102350⟩, True.intro⟩, step102351⟩, True.intro⟩, step102352⟩, step102353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102354 : Forces 17 181 16 [1,3,8,0,10,0,9,0,14,6,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step102355 : Forces 17 181 16 [1,3,8,15,10,0,9,0,14,6,0,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d072a498a1cc40c61863083182),(4,p 0x430a0d621356a18b4972d072a418a1cc40c61863083182),(12,p 0x10c2835874d5a862d25ca41c99062873103186),(8,p 0x4309ad619316a16b495250722398a),(4,p 0x84d6b4c96b51121071e318a),(2,p 0x2135ad16b588420318c)] ?_
  decide +kernel

theorem step102356 : Forces 17 181 16 [1,3,8,0,10,15,9,0,14,6,0,13,0,0,5,2] [] Required := by
  refine priced 10000 [(141,p 0x430a0d621396a1ab4992d0714830a41478e41872083902),(563,p 0x430a0d61b356a18b497290712830841478c41862083102),(423,p 0x84d6b4b96b5084202108),(1831,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step102357 : Forces 17 181 16 [1,3,8,0,10,0,9,15,14,6,0,13,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102358 : Forces 17 181 16 [1,3,8,0,10,0,9,0,14,6,15,13,0,0,5,2] [] Required := by
  refine priced 9997 [(318,p 0x430a0d6106ac835435a932620e54a31488e41872083902),(128,p 0x218506b06b5635aa2e520e44831468a41852082902),(382,p 0x10c2735835ab2a520e44731468a41852082902),(637,p 0xf9ad688420318c),(127,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step102359 : Forces 17 181 16 [1,3,8,0,10,0,9,0,14,6,0,13,15,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x42839a41cc4282d43569325a0e54a31478e41872083902),(619,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(309,p 0x42839a41cc366ad431692a520e44731468a41852082902),(103,p 0x39ce16b588420318c)] ?_
  decide +kernel

theorem step102360 : Forces 17 181 16 [1,3,8,0,10,0,9,0,14,6,0,13,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step81933 : Forces 17 181 15 [1,3,8,0,10,0,9,0,14,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step102354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102355⟩, True.intro⟩, step102356⟩, True.intro⟩, step102357⟩, True.intro⟩, True.intro⟩, step102358⟩, True.intro⟩, step102359⟩, step102360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102361 : Forces 17 181 16 [1,3,8,0,10,0,9,0,0,6,14,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step102362 : Forces 17 181 16 [1,3,8,15,10,0,9,0,0,6,14,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step102363 : Forces 17 181 16 [1,3,8,0,10,15,9,0,0,6,14,13,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x430a0d6106ac83546d9310716830a41488e41872083902),(253,p 0x430a0d6106ac83546d92d0714830941478e41872083902),(126,p 0x430a0d60e6ac6b54657290710830841478c41862083102),(538,p 0x109ad69544841c2108)] ?_
  decide +kernel

theorem step102364 : Forces 17 181 16 [1,3,8,0,10,0,9,15,0,6,14,13,0,0,5,2] [] Required := by
  refine priced 10001 [(189,p 0x430a0d6106ac83546cc4a0624e54a31488e41872083902),(754,p 0x4309ed60d6ac6b5464b4a0524e44831468a41852082902),(1132,p 0xe738318c)] ?_
  decide +kernel

theorem step102365 : Forces 17 181 16 [1,3,8,0,10,0,9,0,15,6,14,13,0,0,5,2] [] Required := by
  refine priced 9997 [(318,p 0x430a0d6106ac835435a932620e54a31488e41872083902),(128,p 0x218506b06b5635aa2e520e44831468a41852082902),(382,p 0x10c2735835ab2a520e44731468a41852082902),(637,p 0xf9ad688420318c),(127,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step102366 : Forces 17 181 16 [1,3,8,0,10,0,9,0,0,6,14,13,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730cae520e44831468a41852082902)] ?_
  decide +kernel

theorem step102367 : Forces 17 181 16 [1,3,8,0,10,0,9,0,0,6,14,13,0,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step81934 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step102361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102362⟩, True.intro⟩, step102363⟩, True.intro⟩, step102364⟩, step102365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102366⟩, step102367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81935 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,0,13,14,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x85073483988505a8db25a0e54a31478e41872083902),(1,p 0x85073483986cd5a8cae520e4c831468a41852082902),(1,p 0x85073483986cd5a8baa520e44831468a41852082902),(1,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step81936 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,0,13,0,14,5,2] [] Required := by
  refine priced 10003 [(164,p 0x4283586cd5a8cae520e44831468a41852082902),(492,p 0x4283586cd5a8caa520e44831468a41852082902),(328,p 0x42735864c5a8baa4a0e44731458a41852082902),(1147,p 0x6b5a5cb5a8aa2420e3c63142108),(328,p 0x6b5a5cb5a899084063182108)] ?_
  decide +kernel

theorem step65593 : Forces 17 181 14 [1,3,8,0,10,0,9,0,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step81929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81930⟩, True.intro⟩, step81931⟩, True.intro⟩, step81932⟩, step81933⟩, True.intro⟩, step81934⟩, True.intro⟩, step81935⟩, step81936⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
