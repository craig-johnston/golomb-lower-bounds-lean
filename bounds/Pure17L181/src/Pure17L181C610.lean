import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81953 : Forces 17 181 15 [1,3,8,0,0,10,9,0,0,6,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step81954 : Forces 17 181 15 [1,3,8,14,0,10,9,0,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step81955 : Forces 17 181 15 [1,3,8,0,14,10,9,0,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 9998 [(139,p 0x86141ac4282d46d92d0714830a41488e41872083902),(139,p 0x86141ac3a6ad4657290714830841478c41862083102),(278,p 0x86141ac3a6ad4657290712830841478c41862083102),(138,p 0x86141ac366ad4657290712830841478c41862083102),(417,p 0x84d6b4b96b51544841c2108),(1250,p 0x3a6b5a2d6b264210)] ?_
  decide +kernel

theorem step102396 : Forces 17 181 16 [1,3,8,0,0,10,9,14,0,6,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102397 : Forces 17 181 16 [1,3,8,15,0,10,9,14,0,6,0,13,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step102398 : Forces 17 181 16 [1,3,8,0,15,10,9,14,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 9999 [(71,p 0x430a0d621416a366a50312716930a49489041872083902),(638,p 0x218506b0e9ab5192d2814938a49878c41862083102),(426,p 0x84d6b4b96b50a4a42108),(780,p 0xe9ad68b5ac4a52),(496,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step102399 : Forces 17 181 16 [1,3,8,0,0,10,9,14,15,6,0,13,0,0,5,2] [] Required := by
  refine priced 9998 [(115,p 0x430a0d6213d6a1ab48c5a062ce2d662a88e41872083902),(287,p 0x218506b0d9ab50c5a45ad02d672278c41862083102),(862,p 0x86135ac3262d42d691e58841842082102),(633,p 0xe9ad68b5ac294a)] ?_
  decide +kernel

theorem step102400 : Forces 17 181 16 [1,3,8,0,0,10,9,14,0,6,15,13,0,0,5,2] [] Required := by
  refine priced 10008 [(455,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(454,p 0x42e9ad61525281a48841842082102),(455,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step129357 : Forces 17 181 17 [1,3,8,0,0,10,9,14,0,6,0,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129358 : Forces 17 181 17 [1,3,8,16,0,10,9,14,0,6,0,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step156060 : Forces 17 181 18 [1,3,8,0,16,10,9,14,0,6,0,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e621356a3262502d2714930949478c41862083102),(4,p 0x10a0e69073109ab5192d2816938a49878c41862083102),(12,p 0x10a0e690730e9ab5192d2814938949878c41852082902),(8,p 0x42839a64c5a8b94940949c58841842082102),(4,p 0x10738c96b50a4a42108),(2,p 0x41ce16b5894a42108)] ?_
  decide +kernel

theorem step156061 : Forces 17 181 18 [1,3,8,17,16,10,9,14,0,6,0,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step156062 : Forces 17 181 18 [1,3,8,0,16,10,9,14,17,6,0,13,15,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step156063 : Forces 17 181 18 [1,3,8,0,16,10,9,14,0,6,17,13,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step172198 : Forces 17 181 19 [1,3,8,0,16,10,9,14,0,6,0,13,15,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x21356a3262502d2714930949478c41862083102),(4,p 0x109ab5192d2816938a49878c41862083102),(12,p 0xe9ab5192d2814938949878c41852082902),(8,p 0x64c5a8b94940949c58841842082102),(4,p 0xc96b50a4a42108),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step172199 : Forces 17 181 19 [1,3,8,18,16,10,9,14,0,6,0,13,15,17,5,2] [] Required := by
  refine collision 2 6 11 16 52 ?_
  decide +kernel

theorem step172200 : Forces 17 181 19 [1,3,8,0,16,10,9,14,18,6,0,13,15,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step172201 : Forces 17 181 19 [1,3,8,0,16,10,9,14,0,6,18,13,15,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step156064 : Forces 17 181 18 [1,3,8,0,16,10,9,14,0,6,0,13,15,17,5,2] [] Required := by
  refine splitGap ?_ step172198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172200⟩, True.intro⟩, step172201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129359 : Forces 17 181 17 [1,3,8,0,16,10,9,14,0,6,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step156060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156062⟩, True.intro⟩, step156063⟩, True.intro⟩, True.intro⟩, step156064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129360 : Forces 17 181 17 [1,3,8,0,0,10,9,14,16,6,0,13,15,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step156065 : Forces 17 181 18 [1,3,8,0,0,10,9,14,0,6,16,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156066 : Forces 17 181 18 [1,3,8,17,0,10,9,14,0,6,16,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step156067 : Forces 17 181 18 [1,3,8,0,17,10,9,14,0,6,16,13,15,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step156068 : Forces 17 181 18 [1,3,8,0,0,10,9,14,17,6,16,13,15,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step156069 : Forces 17 181 18 [1,3,8,0,0,10,9,14,0,6,16,13,15,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step129361 : Forces 17 181 17 [1,3,8,0,0,10,9,14,0,6,16,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step156065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156066⟩, step156067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129362 : Forces 17 181 17 [1,3,8,0,0,10,9,14,0,6,0,13,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102401 : Forces 17 181 16 [1,3,8,0,0,10,9,14,0,6,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step129357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129358⟩, step129359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129360⟩, True.intro⟩, step129361⟩, True.intro⟩, True.intro⟩, step129362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102402 : Forces 17 181 16 [1,3,8,0,0,10,9,14,0,6,0,13,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step81956 : Forces 17 181 15 [1,3,8,0,0,10,9,14,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step102396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102397⟩, step102398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102399⟩, True.intro⟩, step102400⟩, True.intro⟩, step102401⟩, step102402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102403 : Forces 17 181 16 [1,3,8,0,0,10,9,0,14,6,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step102404 : Forces 17 181 16 [1,3,8,15,0,10,9,0,14,6,0,13,0,0,5,2] [] Required := by
  refine priced 9996 [(444,p 0x430a0d61b356a18b4972d071483111ca40e51862883142),(889,p 0x85b35ac325ad44c841c314a),(889,p 0x2135ad325ad444841c314a),(222,p 0x2135ad16b588420294a)] ?_
  decide +kernel

theorem step102405 : Forces 17 181 16 [1,3,8,0,15,10,9,0,14,6,0,13,0,0,5,2] [] Required := by
  refine priced 10000 [(141,p 0x430a0d621396a1ab4992d0714830a41478e41872083902),(563,p 0x430a0d61b356a18b497290712830841478c41862083102),(423,p 0x84d6b4b96b5084202108),(1831,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step102406 : Forces 17 181 16 [1,3,8,0,0,10,9,15,14,6,0,13,0,0,5,2] [] Required := by
  refine priced 9998 [(115,p 0x430a0d6213d6a1ab48c5a062ce2d662a88e41872083902),(287,p 0x218506b0d9ab50c5a45ad02d672278c41862083102),(862,p 0x86135ac3262d42d691e58841842082102),(633,p 0xe9ad68b5ac294a)] ?_
  decide +kernel

theorem step102407 : Forces 17 181 16 [1,3,8,0,0,10,9,0,14,6,15,13,0,0,5,2] [] Required := by
  refine priced 10003 [(494,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(247,p 0x42d9ad61321071a48841842082102),(617,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step129363 : Forces 17 181 17 [1,3,8,0,0,10,9,0,14,6,0,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step129364 : Forces 17 181 17 [1,3,8,16,0,10,9,0,14,6,0,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step129365 : Forces 17 181 17 [1,3,8,0,16,10,9,0,14,6,0,13,15,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141cd20e61b356a18b497290714830841478c41862083102),(715,p 0x10738b96b5084202108),(1428,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step129366 : Forces 17 181 17 [1,3,8,0,0,10,9,16,14,6,0,13,15,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step129367 : Forces 17 181 17 [1,3,8,0,0,10,9,0,14,6,16,13,15,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108162108)] ?_
  decide +kernel

theorem step129368 : Forces 17 181 17 [1,3,8,0,0,10,9,0,14,6,0,13,15,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step102408 : Forces 17 181 16 [1,3,8,0,0,10,9,0,14,6,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step129363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129364⟩, step129365⟩, True.intro⟩, True.intro⟩, step129366⟩, True.intro⟩, True.intro⟩, step129367⟩, True.intro⟩, True.intro⟩, step129368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102409 : Forces 17 181 16 [1,3,8,0,0,10,9,0,14,6,0,13,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step81957 : Forces 17 181 15 [1,3,8,0,0,10,9,0,14,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step102403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102404⟩, step102405⟩, True.intro⟩, True.intro⟩, step102406⟩, True.intro⟩, True.intro⟩, step102407⟩, True.intro⟩, step102408⟩, step102409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81958 : Forces 17 181 15 [1,3,8,0,0,10,9,0,0,6,14,13,0,0,5,2] [] Required := by
  refine priced 10000 [(364,p 0x86141ac20d5906a8db2620e2d062a88e41872083902),(60,p 0x86141ac20d5906a8db25a0e2d062288e41872083902),(243,p 0x4309ad60d6acbaa420e21061e58841842082102),(242,p 0x2174d6b0aa2420e21061a48841842082102),(243,p 0xf9ad6952108162108),(363,p 0xf9ad6932108162108)] ?_
  decide +kernel

theorem step102410 : Forces 17 181 16 [1,3,8,0,0,10,9,0,0,6,0,13,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step102411 : Forces 17 181 16 [1,3,8,15,0,10,9,0,0,6,0,13,14,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step102412 : Forces 17 181 16 [1,3,8,0,15,10,9,0,0,6,0,13,14,0,5,2] [] Required := by
  refine priced 10005 [(313,p 0x42839a41cc4282d46d92d0716830a41488e41872083902),(312,p 0x42839a41cc366ad4657290714830841478c41862083102),(625,p 0x10738b96b51544841c2108)] ?_
  decide +kernel

theorem step129369 : Forces 17 181 17 [1,3,8,0,0,10,9,15,0,6,0,13,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129370 : Forces 17 181 17 [1,3,8,16,0,10,9,15,0,6,0,13,14,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step156070 : Forces 17 181 18 [1,3,8,0,16,10,9,15,0,6,0,13,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e621356a3262502d2714930949478c41862083102),(4,p 0x10a0e69073109ab5192d2816938a49878c41862083102),(12,p 0x10a0e690730e9ab5192d2814938949878c41852082902),(8,p 0x42839a64c5a8b94940949c58841842082102),(4,p 0x10738c96b50a4a42108),(2,p 0x41ce16b5894a42108)] ?_
  decide +kernel

theorem step156071 : Forces 17 181 18 [1,3,8,17,16,10,9,15,0,6,0,13,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab519312816938a4984a4a),(4,p 0x850734839884d5a8c96940b49c524c),(12,p 0x850734839874d5a8c96940a49c4a4c),(8,p 0x2141cd3262d45ca4a04a4e),(4,p 0x839c64b5a85252),(2,p 0x20e70b5ac4a52)] ?_
  decide +kernel

theorem step156072 : Forces 17 181 18 [1,3,8,0,16,10,9,15,17,6,0,13,14,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141cd20e61b356a18b48b5a078c41852082902),(2,p 0xe7385ad6)] ?_
  decide +kernel

theorem step156073 : Forces 17 181 18 [1,3,8,0,16,10,9,15,0,6,17,13,14,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step156074 : Forces 17 181 18 [1,3,8,0,16,10,9,15,0,6,0,13,14,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129371 : Forces 17 181 17 [1,3,8,0,16,10,9,15,0,6,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step156070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156072⟩, True.intro⟩, step156073⟩, True.intro⟩, True.intro⟩, step156074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129372 : Forces 17 181 17 [1,3,8,0,0,10,9,15,16,6,0,13,14,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step156075 : Forces 17 181 18 [1,3,8,0,0,10,9,15,0,6,16,13,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156076 : Forces 17 181 18 [1,3,8,17,0,10,9,15,0,6,16,13,14,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step156077 : Forces 17 181 18 [1,3,8,0,17,10,9,15,0,6,16,13,14,0,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step156078 : Forces 17 181 18 [1,3,8,0,0,10,9,15,17,6,16,13,14,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10a0e690730839641ca2a88e41872083902),(741,p 0x2141cd1e58841842082102)] ?_
  decide +kernel

theorem step156079 : Forces 17 181 18 [1,3,8,0,0,10,9,15,0,6,16,13,14,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129373 : Forces 17 181 17 [1,3,8,0,0,10,9,15,0,6,16,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step156075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156076⟩, step156077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129374 : Forces 17 181 17 [1,3,8,0,0,10,9,15,0,6,0,13,14,16,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(1666,p 0x2e5ad429291a2108)] ?_
  decide +kernel

theorem step102413 : Forces 17 181 16 [1,3,8,0,0,10,9,15,0,6,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step129369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129370⟩, step129371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129372⟩, True.intro⟩, step129373⟩, True.intro⟩, True.intro⟩, step129374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129375 : Forces 17 181 17 [1,3,8,0,0,10,9,0,15,6,0,13,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step129376 : Forces 17 181 17 [1,3,8,16,0,10,9,0,15,6,0,13,14,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step129377 : Forces 17 181 17 [1,3,8,0,16,10,9,0,15,6,0,13,14,0,5,2] [] Required := by
  refine priced 9999 [(91,p 0x2141cd20e621416a1ab4992d0714830941478e41872083902),(636,p 0x2141cd20e61d356a18b497290714830841478c41862083102),(273,p 0x10738b96b5084202108),(1455,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step129378 : Forces 17 181 17 [1,3,8,0,0,10,9,16,15,6,0,13,14,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step129379 : Forces 17 181 17 [1,3,8,0,0,10,9,0,15,6,16,13,14,0,5,2] [] Required := by
  refine priced 21 [(1,p 0x10a0e690730839641ca325a0e2d062678e41872083902),(1,p 0x2141cd2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step129380 : Forces 17 181 17 [1,3,8,0,0,10,9,0,15,6,0,13,14,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step102414 : Forces 17 181 16 [1,3,8,0,0,10,9,0,15,6,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step129375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129376⟩, step129377⟩, True.intro⟩, True.intro⟩, step129378⟩, True.intro⟩, True.intro⟩, step129379⟩, True.intro⟩, True.intro⟩, step129380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102415 : Forces 17 181 16 [1,3,8,0,0,10,9,0,0,6,15,13,14,0,5,2] [] Required := by
  refine priced 10003 [(159,p 0x42839a41cc20e590728db2620e2d062a88e41872083902),(238,p 0x42839a41cc20e590728db25a0e2d062688e41872083902),(635,p 0x850734baa420e21061e58841842082102),(79,p 0x839c55121071a2108)] ?_
  decide +kernel

theorem step102416 : Forces 17 181 16 [1,3,8,0,0,10,9,0,0,6,0,13,14,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step81959 : Forces 17 181 15 [1,3,8,0,0,10,9,0,0,6,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step102410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102411⟩, step102412⟩, True.intro⟩, True.intro⟩, step102413⟩, step102414⟩, True.intro⟩, step102415⟩, True.intro⟩, True.intro⟩, step102416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81960 : Forces 17 181 15 [1,3,8,0,0,10,9,0,0,6,0,13,0,14,5,2] [] Required := by
  refine collision 5 7 13 15 19 ?_
  decide +kernel

theorem step65602 : Forces 17 181 14 [1,3,8,0,0,10,9,0,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step81953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81954⟩, step81955⟩, True.intro⟩, True.intro⟩, step81956⟩, step81957⟩, True.intro⟩, step81958⟩, True.intro⟩, step81959⟩, step81960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81961 : Forces 17 181 15 [1,3,8,0,0,10,9,0,0,6,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e29062678c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e29062278c41862083102),(12,p 0x10a0e6a174d5a8cae520e25062278c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(4,p 0x10738cb25ad455121071a2108),(2,p 0x10738c96b5932108162108)] ?_
  decide +kernel

theorem step81962 : Forces 17 181 15 [1,3,8,14,0,10,9,0,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x8507350b66ad465729071483111ca40c51862883142),(953,p 0x41ce36c96b5154c841c314a),(952,p 0x41ce32c96b51544841c314a)] ?_
  decide +kernel

theorem step81963 : Forces 17 181 15 [1,3,8,0,14,10,9,0,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 5001 [(86,p 0x8507350c282d46d92d0714830a41488e41872083902),(259,p 0x8507350b66ad4657290712830841478c41862083102),(172,p 0x2139cd32b96b51544841c2108),(690,p 0x1ce7192d6b264210)] ?_
  decide +kernel

theorem step102417 : Forces 17 181 16 [1,3,8,0,0,10,9,14,0,6,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step102418 : Forces 17 181 16 [1,3,8,15,0,10,9,14,0,6,0,0,13,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step102419 : Forces 17 181 16 [1,3,8,0,15,10,9,14,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 10003 [(116,p 0x42839a861416a3662502d2716930a49488e41872083902),(582,p 0x2141cd42d9ab5192d2814938a49878c41862083102),(465,p 0x41ce32b96b50a4a42108),(697,p 0x739c64b5ac4a52),(931,p 0x39ce325ad6)] ?_
  decide +kernel

theorem step102420 : Forces 17 181 16 [1,3,8,0,0,10,9,14,15,6,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x10a0e6a16cd5a862d22d682278c41862083102),(729,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102),(417,p 0xb5ac294a)] ?_
  decide +kernel

theorem step102421 : Forces 17 181 16 [1,3,8,0,0,10,9,14,0,6,15,0,13,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x42839a85062c83146cc4a05a4e2d262a88e41872083902),(741,p 0x10a0e69b318b18c51729281e58841842082102)] ?_
  decide +kernel

theorem step129381 : Forces 17 181 17 [1,3,8,0,0,10,9,14,0,6,0,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129382 : Forces 17 181 17 [1,3,8,16,0,10,9,14,0,6,0,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step156080 : Forces 17 181 18 [1,3,8,0,16,10,9,14,0,6,0,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e621356a3262502d2714930949478c41862083102),(4,p 0x10a0e69073109ab5192d2816938a49878c41862083102),(12,p 0x10a0e690730e9ab5192d2814938949878c41852082902),(8,p 0x42839a64c5a8b94940949c58841842082102),(4,p 0x10738c96b50a4a42108),(2,p 0x41ce16b5894a42108)] ?_
  decide +kernel

theorem step156081 : Forces 17 181 18 [1,3,8,17,16,10,9,14,0,6,0,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step156082 : Forces 17 181 18 [1,3,8,0,16,10,9,14,17,6,0,15,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step156083 : Forces 17 181 18 [1,3,8,0,16,10,9,14,0,6,17,15,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step156084 : Forces 17 181 18 [1,3,8,0,16,10,9,14,0,6,0,15,13,17,5,2] [] Required := by
  refine collision 4 7 12 15 35 ?_
  decide +kernel

theorem step129383 : Forces 17 181 17 [1,3,8,0,16,10,9,14,0,6,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step156080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156082⟩, True.intro⟩, step156083⟩, True.intro⟩, True.intro⟩, step156084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129384 : Forces 17 181 17 [1,3,8,0,0,10,9,14,16,6,0,15,13,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step156085 : Forces 17 181 18 [1,3,8,0,0,10,9,14,0,6,16,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156086 : Forces 17 181 18 [1,3,8,17,0,10,9,14,0,6,16,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step156087 : Forces 17 181 18 [1,3,8,0,17,10,9,14,0,6,16,15,13,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step156088 : Forces 17 181 18 [1,3,8,0,0,10,9,14,17,6,16,15,13,0,5,2] [] Required := by
  refine collision 7 9 10 12 31 ?_
  decide +kernel

theorem step156089 : Forces 17 181 18 [1,3,8,0,0,10,9,14,0,6,16,15,13,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step129385 : Forces 17 181 17 [1,3,8,0,0,10,9,14,0,6,16,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step156085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156086⟩, step156087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129386 : Forces 17 181 17 [1,3,8,0,0,10,9,14,0,6,0,15,13,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102422 : Forces 17 181 16 [1,3,8,0,0,10,9,14,0,6,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step129381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129382⟩, step129383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129384⟩, True.intro⟩, step129385⟩, True.intro⟩, True.intro⟩, step129386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102423 : Forces 17 181 16 [1,3,8,0,0,10,9,14,0,6,0,0,13,15,5,2] [] Required := by
  refine collision 5 8 12 15 33 ?_
  decide +kernel

theorem step81964 : Forces 17 181 15 [1,3,8,0,0,10,9,14,0,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step102417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102418⟩, step102419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102420⟩, True.intro⟩, step102421⟩, step102422⟩, True.intro⟩, step102423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102424 : Forces 17 181 16 [1,3,8,0,0,10,9,0,14,6,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e29062678c41862083102),(4,p 0x8507350c26ad431692e5a0e29062278c41862083102),(12,p 0x8507350ba6ad431692e520e25062278c41852082902),(8,p 0x850734db262d42d692a4a0e21061e58841842082102),(4,p 0x41ce32c96b51121071a2108),(2,p 0x41ce325ad62108162108)] ?_
  decide +kernel

theorem step102425 : Forces 17 181 16 [1,3,8,15,0,10,9,0,14,6,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x42839a85b356a18b4972d071483111ca40e51872883942),(588,p 0x850734db262d42d692a4a0e21061e2948),(883,p 0x10738cae5ad444841c314a),(1176,p 0x39ce32b96b508420294a)] ?_
  decide +kernel

theorem step102426 : Forces 17 181 16 [1,3,8,0,15,10,9,0,14,6,0,0,13,0,5,2] [] Required := by
  refine priced 10003 [(172,p 0x42839a861416a1ab4992d0716830a41478e41872083902),(518,p 0x42839a85b356a18b497290714830841478c41862083102),(172,p 0x2139cd36b96b5084202108),(345,p 0x41ce32b96b5084202108),(1034,p 0x739c64b5ac4210)] ?_
  decide +kernel

theorem step102427 : Forces 17 181 16 [1,3,8,0,0,10,9,15,14,6,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x10a0e6a16cd5a862d22d682278c41862083102),(729,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102),(417,p 0xb5ac294a)] ?_
  decide +kernel

theorem step102428 : Forces 17 181 16 [1,3,8,0,0,10,9,0,14,6,15,0,13,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xe73863182108162108)] ?_
  decide +kernel

theorem step129387 : Forces 17 181 17 [1,3,8,0,0,10,9,0,14,6,0,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step129388 : Forces 17 181 17 [1,3,8,16,0,10,9,0,14,6,0,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step129389 : Forces 17 181 17 [1,3,8,0,16,10,9,0,14,6,0,15,13,0,5,2] [] Required := by
  refine priced 9999 [(91,p 0x2141cd20e621416a1ab4992d0714830941478e41872083902),(636,p 0x2141cd20e61d356a18b497290714830841478c41862083102),(273,p 0x10738b96b5084202108),(1455,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step129390 : Forces 17 181 17 [1,3,8,0,0,10,9,16,14,6,0,15,13,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step129391 : Forces 17 181 17 [1,3,8,0,0,10,9,0,14,6,16,15,13,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108162108)] ?_
  decide +kernel

theorem step129392 : Forces 17 181 17 [1,3,8,0,0,10,9,0,14,6,0,15,13,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step102429 : Forces 17 181 16 [1,3,8,0,0,10,9,0,14,6,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step129387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129388⟩, step129389⟩, True.intro⟩, True.intro⟩, step129390⟩, True.intro⟩, True.intro⟩, step129391⟩, True.intro⟩, True.intro⟩, step129392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102430 : Forces 17 181 16 [1,3,8,0,0,10,9,0,14,6,0,0,13,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step81965 : Forces 17 181 15 [1,3,8,0,0,10,9,0,14,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step102424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102425⟩, step102426⟩, True.intro⟩, True.intro⟩, step102427⟩, True.intro⟩, True.intro⟩, step102428⟩, step102429⟩, True.intro⟩, step102430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81966 : Forces 17 181 15 [1,3,8,0,0,10,9,0,0,6,14,0,13,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x8507350a0c590628db25a0e2d062a88e41872083902),(371,p 0x850734d9ac58c628baa420e21061e58841842082102),(370,p 0x850734d98c58c628baa420e21061e58841842082102)] ?_
  decide +kernel

theorem step102431 : Forces 17 181 16 [1,3,8,0,0,10,9,0,0,6,0,14,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step102432 : Forces 17 181 16 [1,3,8,15,0,10,9,0,0,6,0,14,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step102433 : Forces 17 181 16 [1,3,8,0,15,10,9,0,0,6,0,14,13,0,5,2] [] Required := by
  refine priced 10004 [(132,p 0x42839a41cc4282d46d9310716830a41488e41872083902),(526,p 0x42839a41cc3a6ad4657290714830841478c41862083102),(921,p 0x10738b96b51544841c2108)] ?_
  decide +kernel

theorem step129393 : Forces 17 181 17 [1,3,8,0,0,10,9,15,0,6,0,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129394 : Forces 17 181 17 [1,3,8,16,0,10,9,15,0,6,0,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step156090 : Forces 17 181 18 [1,3,8,0,16,10,9,15,0,6,0,14,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e621356a3262502d2714930949478c41862083102),(4,p 0x10a0e69073109ab5192d2816938a49878c41862083102),(12,p 0x10a0e690730e9ab5192d2814938949878c41852082902),(8,p 0x42839a64c5a8b94940949c58841842082102),(4,p 0x10738c96b50a4a42108),(2,p 0x41ce16b5894a42108)] ?_
  decide +kernel

theorem step156091 : Forces 17 181 18 [1,3,8,17,16,10,9,15,0,6,0,14,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab519312816938a4984a4a),(4,p 0x850734839884d5a8c96940b49c524c),(12,p 0x850734839874d5a8c96940a49c4a4c),(8,p 0x2141cd3262d45ca4a04a4e),(4,p 0x839c64b5a85252),(2,p 0x20e70b5ac4a52)] ?_
  decide +kernel

theorem step156092 : Forces 17 181 18 [1,3,8,0,16,10,9,15,17,6,0,14,13,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141cd20e61b356a18b48b5a078c41852082902),(2,p 0xe7385ad6)] ?_
  decide +kernel

theorem step156093 : Forces 17 181 18 [1,3,8,0,16,10,9,15,0,6,17,14,13,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step156094 : Forces 17 181 18 [1,3,8,0,16,10,9,15,0,6,0,14,13,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129395 : Forces 17 181 17 [1,3,8,0,16,10,9,15,0,6,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step156090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156092⟩, True.intro⟩, step156093⟩, True.intro⟩, True.intro⟩, step156094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129396 : Forces 17 181 17 [1,3,8,0,0,10,9,15,16,6,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step156095 : Forces 17 181 18 [1,3,8,0,0,10,9,15,0,6,16,14,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156096 : Forces 17 181 18 [1,3,8,17,0,10,9,15,0,6,16,14,13,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x42839a41cc325a5029271493111ca40c51862883142),(476,p 0x2141cd2e525025271e2948),(953,p 0x20e70a4a4314a)] ?_
  decide +kernel

theorem step156097 : Forces 17 181 18 [1,3,8,0,17,10,9,15,0,6,16,14,13,0,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step156098 : Forces 17 181 18 [1,3,8,0,0,10,9,15,17,6,16,14,13,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10a0e690730839641ca2a88e41872083902),(741,p 0x2141cd1e58841842082102)] ?_
  decide +kernel

theorem step156099 : Forces 17 181 18 [1,3,8,0,0,10,9,15,0,6,16,14,13,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129397 : Forces 17 181 17 [1,3,8,0,0,10,9,15,0,6,16,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step156095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156096⟩, step156097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129398 : Forces 17 181 17 [1,3,8,0,0,10,9,15,0,6,0,14,13,16,5,2] [] Required := by
  refine collision 5 8 12 15 34 ?_
  decide +kernel

theorem step102434 : Forces 17 181 16 [1,3,8,0,0,10,9,15,0,6,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step129393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129394⟩, step129395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129396⟩, True.intro⟩, step129397⟩, True.intro⟩, True.intro⟩, step129398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129399 : Forces 17 181 17 [1,3,8,0,0,10,9,0,15,6,0,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step129400 : Forces 17 181 17 [1,3,8,16,0,10,9,0,15,6,0,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step129401 : Forces 17 181 17 [1,3,8,0,16,10,9,0,15,6,0,14,13,0,5,2] [] Required := by
  refine priced 9999 [(91,p 0x2141cd20e621416a1ab4992d0714830941478e41872083902),(636,p 0x2141cd20e61d356a18b497290714830841478c41862083102),(273,p 0x10738b96b5084202108),(1455,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step129402 : Forces 17 181 17 [1,3,8,0,0,10,9,16,15,6,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step129403 : Forces 17 181 17 [1,3,8,0,0,10,9,0,15,6,16,14,13,0,5,2] [] Required := by
  refine priced 21 [(1,p 0x10a0e690730839641ca325a0e2d062678e41872083902),(1,p 0x2141cd2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step129404 : Forces 17 181 17 [1,3,8,0,0,10,9,0,15,6,0,14,13,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step102435 : Forces 17 181 16 [1,3,8,0,0,10,9,0,15,6,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step129399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129400⟩, step129401⟩, True.intro⟩, True.intro⟩, step129402⟩, True.intro⟩, True.intro⟩, step129403⟩, True.intro⟩, True.intro⟩, step129404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102436 : Forces 17 181 16 [1,3,8,0,0,10,9,0,0,6,15,14,13,0,5,2] [] Required := by
  refine priced 10003 [(159,p 0x42839a41cc20e590728db2620e2d062a88e41872083902),(238,p 0x42839a41cc20e590728db25a0e2d062688e41872083902),(635,p 0x850734baa420e21061e58841842082102),(79,p 0x839c55121071a2108)] ?_
  decide +kernel

theorem step102437 : Forces 17 181 16 [1,3,8,0,0,10,9,0,0,6,0,14,13,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step81967 : Forces 17 181 15 [1,3,8,0,0,10,9,0,0,6,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step102431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102432⟩, step102433⟩, True.intro⟩, True.intro⟩, step102434⟩, step102435⟩, True.intro⟩, step102436⟩, True.intro⟩, True.intro⟩, step102437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81968 : Forces 17 181 15 [1,3,8,0,0,10,9,0,0,6,0,0,13,14,5,2] [] Required := by
  refine collision 5 7 13 15 19 ?_
  decide +kernel

theorem step65603 : Forces 17 181 14 [1,3,8,0,0,10,9,0,0,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step81961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81962⟩, step81963⟩, True.intro⟩, True.intro⟩, step81964⟩, step81965⟩, True.intro⟩, step81966⟩, step81967⟩, True.intro⟩, step81968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65604 : Forces 17 181 14 [1,3,8,0,0,10,9,0,0,6,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5932108162108)] ?_
  decide +kernel

end Pure17L181
