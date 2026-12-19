import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19453 : Forces 17 181 12 [1,3,10,0,0,6,0,0,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51965728e62678c41862083102),(4,p 0x218506b109ab5195d728e62278c41862083102),(12,p 0x218506b0e9ab5195d524e62278c41852082902),(8,p 0x2184d6b0c98b51755320e61e58841842082102),(4,p 0x84d6b4c96b5154511ce61a2108),(2,p 0x84d6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step19454 : Forces 17 181 12 [1,3,10,11,0,6,0,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8caea9273111ca40c51852882942),(769,p 0x85b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step19455 : Forces 17 181 12 [1,3,10,0,11,6,0,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(168,p 0x10c283588505a8db2b94730a39488e41872083902),(336,p 0x10c2835884d5a8cb2b94730939478c41862083102),(168,p 0x10c2835874d5a8caea94730939478c41862083102),(589,p 0x2135ad16b59344739c2108)] ?_
  decide +kernel

theorem step38399 : Forces 17 181 13 [1,3,10,0,0,6,11,0,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step38400 : Forces 17 181 13 [1,3,10,12,0,6,11,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step38401 : Forces 17 181 13 [1,3,10,0,12,6,11,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 5000 [(158,p 0x86141ac4282d46d92d0716830a41489041872083902),(105,p 0x86141ac366ad4657290714830941478e41872083902),(316,p 0x84d6b45ad64c84202108),(158,p 0x74d6b45ad64c84202108),(421,p 0x3a6b5a2d6b264210),(158,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step97495 : Forces 17 181 16 [1,3,10,0,0,6,11,12,0,8,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step97496 : Forces 17 181 16 [1,3,10,15,0,6,11,12,0,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step97497 : Forces 17 181 16 [1,3,10,0,15,6,11,12,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x218506b0e9ab5192d2814938a49878c41862083102),(715,p 0x85b35ac325ad45494a02108),(714,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step97498 : Forces 17 181 16 [1,3,10,0,0,6,11,12,15,8,0,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step97499 : Forces 17 181 16 [1,3,10,0,0,6,11,12,0,8,15,9,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step122802 : Forces 17 181 17 [1,3,10,0,0,6,11,12,0,8,0,9,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step122803 : Forces 17 181 17 [1,3,10,16,0,6,11,12,0,8,0,9,15,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step122804 : Forces 17 181 17 [1,3,10,0,16,6,11,12,0,8,0,9,15,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x2141cd20e621416a3662502d2716930a49488e41872083902),(445,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(444,p 0x2139cd2e5ad45494a02108),(445,p 0xe7385ad6)] ?_
  decide +kernel

theorem step122805 : Forces 17 181 17 [1,3,10,0,0,6,11,12,16,8,0,9,15,0,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step122806 : Forces 17 181 17 [1,3,10,0,0,6,11,12,0,8,16,9,15,0,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step122807 : Forces 17 181 17 [1,3,10,0,0,6,11,12,0,8,0,9,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step97500 : Forces 17 181 16 [1,3,10,0,0,6,11,12,0,8,0,9,15,0,5,2] [] Required := by
  refine splitGap ?_ step122802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122803⟩, step122804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122805⟩, True.intro⟩, step122806⟩, True.intro⟩, True.intro⟩, step122807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97501 : Forces 17 181 16 [1,3,10,0,0,6,11,12,0,8,0,9,0,15,5,2] [] Required := by
  refine priced 9997 [(545,p 0x2141ac3a6ad464b4a0524e29262278c41862083102),(182,p 0x74d6b0c98b51525281a48841842082102),(909,p 0x1d35ac325ad45494a06922106),(364,p 0x1b35ac325ad429291a2108)] ?_
  decide +kernel

theorem step77851 : Forces 17 181 15 [1,3,10,0,0,6,11,12,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step97495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97496⟩, step97497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97498⟩, True.intro⟩, step97499⟩, True.intro⟩, step97500⟩, step97501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61184 : Forces 17 181 14 [1,3,10,0,0,6,11,12,0,8,0,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step77851
  decide +kernel

theorem step38402 : Forces 17 181 13 [1,3,10,0,0,6,11,12,0,8,0,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step61184
  decide +kernel

theorem step97502 : Forces 17 181 16 [1,3,10,0,0,6,11,0,12,8,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step97503 : Forces 17 181 16 [1,3,10,15,0,6,11,0,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1177,p 0x85b35ac325ad44c841c314a),(1176,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step97504 : Forces 17 181 16 [1,3,10,0,15,6,11,0,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x430a0d621356a1ab499290714830941478e41872083902),(328,p 0x430a0d61b356a18b497290714830841478c41862083102),(492,p 0x2135ad16b5884202108),(1639,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step97505 : Forces 17 181 16 [1,3,10,0,0,6,11,15,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(83,p 0x10c283586cd5a862d231682278c41862083102),(743,p 0x10c283586cd5a862d22d682268c41852082902),(248,p 0x42e9ad619316a1a48841842082102),(496,p 0x42d9ad6192d6a1a2108)] ?_
  decide +kernel

theorem step97506 : Forces 17 181 16 [1,3,10,0,0,6,11,0,12,8,15,9,0,0,5,2] [] Required := by
  refine priced 9996 [(533,p 0x430a0d6106ac835435a932620e2d062678e41872083902),(267,p 0x85b35ac26420e21061a48841842082102),(400,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step97507 : Forces 17 181 16 [1,3,10,0,0,6,11,0,12,8,0,9,15,0,5,2] [] Required := by
  refine priced 5002 [(58,p 0x42839a41cc4282d4356932620e2d062a88e41872083902),(145,p 0x42839a41cc3a6ad435692e520e29062278c41862083102),(116,p 0x42839a41cc3a6ad431692e520e29062278c41852082902),(116,p 0x42839a41cc366ad431692a520e25061e68841842082102),(159,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step97508 : Forces 17 181 16 [1,3,10,0,0,6,11,0,12,8,0,9,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step77852 : Forces 17 181 15 [1,3,10,0,0,6,11,0,12,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step97502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97503⟩, step97504⟩, True.intro⟩, True.intro⟩, step97505⟩, True.intro⟩, True.intro⟩, step97506⟩, True.intro⟩, step97507⟩, step97508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61185 : Forces 17 181 14 [1,3,10,0,0,6,11,0,12,8,0,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step77852
  decide +kernel

theorem step38403 : Forces 17 181 13 [1,3,10,0,0,6,11,0,12,8,0,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step61185
  decide +kernel

theorem step38404 : Forces 17 181 13 [1,3,10,0,0,6,11,0,0,8,12,9,0,0,5,2] [] Required := by
  refine priced 10003 [(488,p 0x86141ac20d58e6a8db2620e2d062688e41872083902),(244,p 0x4309ad60d6acba6420e21061a48841842082102),(731,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step38405 : Forces 17 181 13 [1,3,10,0,0,6,11,0,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 9999 [(51,p 0x85073483988505a8db2620e2d062a88e41872083902),(138,p 0x85073483988505a8db25a0e29062688e41872083902),(514,p 0x850734839874d5a8cae520e29062278c41852082902),(223,p 0x85073483986cc5a8baa4a0e21061e58841842082102),(17,p 0xe7385ad64c84202108)] ?_
  decide +kernel

theorem step38406 : Forces 17 181 13 [1,3,10,0,0,6,11,0,0,8,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 13 15 17 ?_
  decide +kernel

theorem step19456 : Forces 17 181 12 [1,3,10,0,0,6,11,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step38399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38400⟩, step38401⟩, True.intro⟩, True.intro⟩, step38402⟩, step38403⟩, True.intro⟩, step38404⟩, True.intro⟩, step38405⟩, step38406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38407 : Forces 17 181 13 [1,3,10,0,0,6,0,11,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step38408 : Forces 17 181 13 [1,3,10,12,0,6,0,11,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x86141ac426ad464b4a0b9473111ca40c51862883142),(1,p 0x10ba6b5864b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step38409 : Forces 17 181 13 [1,3,10,0,12,6,0,11,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0x86141ac4272d464c4a0b94730939478c41862083102),(151,p 0x86141ac426ad464c4a0b94730939478c41862083102),(152,p 0x86141ac426ad464c4a0a94730939478c41862083102),(303,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(151,p 0x426b5a2d6b12948739c2108),(455,p 0xf9ad68b5ac39ce)] ?_
  decide +kernel

theorem step97509 : Forces 17 181 16 [1,3,10,0,0,6,12,11,0,8,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step97510 : Forces 17 181 16 [1,3,10,15,0,6,12,11,0,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step97511 : Forces 17 181 16 [1,3,10,0,15,6,12,11,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x218506b0e9ab5192d2814938a49878c41862083102),(715,p 0x85b35ac325ad45494a02108),(714,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step97512 : Forces 17 181 16 [1,3,10,0,0,6,12,11,15,8,0,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step97513 : Forces 17 181 16 [1,3,10,0,0,6,12,11,0,8,15,9,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step122808 : Forces 17 181 17 [1,3,10,0,0,6,12,11,0,8,0,9,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step122809 : Forces 17 181 17 [1,3,10,16,0,6,12,11,0,8,0,9,15,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step122810 : Forces 17 181 17 [1,3,10,0,16,6,12,11,0,8,0,9,15,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x2141cd20e621416a3662502d2716930a49488e41872083902),(445,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(444,p 0x2139cd2e5ad45494a02108),(445,p 0xe7385ad6)] ?_
  decide +kernel

theorem step122811 : Forces 17 181 17 [1,3,10,0,0,6,12,11,16,8,0,9,15,0,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step122812 : Forces 17 181 17 [1,3,10,0,0,6,12,11,0,8,16,9,15,0,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step122813 : Forces 17 181 17 [1,3,10,0,0,6,12,11,0,8,0,9,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step97514 : Forces 17 181 16 [1,3,10,0,0,6,12,11,0,8,0,9,15,0,5,2] [] Required := by
  refine splitGap ?_ step122808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122809⟩, step122810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122811⟩, True.intro⟩, step122812⟩, True.intro⟩, True.intro⟩, step122813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97515 : Forces 17 181 16 [1,3,10,0,0,6,12,11,0,8,0,9,0,15,5,2] [] Required := by
  refine priced 9997 [(545,p 0x2141ac3a6ad464b4a0524e29262278c41862083102),(182,p 0x74d6b0c98b51525281a48841842082102),(909,p 0x1d35ac325ad45494a06922106),(364,p 0x1b35ac325ad429291a2108)] ?_
  decide +kernel

theorem step77853 : Forces 17 181 15 [1,3,10,0,0,6,12,11,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step97509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97510⟩, step97511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97512⟩, True.intro⟩, step97513⟩, True.intro⟩, step97514⟩, step97515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61186 : Forces 17 181 14 [1,3,10,0,0,6,12,11,0,8,0,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step77853
  decide +kernel

theorem step38410 : Forces 17 181 13 [1,3,10,0,0,6,12,11,0,8,0,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step61186
  decide +kernel

theorem step38411 : Forces 17 181 13 [1,3,10,0,0,6,0,11,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(227,p 0x86141ac366ad4316916b41528e62268c41852082902),(227,p 0x86141ac3662d42d6916b41524e61e68a41842082102),(76,p 0x4309ad619316a16b49320e61e58841842082102),(303,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step38412 : Forces 17 181 13 [1,3,10,0,0,6,0,11,0,8,12,9,0,0,5,2] [] Required := by
  refine priced 10008 [(36,p 0x86141ac20d5906a8d9894192ce62689041882084102),(127,p 0x86141ac20d58e6a8c98941728e62678c41862083102),(313,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(128,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(64,p 0x86141ac1cd58d6a8c98941528e62278c41862083102),(206,p 0x2174d6b0a92941120e61a48841842082102),(248,p 0x2135ad1494911ce61a2108)] ?_
  decide +kernel

theorem step38413 : Forces 17 181 13 [1,3,10,0,0,6,0,11,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 10004 [(118,p 0x85073483988505a8d9a94172ce62a88e41872083902),(176,p 0x85073483987cd5a8c96941528e62278c41862083102),(412,p 0x850734839874d5a8c96941528e62268c41852082902),(59,p 0x85073483986cd5a8b94941524e62268a41842082102),(235,p 0x85073473986cc5a8a94941120e61e58841842082102)] ?_
  decide +kernel

theorem step97516 : Forces 17 181 16 [1,3,10,0,0,6,0,11,0,8,0,9,0,12,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step97517 : Forces 17 181 16 [1,3,10,15,0,6,0,11,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 9999 [(526,p 0x2141ac366ad464b4a0a9473111ca40c51862883142),(263,p 0x426b5864c5a8a94941120e61a2948),(527,p 0x426b5864c5a8a92941120e61a2948),(263,p 0x3a6b5864b5a8a92941120e61a2948)] ?_
  decide +kernel

theorem step97518 : Forces 17 181 16 [1,3,10,0,15,6,0,11,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step97519 : Forces 17 181 16 [1,3,10,0,0,6,15,11,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step122814 : Forces 17 181 17 [1,3,10,0,0,6,0,11,15,8,0,9,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e62678c41862083102),(4,p 0x2141ac426ad4316916b41728e62278c41862083102),(12,p 0x2141ac3a6ad4316916b41524e62278c41852082902),(8,p 0x109ad619316a16b49320e61e58841842082102),(4,p 0xd6b4c96b5111ce61a2108),(2,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step122815 : Forces 17 181 17 [1,3,10,16,0,6,0,11,15,8,0,9,0,12,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step122816 : Forces 17 181 17 [1,3,10,0,16,6,0,11,15,8,0,9,0,12,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d61d356a18b48b5a0a94730839468c41862083102),(769,p 0xd6b45ad63c73982108),(770,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step122817 : Forces 17 181 17 [1,3,10,0,0,6,16,11,15,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step122818 : Forces 17 181 17 [1,3,10,0,0,6,0,11,15,8,16,9,0,12,5,2] [] Required := by
  refine priced 33 [(1,p 0x42835841ab1ad51528e62278c41862083102),(1,p 0x4283583dab1ad51528e62268c41862083102),(4,p 0x366b584473986922106)] ?_
  decide +kernel

theorem step122819 : Forces 17 181 17 [1,3,10,0,0,6,0,11,15,8,0,9,16,12,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b316a16b49320e61e68841842082102),(1,p 0x19316a16b49320e61e58841842082102),(1,p 0x19316a16b49120e61a58841842082102)] ?_
  decide +kernel

theorem step97520 : Forces 17 181 16 [1,3,10,0,0,6,0,11,15,8,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step122814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122815⟩, step122816⟩, True.intro⟩, step122817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122818⟩, True.intro⟩, step122819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97521 : Forces 17 181 16 [1,3,10,0,0,6,0,11,0,8,15,9,0,12,5,2] [] Required := by
  refine priced 137 [(8,p 0x2141ac20d58e6a8c98941728e62278c41862083102),(3,p 0x74d6b0b94941120e61a58841842082102),(2,p 0x74d6b0a92941120e61a48841842082102),(1,p 0xd6b4a9294111ce61a2108),(9,p 0x35ad12948f1ce61a2108)] ?_
  decide +kernel

theorem step97522 : Forces 17 181 16 [1,3,10,0,0,6,0,11,0,8,0,9,15,12,5,2] [] Required := by
  refine priced 10002 [(389,p 0x84d5a8c96941528e62268c41862083102),(278,p 0x74d5a8c96941528e62268c41862083102),(222,p 0x64c5a8a94941120e61e58841842082102),(111,p 0x64b5a8a94941120e61a48841842082102),(444,p 0x64b5a8a92941120e61a2108)] ?_
  decide +kernel

theorem step77854 : Forces 17 181 15 [1,3,10,0,0,6,0,11,0,8,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step97516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97517⟩, step97518⟩, True.intro⟩, step97519⟩, True.intro⟩, step97520⟩, True.intro⟩, step97521⟩, True.intro⟩, step97522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61187 : Forces 17 181 14 [1,3,10,0,0,6,0,11,0,8,0,9,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step77854
  decide +kernel

theorem step38414 : Forces 17 181 13 [1,3,10,0,0,6,0,11,0,8,0,9,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step61187
  decide +kernel

theorem step19457 : Forces 17 181 12 [1,3,10,0,0,6,0,11,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step38407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38408⟩, step38409⟩, True.intro⟩, step38410⟩, True.intro⟩, step38411⟩, True.intro⟩, step38412⟩, True.intro⟩, step38413⟩, step38414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38415 : Forces 17 181 13 [1,3,10,0,0,6,0,0,11,8,0,9,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step38416 : Forces 17 181 13 [1,3,10,12,0,6,0,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step38417 : Forces 17 181 13 [1,3,10,0,12,6,0,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(41,p 0x86141ac426ad4356932b94730a39478c41862083102),(187,p 0x86141ac426ad4356932b94730939478c41862083102),(228,p 0x86141ac3e6ad435692ea94730939478c41862083102),(229,p 0x86141ac3e6ad431692ea94730939478c41862083102),(41,p 0x86141ac366ad431692ea94730939478c41862083102),(62,p 0x216cd6b0c96b5114473982108),(104,p 0x84d6b4c96b5114473982108),(62,p 0x2135ad16b5913c73982108),(332,p 0x84d6b45ad644739c2108),(63,p 0x426b5a2d6b2239ce)] ?_
  decide +kernel

theorem step97523 : Forces 17 181 16 [1,3,10,0,0,6,12,0,11,8,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step97524 : Forces 17 181 16 [1,3,10,15,0,6,12,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1177,p 0x85b35ac325ad44c841c314a),(1176,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step97525 : Forces 17 181 16 [1,3,10,0,15,6,12,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x430a0d621356a1ab499290714830941478e41872083902),(328,p 0x430a0d61b356a18b497290714830841478c41862083102),(492,p 0x2135ad16b5884202108),(1639,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step97526 : Forces 17 181 16 [1,3,10,0,0,6,12,15,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(83,p 0x10c283586cd5a862d231682278c41862083102),(743,p 0x10c283586cd5a862d22d682268c41852082902),(248,p 0x42e9ad619316a1a48841842082102),(496,p 0x42d9ad6192d6a1a2108)] ?_
  decide +kernel

theorem step97527 : Forces 17 181 16 [1,3,10,0,0,6,12,0,11,8,15,9,0,0,5,2] [] Required := by
  refine priced 9996 [(533,p 0x430a0d6106ac835435a932620e2d062678e41872083902),(267,p 0x85b35ac26420e21061a48841842082102),(400,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step97528 : Forces 17 181 16 [1,3,10,0,0,6,12,0,11,8,0,9,15,0,5,2] [] Required := by
  refine priced 5002 [(58,p 0x42839a41cc4282d4356932620e2d062a88e41872083902),(145,p 0x42839a41cc3a6ad435692e520e29062278c41862083102),(116,p 0x42839a41cc3a6ad431692e520e29062278c41852082902),(116,p 0x42839a41cc366ad431692a520e25061e68841842082102),(159,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step97529 : Forces 17 181 16 [1,3,10,0,0,6,12,0,11,8,0,9,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step77855 : Forces 17 181 15 [1,3,10,0,0,6,12,0,11,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step97523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97524⟩, step97525⟩, True.intro⟩, True.intro⟩, step97526⟩, True.intro⟩, True.intro⟩, step97527⟩, True.intro⟩, step97528⟩, step97529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61188 : Forces 17 181 14 [1,3,10,0,0,6,12,0,11,8,0,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step77855
  decide +kernel

theorem step38418 : Forces 17 181 13 [1,3,10,0,0,6,12,0,11,8,0,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step61188
  decide +kernel

theorem step38419 : Forces 17 181 13 [1,3,10,0,0,6,0,12,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(227,p 0x86141ac366ad4316916b41528e62268c41852082902),(227,p 0x86141ac3662d42d6916b41524e61e68a41842082102),(76,p 0x4309ad619316a16b49320e61e58841842082102),(303,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step38420 : Forces 17 181 13 [1,3,10,0,0,6,0,0,11,8,12,9,0,0,5,2] [] Required := by
  refine priced 9999 [(168,p 0x86141ac20d5906a86b526592ce62688e41872083902),(84,p 0x86141ac20d58d6a86b5265728e62678e41862083102),(252,p 0x430a0d6106ac6b5465728e62678c41862083102),(84,p 0x430a0d60f6ac6b5465728e62278c41862083102),(252,p 0x10b66b584d11ce61a48841842082102),(589,p 0x109ad6911ce7162108)] ?_
  decide +kernel

theorem step38421 : Forces 17 181 13 [1,3,10,0,0,6,0,0,11,8,0,9,12,0,5,2] [] Required := by
  refine priced 10003 [(325,p 0x850734839884e5a86ad25d528e62278c41862083102),(415,p 0x85073483986cd5a862d25d528e62268c41852082902),(59,p 0x85073483986cd5a862d255524e62268a41852082902),(89,p 0x85073483986cd5a862d255524e62268a41842082102),(59,p 0x85073483986cd5a862d255524e61e68a41842082102),(59,p 0x107385ad644f1ce61a2108),(355,p 0x39ce)] ?_
  decide +kernel

theorem step38422 : Forces 17 181 13 [1,3,10,0,0,6,0,0,11,8,0,9,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step19458 : Forces 17 181 12 [1,3,10,0,0,6,0,0,11,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step38415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38416⟩, step38417⟩, True.intro⟩, step38418⟩, step38419⟩, True.intro⟩, True.intro⟩, step38420⟩, True.intro⟩, step38421⟩, step38422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19459 : Forces 17 181 12 [1,3,10,0,0,6,0,0,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 10001 [(146,p 0x10c2835841ab20d51b6572ce62278e41872083902),(244,p 0x10c2835841ab1cd51b6572ce62278e41872083902),(147,p 0x10c2835841ab1cd51b6572ce62278c41862083102),(97,p 0x10c2835839ab1ad51965728e62278c41862083102),(98,p 0x109ad69544f1ce6162108),(488,p 0x426b5a4d11ce7162108),(634,p 0x4210)] ?_
  decide +kernel

theorem step19460 : Forces 17 181 12 [1,3,10,0,0,6,0,0,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 10001 [(76,p 0x10a0e6907310a0b51b65728e62a88e41872083902),(153,p 0x10a0e6907310a0b51b65728e62678c41862083102),(382,p 0x10a0e690730e9ab5195d528e62278c41862083102),(229,p 0x10a0e690730d9ab51755320e61e68841842082102),(76,p 0x10a0e690730d98b51755320e61e58841842082102),(458,p 0x9a239ce),(153,p 0x2239ce)] ?_
  decide +kernel

theorem step19461 : Forces 17 181 12 [1,3,10,0,0,6,0,0,0,8,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step8124 : Forces 17 181 11 [1,3,10,0,0,6,0,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19454⟩, step19455⟩, True.intro⟩, step19456⟩, step19457⟩, step19458⟩, True.intro⟩, step19459⟩, True.intro⟩, step19460⟩, step19461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19462 : Forces 17 181 12 [1,3,0,10,0,6,0,0,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51965728e626394834618830c2),(4,p 0x218506b109ab5195d728e622394834618830c2),(12,p 0x218506b0e9ab5195d524e622394834518828c2),(8,p 0x2184d6b0c98b51755320e61e294824418820c2),(4,p 0x2135ad325ad4551447398314a1c318818c2),(2,p 0x2135ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step19463 : Forces 17 181 12 [1,3,11,10,0,6,0,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8caea9273111ca40c51852882942),(769,p 0x85b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step19464 : Forces 17 181 12 [1,3,0,10,11,6,0,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x10c283588505a8db2b96730a39441c83c718838c2),(14006,p 0x10c2835884d5a8cb2b94730939439c834618830c2),(16807,p 0x10c2835884d5a8cb2a94730839439c834618830c2),(8403,p 0x10c2835884d5a8caea94730839439c834618830c2),(11205,p 0x10c283587cd5a8caea94730839439c834618830c2),(2801,p 0x8613dac3262d45d54c939839ca24418820c2),(1400,p 0x86139ac3262d45d54c839839ca24418820c2),(30813,p 0x86135ac3262d45d54c839839ca24418820c2),(4201,p 0x42f9ad6192d6a2a9a241cc24318818c2),(4202,p 0x426b5a2d6b2a89e39cc1c318818c2),(9804,p 0x426b5a2d6b2689e39cc1c318818c2)] ?_
  decide +kernel

theorem step19465 : Forces 17 181 12 [1,3,0,10,0,6,11,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(237,p 0x10c283588505a8db2620e2d062641483c718838c2),(111,p 0x10c283587cd5a8cae520e290622394834618830c2),(94,p 0x10c283586cd5a8cae520e290622394834618830c2),(593,p 0x10c2735864c5a8baa4a0e21061e314824418820c2),(16,p 0x10ba6b5864c5a8aa6420e21061a294824418820c2),(39,p 0x216cd6b0c96b51544841c294a24418820c2),(16,p 0x2135ad325ad4548420294a24418820c2)] ?_
  decide +kernel

theorem step19466 : Forces 17 181 12 [1,3,0,10,0,6,0,11,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x10c2835884e5a8c98941728e622414834618830c2),(239,p 0x10c2835874d5a8c98941528e622414834618830c2),(158,p 0x10c2735864c5a8b94941320e61e314824418820c2),(238,p 0x10c2735864c5a8b94941320e61a314824418820c2),(80,p 0x10be6b5864c5a8a94941120e61a294824418820c2),(79,p 0x10ba6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step19467 : Forces 17 181 12 [1,3,0,10,0,6,0,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 101 [(1,p 0x10c283588505a872d26592ce62a41483c718838c2),(1,p 0x10c2835874d5a862d265528e622394834618830c2),(1,p 0x10c2835874d5a862d265528e61e394834618830c2),(1,p 0x10c2835874d5a862d25d528e61e394834618830c2),(2,p 0x10c283586cd5a862d25d528e61e394834518828c2),(5,p 0x10c2735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step19468 : Forces 17 181 12 [1,3,0,10,0,6,0,0,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 10004 [(104,p 0x10c2835841ab20d51b65930e62641483c718838c2),(84,p 0x10c2835841ab20d51b65728e622394834618830c2),(494,p 0x10c2835841ab1ad5195d728e622394834618830c2),(149,p 0x42d9ad61755120e61a294824418820c2),(85,p 0x426b5a553448398314a24418820c2),(26,p 0x41ce2689e39cc24318818c2)] ?_
  decide +kernel

theorem step19469 : Forces 17 181 12 [1,3,0,10,0,6,0,0,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 10001 [(95,p 0x10a0e69073109cb51b65728e622394834618830c2),(762,p 0x10a0e690730e9ab5195d524e622394834518828c2),(95,p 0x10a0e68f730d98b51755320e61a294824418820c2),(96,p 0x2139cd325ad4555447398294a24418820c2),(95,p 0x4c842018c6)] ?_
  decide +kernel

theorem step38423 : Forces 17 181 13 [1,3,0,10,0,6,0,0,0,8,0,9,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step38424 : Forces 17 181 13 [1,3,12,10,0,6,0,0,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step38425 : Forces 17 181 13 [1,3,0,10,12,6,0,0,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 13 16 18 ?_
  decide +kernel

theorem step38426 : Forces 17 181 13 [1,3,0,10,0,6,12,0,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step38427 : Forces 17 181 13 [1,3,0,10,0,6,0,12,0,8,0,9,0,11,5,2] [] Required := by
  refine priced 10002 [(333,p 0x42835884e5a8c98941728e622414834618830c2),(167,p 0x42835874d5a8c98941528e622414834618830c2),(500,p 0x42735864c5a8b94941320e61e314824418820c2),(167,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step38428 : Forces 17 181 13 [1,3,0,10,0,6,0,0,12,8,0,9,0,11,5,2] [] Required := by
  refine priced 10006 [(78,p 0x4283588505a872d26592ce62a41483c718838c2),(155,p 0x4283587cd5a862d265528e622394834618830c2),(232,p 0x42835874d5a862d25d528e622394834618830c2),(698,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step38429 : Forces 17 181 13 [1,3,0,10,0,6,0,0,0,8,12,9,0,11,5,2] [] Required := by
  refine priced 10005 [(167,p 0x42835841ab20d51b6592ce62641483c718838c2),(500,p 0x42835841ab1cd51965728e622394834618830c2),(166,p 0x1ad6954d11ce61a294824418820c2),(167,p 0x2689e39cc1c318818c2)] ?_
  decide +kernel

theorem step38430 : Forces 17 181 13 [1,3,0,10,0,6,0,0,0,8,0,9,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step19470 : Forces 17 181 12 [1,3,0,10,0,6,0,0,0,8,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step38423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38424⟩, True.intro⟩, step38425⟩, True.intro⟩, step38426⟩, step38427⟩, step38428⟩, True.intro⟩, step38429⟩, True.intro⟩, step38430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8125 : Forces 17 181 11 [1,3,0,10,0,6,0,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19463⟩, True.intro⟩, step19464⟩, True.intro⟩, step19465⟩, step19466⟩, step19467⟩, True.intro⟩, step19468⟩, True.intro⟩, step19469⟩, step19470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8126 : Forces 17 181 11 [1,3,0,0,10,6,0,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(90,p 0x218506b10a0b51b65728e61472913c718838c2),(181,p 0x218506b10a0b51965728e612729134618830c2),(181,p 0x218506b109ab51965528e612728f34618830c2),(91,p 0x218506b0e9ab5195d528e612728f34618830c2),(90,p 0x218506b0d9ab5195d528e612728f34618830c2),(91,p 0x218506b0d9ab5195d524e610728f34518828c2),(181,p 0x109ad68b5acaa278e73091c318818c2),(45,p 0x426b5a2d6b2688e73891c318818c2),(181,p 0x109ad68b5ac9a239ce1c318818c2)] ?_
  decide +kernel

theorem step19471 : Forces 17 181 12 [1,3,0,0,0,6,10,0,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41c520c4cf34618830c2),(4,p 0x218506b109ab5195cb41c520c44f34618830c2),(12,p 0x218506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x2184d6b0c98b51754941c420c3cb24418820c2),(4,p 0x426b5a64b5a8aa2420e3491c318818c2),(2,p 0x426b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step38431 : Forces 17 181 13 [1,3,11,0,0,6,10,0,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step38432 : Forces 17 181 13 [1,3,11,12,0,6,10,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step38433 : Forces 17 181 13 [1,3,11,0,12,6,10,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 5000 [(158,p 0x86141ac4282d46d92d0716830a41489041872083902),(105,p 0x86141ac366ad4657290714830941478e41872083902),(316,p 0x84d6b45ad64c84202108),(158,p 0x74d6b45ad64c84202108),(421,p 0x3a6b5a2d6b264210),(158,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step38434 : Forces 17 181 13 [1,3,11,0,0,6,10,12,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 164 [(3,p 0x86141ac4282d46cc4a0624e2d262a89041872083902),(2,p 0x86141ac4282d46cc4a0624e2d262a88e41872083902),(2,p 0x86141ac3a6ad464b4a0524e29262278c41862083102),(8,p 0x4309cd619316a2a525025271e58841842082102),(1,p 0x2174d6b0c96b51525281a48841842082102),(3,p 0x85b35ac325ad45494a06922106)] ?_
  decide +kernel

theorem step61189 : Forces 17 181 14 [1,3,11,0,0,6,10,0,12,8,0,9,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step61190 : Forces 17 181 14 [1,3,11,13,0,6,10,0,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(111,p 0x430a0d61d356a18b49729071483111ca40c51862883142),(556,p 0x430a0d61d356a18b497290714830f1ca40c51862882942),(111,p 0x430a0d61b356a18b497290714830f1ca40c51862882942),(444,p 0x10b66b5864b5a89908388418314a),(334,p 0x216cd6b0c96b508420294a)] ?_
  decide +kernel

theorem step61191 : Forces 17 181 14 [1,3,11,0,13,6,10,0,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(129,p 0x430a0d621396a1ab4992d0714830a41488e41872083902),(48,p 0x430a0d621396a1ab4992d0714830941478e41862083102),(162,p 0x430a0d621356a18b4992d0714830941478c41862083102),(48,p 0x430a0d621356a18b499290714830941478c41862083102),(16,p 0x430a0d61d356a18b497290714830941478c41862083102),(307,p 0x430a0d61d356a18b497290712830841478c41862083102),(16,p 0x430a0d61b356a18b497290712830841478c41862083102),(903,p 0xf9ad68b5ac4210)] ?_
  decide +kernel

theorem step61192 : Forces 17 181 14 [1,3,11,0,0,6,10,13,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step61193 : Forces 17 181 14 [1,3,11,0,0,6,10,0,12,8,13,9,0,0,5,2] [] Required := by
  refine priced 9997 [(381,p 0x430a0d6106ac735435a9325a0e2d062678e41862083102),(190,p 0x218506b0735635aa2e520e29062278c41862083102),(96,p 0x86135ac2a420e21061e58841842082102),(285,p 0x86135ac2a420e21061a58841842082102),(286,p 0x426b5a21081a2108)] ?_
  decide +kernel

theorem step61194 : Forces 17 181 14 [1,3,11,0,0,6,10,0,12,8,0,9,13,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x42839a41cc3a6ad435692e520e29062278c41852082902),(217,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step61195 : Forces 17 181 14 [1,3,11,0,0,6,10,0,12,8,0,9,0,13,5,2] [] Required := by
  refine collision 8 10 13 16 20 ?_
  decide +kernel

theorem step38435 : Forces 17 181 13 [1,3,11,0,0,6,10,0,12,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61190⟩, step61191⟩, True.intro⟩, True.intro⟩, step61192⟩, True.intro⟩, True.intro⟩, step61193⟩, True.intro⟩, step61194⟩, step61195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38436 : Forces 17 181 13 [1,3,11,0,0,6,10,0,0,8,12,9,0,0,5,2] [] Required := by
  refine priced 10003 [(488,p 0x86141ac20d58e6a8db2620e2d062688e41872083902),(244,p 0x4309ad60d6acba6420e21061a48841842082102),(731,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step38437 : Forces 17 181 13 [1,3,11,0,0,6,10,0,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 9999 [(51,p 0x85073483988505a8db2620e2d062a88e41872083902),(138,p 0x85073483988505a8db25a0e29062688e41872083902),(514,p 0x850734839874d5a8cae520e29062278c41852082902),(223,p 0x85073483986cc5a8baa4a0e21061e58841842082102),(17,p 0xe7385ad64c84202108)] ?_
  decide +kernel

theorem step38438 : Forces 17 181 13 [1,3,11,0,0,6,10,0,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step19472 : Forces 17 181 12 [1,3,11,0,0,6,10,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step38431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38432⟩, step38433⟩, True.intro⟩, True.intro⟩, step38434⟩, step38435⟩, True.intro⟩, step38436⟩, True.intro⟩, step38437⟩, step38438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19473 : Forces 17 181 12 [1,3,0,11,0,6,10,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(237,p 0x10c283588505a8db2620e2d062641483c718838c2),(111,p 0x10c283587cd5a8cae520e290622394834618830c2),(94,p 0x10c283586cd5a8cae520e290622394834618830c2),(593,p 0x10c2735864c5a8baa4a0e21061e314824418820c2),(16,p 0x10ba6b5864c5a8aa6420e21061a294824418820c2),(39,p 0x216cd6b0c96b51544841c294a24418820c2),(16,p 0x2135ad325ad4548420294a24418820c2)] ?_
  decide +kernel

theorem step19474 : Forces 17 181 12 [1,3,0,0,11,6,10,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x10c2835884f5a8db25a0e29061482913c718838c2),(277,p 0x10ba6b582d6b2a99083891c318818c2),(278,p 0x109ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step19475 : Forces 17 181 12 [1,3,0,0,0,6,10,11,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10005 [(116,p 0x10c283588505a8d98940c49c624c55144818840c2),(117,p 0x10c283588505a8d98940c49c624c55144718838c2),(116,p 0x10c283588505a8d98940c49c5a4c55144718838c2),(581,p 0x86139ac3262d454a4a04a4e3cb24418820c2),(117,p 0x86135ac3262d454a4a04a4e3cb24418820c2)] ?_
  decide +kernel

theorem step19476 : Forces 17 181 12 [1,3,0,0,0,6,10,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(133,p 0x10c283588505a86ad264c41c5a0c5513c718838c2),(134,p 0x10c283588505a86ad264c41c5a0c4d13c718838c2),(133,p 0x10c283586cd5a862d25ca41c520c44f34618830c2),(133,p 0x10c283586cd5a862d25ca41c520c3cf34518828c2),(267,p 0x10c283586cc5a862d254a41c4a0c3cd2c418820c2),(400,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step19477 : Forces 17 181 12 [1,3,0,0,0,6,10,0,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 10008 [(556,p 0x10c2835841ab20d51b64c41c5a0c4d13c718838c2),(555,p 0x84d6b499084091c318818c2)] ?_
  decide +kernel

theorem step19478 : Forces 17 181 12 [1,3,0,0,0,6,10,0,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 5001 [(142,p 0x10a0e6907310a0b51b64b41c520c4d13c718838c2),(106,p 0x10a0e690730d9ab5195ca41c520c44f34518828c2),(71,p 0x10a0e690730d9ab51954a41c520c44d2c418820c2),(71,p 0x10a0e690730d9ab51754a41c4a0c3cd2c418820c2),(71,p 0x10a0e690730d98b51754941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step19479 : Forces 17 181 12 [1,3,0,0,0,6,10,0,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 13 15 16 ?_
  decide +kernel

theorem step8127 : Forces 17 181 11 [1,3,0,0,0,6,10,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19472⟩, step19473⟩, step19474⟩, True.intro⟩, True.intro⟩, step19475⟩, step19476⟩, True.intro⟩, step19477⟩, True.intro⟩, step19478⟩, step19479⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
