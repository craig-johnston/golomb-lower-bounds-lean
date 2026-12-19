import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28019 : Forces 17 181 12 [1,3,9,0,0,10,0,0,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51965728e62678c41862083102),(4,p 0x218506b109ab5195d728e62278c41862083102),(12,p 0x218506b0e9ab5195d524e62278c41852082902),(8,p 0x2184d6b0c98b51755320e61e58841842082102),(4,p 0x84d6b4c96b5154511ce61a2108),(2,p 0x84d6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step28020 : Forces 17 181 12 [1,3,9,11,0,10,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8caea9273111ca40c51852882942),(769,p 0x85b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step28021 : Forces 17 181 12 [1,3,9,0,11,10,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(235,p 0x10c283588505a8db2b94730939478e41872083902),(118,p 0x10c2835884e5a8db2a94730939478e41862083102),(118,p 0x10c2835884e5a8cb2a94730839478c41862083102),(235,p 0x10c2835874d5a8caea92730839478c41862083102),(1059,p 0xe7389a239ce)] ?_
  decide +kernel

theorem step86118 : Forces 17 181 15 [1,3,9,0,0,10,11,0,0,8,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step86119 : Forces 17 181 15 [1,3,9,14,0,10,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step86120 : Forces 17 181 15 [1,3,9,0,14,10,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x86141ac4282d46d9310714830a41488e41872083902),(308,p 0x86141ac366ad4657290714830841478c41862083102),(307,p 0x86141ac366ad4655290712830841468a41852082902),(616,p 0x216cd6b0c96b51544841c2108)] ?_
  decide +kernel

theorem step106433 : Forces 17 181 16 [1,3,9,0,0,10,11,14,0,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106434 : Forces 17 181 16 [1,3,9,15,0,10,11,14,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step106435 : Forces 17 181 16 [1,3,9,0,15,10,11,14,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step134008 : Forces 17 181 17 [1,3,9,0,0,10,11,14,15,8,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step134009 : Forces 17 181 17 [1,3,9,16,0,10,11,14,15,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step134010 : Forces 17 181 17 [1,3,9,0,16,10,11,14,15,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step134011 : Forces 17 181 17 [1,3,9,0,0,10,11,14,15,8,16,6,0,0,5,2] [] Required := by
  refine priced 73 [(1,p 0x430a0d6106ac735435a92688e41872083902),(3,p 0x430a0d6106ac6b5435a92678e41862083102),(2,p 0x85b35ac1a48841842082102),(6,p 0x85b35ac162108)] ?_
  decide +kernel

theorem step134012 : Forces 17 181 17 [1,3,9,0,0,10,11,14,15,8,0,6,16,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x10a0e69073109cb50d5a462d02d672678c41862083102),(2,p 0x850734839884d5a86ad231682278c41862083102),(6,p 0x42839a41cc366ad431692268a41852082902),(1,p 0x42839a41cc366ad431691e68a41842082102)] ?_
  decide +kernel

theorem step134013 : Forces 17 181 17 [1,3,9,0,0,10,11,14,15,8,0,6,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step106436 : Forces 17 181 16 [1,3,9,0,0,10,11,14,15,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step134008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134009⟩, step134010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134011⟩, True.intro⟩, step134012⟩, step134013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106437 : Forces 17 181 16 [1,3,9,0,0,10,11,14,0,8,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106438 : Forces 17 181 16 [1,3,9,0,0,10,11,14,0,8,0,6,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step134014 : Forces 17 181 17 [1,3,9,0,0,10,11,14,0,8,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134015 : Forces 17 181 17 [1,3,9,16,0,10,11,14,0,8,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step158973 : Forces 17 181 18 [1,3,9,0,16,10,11,14,0,8,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step158974 : Forces 17 181 18 [1,3,9,17,16,10,11,14,0,8,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step158975 : Forces 17 181 18 [1,3,9,0,16,10,11,14,17,8,0,6,0,15,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step158976 : Forces 17 181 18 [1,3,9,0,16,10,11,14,0,8,17,6,0,15,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step158977 : Forces 17 181 18 [1,3,9,0,16,10,11,14,0,8,0,6,17,15,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step134016 : Forces 17 181 17 [1,3,9,0,16,10,11,14,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158975⟩, True.intro⟩, step158976⟩, True.intro⟩, step158977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158978 : Forces 17 181 18 [1,3,9,0,0,10,11,14,16,8,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d672678c41862083102),(4,p 0x8506b109ab50c5a45ad02d672278c41862083102),(12,p 0x42835874d5a862d22d682278c41852082902),(8,p 0x2135ac3262d42d691e58841842082102),(4,p 0x1ad6992d6a1a2108),(2,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step158979 : Forces 17 181 18 [1,3,9,17,0,10,11,14,16,8,0,6,0,15,5,2] [] Required := by
  refine collision 0 4 7 9 30 ?_
  decide +kernel

theorem step158980 : Forces 17 181 18 [1,3,9,0,17,10,11,14,16,8,0,6,0,15,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step158981 : Forces 17 181 18 [1,3,9,0,0,10,11,14,16,8,17,6,0,15,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step158982 : Forces 17 181 18 [1,3,9,0,0,10,11,14,16,8,0,6,17,15,5,2] [] Required := by
  refine collision 7 10 11 14 38 ?_
  decide +kernel

theorem step134017 : Forces 17 181 17 [1,3,9,0,0,10,11,14,16,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158979⟩, step158980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158981⟩, True.intro⟩, step158982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134018 : Forces 17 181 17 [1,3,9,0,0,10,11,14,0,8,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step134019 : Forces 17 181 17 [1,3,9,0,0,10,11,14,0,8,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step106439 : Forces 17 181 16 [1,3,9,0,0,10,11,14,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step134014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134015⟩, step134016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134017⟩, True.intro⟩, step134018⟩, True.intro⟩, step134019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86121 : Forces 17 181 15 [1,3,9,0,0,10,11,14,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106434⟩, step106435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106436⟩, True.intro⟩, step106437⟩, True.intro⟩, step106438⟩, step106439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106440 : Forces 17 181 16 [1,3,9,0,0,10,11,0,14,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step106441 : Forces 17 181 16 [1,3,9,15,0,10,11,0,14,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step106442 : Forces 17 181 16 [1,3,9,0,15,10,11,0,14,8,0,6,0,0,5,2] [] Required := by
  refine priced 303 [(8,p 0x430a0d621416a1ab499310716830a41488e41872083902),(1,p 0x430a0d621416a1ab499310714830a41478e41872083902),(4,p 0x430a0d61b356a18b497290714830841478c41862083102),(11,p 0x430a0d61b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step134020 : Forces 17 181 17 [1,3,9,0,0,10,11,15,14,8,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step134021 : Forces 17 181 17 [1,3,9,16,0,10,11,15,14,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step134022 : Forces 17 181 17 [1,3,9,0,16,10,11,15,14,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step134023 : Forces 17 181 17 [1,3,9,0,0,10,11,15,14,8,16,6,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step134024 : Forces 17 181 17 [1,3,9,0,0,10,11,15,14,8,0,6,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step134025 : Forces 17 181 17 [1,3,9,0,0,10,11,15,14,8,0,6,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step106443 : Forces 17 181 16 [1,3,9,0,0,10,11,15,14,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step134020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134021⟩, step134022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134023⟩, True.intro⟩, step134024⟩, step134025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106444 : Forces 17 181 16 [1,3,9,0,0,10,11,0,14,8,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106445 : Forces 17 181 16 [1,3,9,0,0,10,11,0,14,8,0,6,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step106446 : Forces 17 181 16 [1,3,9,0,0,10,11,0,14,8,0,6,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step86122 : Forces 17 181 15 [1,3,9,0,0,10,11,0,14,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106441⟩, step106442⟩, True.intro⟩, True.intro⟩, step106443⟩, True.intro⟩, True.intro⟩, step106444⟩, True.intro⟩, step106445⟩, step106446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86123 : Forces 17 181 15 [1,3,9,0,0,10,11,0,0,8,14,6,0,0,5,2] [] Required := by
  refine priced 9996 [(38,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(379,p 0x86141ac20d5906a8db2620e2d062678e41872083902),(38,p 0x86141ac20d58e6a8db2620e29062678e41872083902),(76,p 0x86141ac20d58d6a8db25a0e29062278e41872083902),(228,p 0x216cd6b0aa6420e21061a48841842082102),(266,p 0x10b66b584d12107162108),(284,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step86124 : Forces 17 181 15 [1,3,9,0,0,10,11,0,0,8,0,6,14,0,5,2] [] Required := by
  refine priced 73 [(1,p 0x850734839884e5a8db25a0e29062278c41862083102),(3,p 0x850734839874d5a8cae520e25062278c41852082902),(3,p 0x850734839874d5a8caa520e25062268a41852082902),(2,p 0x264210)] ?_
  decide +kernel

theorem step86125 : Forces 17 181 15 [1,3,9,0,0,10,11,0,0,8,0,6,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step70397 : Forces 17 181 14 [1,3,9,0,0,10,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step86118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86119⟩, step86120⟩, True.intro⟩, True.intro⟩, step86121⟩, step86122⟩, True.intro⟩, step86123⟩, True.intro⟩, step86124⟩, step86125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51059 : Forces 17 181 13 [1,3,9,0,0,10,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step70397
  decide +kernel

theorem step28022 : Forces 17 181 12 [1,3,9,0,0,10,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step51059
  decide +kernel

theorem step86126 : Forces 17 181 15 [1,3,9,0,0,10,0,11,0,8,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step86127 : Forces 17 181 15 [1,3,9,14,0,10,0,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step86128 : Forces 17 181 15 [1,3,9,0,14,10,0,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x86141ac426ad464c4a0a94730939478c41862083102),(1,p 0xe73839ce)] ?_
  decide +kernel

theorem step106447 : Forces 17 181 16 [1,3,9,0,0,10,14,11,0,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106448 : Forces 17 181 16 [1,3,9,15,0,10,14,11,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step106449 : Forces 17 181 16 [1,3,9,0,15,10,14,11,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step106450 : Forces 17 181 16 [1,3,9,0,0,10,14,11,15,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0e9ab50c5a462d02d672278c41862083102),(2,p 0x10c283586cd5a862d22d682268a41852082902),(1,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step106451 : Forces 17 181 16 [1,3,9,0,0,10,14,11,0,8,15,6,0,0,5,2] [] Required := by
  refine priced 99 [(3,p 0x430a0d6106ac83546cc4a0624e2d262688e41872083902),(1,p 0x430a0d6106ac7b546cc4a05a4e29262278e41862083102),(1,p 0x430a0d6106ac735464c4a0524e29262278c41862083102),(4,p 0x42d9ad61525281a48841842082102),(5,p 0x10b66b5829291a2108)] ?_
  decide +kernel

theorem step106452 : Forces 17 181 16 [1,3,9,0,0,10,14,11,0,8,0,6,15,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x42839a41cc4272d46cc4a0524e29262278c41862083102),(645,p 0x42839a41cc366ad464a4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step134026 : Forces 17 181 17 [1,3,9,0,0,10,14,11,0,8,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134027 : Forces 17 181 17 [1,3,9,16,0,10,14,11,0,8,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step158983 : Forces 17 181 18 [1,3,9,0,16,10,14,11,0,8,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step158984 : Forces 17 181 18 [1,3,9,17,16,10,14,11,0,8,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step158985 : Forces 17 181 18 [1,3,9,0,16,10,14,11,17,8,0,6,0,15,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step158986 : Forces 17 181 18 [1,3,9,0,16,10,14,11,0,8,17,6,0,15,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step158987 : Forces 17 181 18 [1,3,9,0,16,10,14,11,0,8,0,6,17,15,5,2] [] Required := by
  refine priced 40 [(1,p 0x109cb519312814938a49878c41862083102),(1,p 0xe9ab5192d2814938949868a41852082902),(2,p 0xd9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step134028 : Forces 17 181 17 [1,3,9,0,16,10,14,11,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158985⟩, True.intro⟩, step158986⟩, True.intro⟩, step158987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134029 : Forces 17 181 17 [1,3,9,0,0,10,14,11,16,8,0,6,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step134030 : Forces 17 181 17 [1,3,9,0,0,10,14,11,0,8,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step134031 : Forces 17 181 17 [1,3,9,0,0,10,14,11,0,8,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step106453 : Forces 17 181 16 [1,3,9,0,0,10,14,11,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step134026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134027⟩, step134028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134029⟩, True.intro⟩, step134030⟩, True.intro⟩, step134031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86129 : Forces 17 181 15 [1,3,9,0,0,10,14,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106448⟩, step106449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106450⟩, True.intro⟩, step106451⟩, True.intro⟩, step106452⟩, step106453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86130 : Forces 17 181 15 [1,3,9,0,0,10,0,11,14,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x86141ac3e6ad4316918b41528e62268c41862083102),(834,p 0xe73839ce)] ?_
  decide +kernel

theorem step86131 : Forces 17 181 15 [1,3,9,0,0,10,0,11,0,8,14,6,0,0,5,2] [] Required := by
  refine priced 147 [(1,p 0x86141ac20d58e6a8d98941728e62678c41862083102),(2,p 0x86141ac20d58e6a8d98941728e62278c41862083102),(1,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(6,p 0x86141ac20d58d6a8c98941528e62278c41862083102),(3,p 0x216cd6b0a9294111ce61a48841842082102),(5,p 0x2135ad1494911ce61a2108)] ?_
  decide +kernel

theorem step86132 : Forces 17 181 15 [1,3,9,0,0,10,0,11,0,8,0,6,14,0,5,2] [] Required := by
  refine priced 10006 [(312,p 0x850734839884d5a8c98941528e62278c41862083102),(1,p 0x850734839884d5a8c98941528e62268c41862083102),(312,p 0x850734839874d5a8c96941524e62268c41852082902),(313,p 0x850734839874d5a8c94941524e62268a41852082902)] ?_
  decide +kernel

theorem step106454 : Forces 17 181 16 [1,3,9,0,0,10,0,11,0,8,0,6,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step106455 : Forces 17 181 16 [1,3,9,15,0,10,0,11,0,8,0,6,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step106456 : Forces 17 181 16 [1,3,9,0,15,10,0,11,0,8,0,6,0,14,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac4272d464c4a0a94730839478c41862083102),(435,p 0x2141ac3a6ad464c4a0a94730839468c41862083102),(218,p 0x2141ac366ad464b4a0a92730839468a41852082902),(217,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step134032 : Forces 17 181 17 [1,3,9,0,0,10,15,11,0,8,0,6,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134033 : Forces 17 181 17 [1,3,9,16,0,10,15,11,0,8,0,6,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step134034 : Forces 17 181 17 [1,3,9,0,16,10,15,11,0,8,0,6,0,14,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step134035 : Forces 17 181 17 [1,3,9,0,0,10,15,11,16,8,0,6,0,14,5,2] [] Required := by
  refine priced 10001 [(286,p 0x42835874d5a862d231682278c41862083102),(571,p 0x4283586cd5a862d22d682268a41852082902),(572,p 0x366b5864b5a86922106)] ?_
  decide +kernel

theorem step134036 : Forces 17 181 17 [1,3,9,0,0,10,15,11,0,8,16,6,0,14,5,2] [] Required := by
  refine priced 10006 [(556,p 0x10a0d6106ac735464c4a0524e29262278c41862083102),(277,p 0xd9ad61525281a48841842082102),(834,p 0x366b585494a06922106)] ?_
  decide +kernel

theorem step134037 : Forces 17 181 17 [1,3,9,0,0,10,15,11,0,8,0,6,16,14,5,2] [] Required := by
  refine collision 5 8 11 14 36 ?_
  decide +kernel

theorem step106457 : Forces 17 181 16 [1,3,9,0,0,10,15,11,0,8,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step134032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134033⟩, step134034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134035⟩, True.intro⟩, step134036⟩, True.intro⟩, step134037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106458 : Forces 17 181 16 [1,3,9,0,0,10,0,11,15,8,0,6,0,14,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad4316918b41528e62268c41862083102)] ?_
  decide +kernel

theorem step106459 : Forces 17 181 16 [1,3,9,0,0,10,0,11,0,8,15,6,0,14,5,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step106460 : Forces 17 181 16 [1,3,9,0,0,10,0,11,0,8,0,6,15,14,5,2] [] Required := by
  refine collision 11 13 13 16 21 ?_
  decide +kernel

theorem step86133 : Forces 17 181 15 [1,3,9,0,0,10,0,11,0,8,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step106454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106455⟩, step106456⟩, True.intro⟩, step106457⟩, True.intro⟩, step106458⟩, True.intro⟩, step106459⟩, True.intro⟩, step106460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70398 : Forces 17 181 14 [1,3,9,0,0,10,0,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step86126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86127⟩, step86128⟩, True.intro⟩, step86129⟩, True.intro⟩, step86130⟩, True.intro⟩, step86131⟩, True.intro⟩, step86132⟩, step86133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51060 : Forces 17 181 13 [1,3,9,0,0,10,0,11,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step70398
  decide +kernel

theorem step28023 : Forces 17 181 12 [1,3,9,0,0,10,0,11,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step51060
  decide +kernel

theorem step28024 : Forces 17 181 12 [1,3,9,0,0,10,0,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(278,p 0x10c283587cd5a86ad265528e62278c41862083102),(278,p 0x10c2835874d5a862d265528e62278c41862083102),(277,p 0x10c283586cd5a862d25d524e61e68a41852082902),(278,p 0x85b35ac325ad44d11ce61a2108),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step28025 : Forces 17 181 12 [1,3,9,0,0,10,0,0,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835839ab1ad5195d524e62278c41852082902),(769,p 0x10b66b585534473986922106)] ?_
  decide +kernel

theorem step28026 : Forces 17 181 12 [1,3,9,0,0,10,0,0,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 204 [(1,p 0x10a0e6907310a0b51b6d92ce62688e41872083902),(14,p 0x10a0e690730e9ab5195d524e62278c41852082902),(4,p 0x10a0e690730e9ab51955524e62268a41842082102),(1,p 0x10a0e690730d9ab51755320e61e58841842082102),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step28027 : Forces 17 181 12 [1,3,9,0,0,10,0,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step11256 : Forces 17 181 11 [1,3,9,0,0,10,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28020⟩, step28021⟩, True.intro⟩, step28022⟩, step28023⟩, step28024⟩, True.intro⟩, step28025⟩, True.intro⟩, step28026⟩, step28027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28028 : Forces 17 181 12 [1,3,9,0,0,0,10,0,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step28029 : Forces 17 181 12 [1,3,9,11,0,0,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step28030 : Forces 17 181 12 [1,3,9,0,11,0,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(49,p 0x10c283588505a8db2620e54a31488e41872083902),(145,p 0x10c283588505a8db2620e54931488e41872083902),(49,p 0x10c2835884e5a8db2620e54931488e41872083902),(48,p 0x10c2835874d5a8cae520e4c831478c41862083102),(194,p 0x10c283586cd5a8caa520e4c831468a41852082902),(389,p 0x10c283586cc5a8caa520e44831468a41852082902),(728,p 0xe7385ad64c8420318c)] ?_
  decide +kernel

theorem step86134 : Forces 17 181 15 [1,3,9,0,0,11,10,0,0,8,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step86135 : Forces 17 181 15 [1,3,9,14,0,11,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step86136 : Forces 17 181 15 [1,3,9,0,14,11,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x86141ac4282d46d9310714830a41488e41872083902),(308,p 0x86141ac366ad4657290714830841478c41862083102),(307,p 0x86141ac366ad4655290712830841468a41852082902),(616,p 0x216cd6b0c96b51544841c2108)] ?_
  decide +kernel

theorem step106461 : Forces 17 181 16 [1,3,9,0,0,11,10,14,0,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106462 : Forces 17 181 16 [1,3,9,15,0,11,10,14,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step106463 : Forces 17 181 16 [1,3,9,0,15,11,10,14,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0x430a0d6213d6a366250312714930a49488e41872083902),(384,p 0x218506b0d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step134038 : Forces 17 181 17 [1,3,9,0,0,11,10,14,15,8,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step134039 : Forces 17 181 17 [1,3,9,16,0,11,10,14,15,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step134040 : Forces 17 181 17 [1,3,9,0,16,11,10,14,15,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step134041 : Forces 17 181 17 [1,3,9,0,0,11,10,14,15,8,16,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step134042 : Forces 17 181 17 [1,3,9,0,0,11,10,14,15,8,0,6,16,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x10a0e69073109cb50d5a462d02d672678c41862083102),(2,p 0x850734839884d5a86ad231682278c41862083102),(6,p 0x42839a41cc366ad431692268a41852082902),(1,p 0x42839a41cc366ad431691e68a41842082102)] ?_
  decide +kernel

theorem step134043 : Forces 17 181 17 [1,3,9,0,0,11,10,14,15,8,0,6,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step106464 : Forces 17 181 16 [1,3,9,0,0,11,10,14,15,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step134038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134039⟩, step134040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134041⟩, True.intro⟩, step134042⟩, step134043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106465 : Forces 17 181 16 [1,3,9,0,0,11,10,14,0,8,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106466 : Forces 17 181 16 [1,3,9,0,0,11,10,14,0,8,0,6,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step134044 : Forces 17 181 17 [1,3,9,0,0,11,10,14,0,8,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134045 : Forces 17 181 17 [1,3,9,16,0,11,10,14,0,8,0,6,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x1b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step158988 : Forces 17 181 18 [1,3,9,0,16,11,10,14,0,8,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step158989 : Forces 17 181 18 [1,3,9,17,16,11,10,14,0,8,0,6,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step172857 : Forces 17 181 19 [1,3,9,0,16,11,10,14,17,8,0,6,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172858 : Forces 17 181 19 [1,3,9,18,16,11,10,14,17,8,0,6,0,15,5,2] [] Required := by
  refine collision 0 4 7 9 31 ?_
  decide +kernel

theorem step172859 : Forces 17 181 19 [1,3,9,0,16,11,10,14,17,8,18,6,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step172860 : Forces 17 181 19 [1,3,9,0,16,11,10,14,17,8,0,6,18,15,5,2] [] Required := by
  refine collision 7 10 11 14 39 ?_
  decide +kernel

theorem step158990 : Forces 17 181 18 [1,3,9,0,16,11,10,14,17,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step172857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172859⟩, True.intro⟩, step172860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158991 : Forces 17 181 18 [1,3,9,0,16,11,10,14,0,8,17,6,0,15,5,2] [] Required := by
  refine priced 17 [(1,p 0x8506b0835641aa366250312714930a49488e41872083902)] ?_
  decide +kernel

theorem step158992 : Forces 17 181 18 [1,3,9,0,16,11,10,14,0,8,0,6,17,15,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step134046 : Forces 17 181 17 [1,3,9,0,16,11,10,14,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158990⟩, True.intro⟩, step158991⟩, True.intro⟩, step158992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134047 : Forces 17 181 17 [1,3,9,0,0,11,10,14,16,8,0,6,0,15,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step134048 : Forces 17 181 17 [1,3,9,0,0,11,10,14,0,8,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step134049 : Forces 17 181 17 [1,3,9,0,0,11,10,14,0,8,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step106467 : Forces 17 181 16 [1,3,9,0,0,11,10,14,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step134044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134045⟩, step134046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134047⟩, True.intro⟩, step134048⟩, True.intro⟩, step134049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86137 : Forces 17 181 15 [1,3,9,0,0,11,10,14,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106462⟩, step106463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106464⟩, True.intro⟩, step106465⟩, True.intro⟩, step106466⟩, step106467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106468 : Forces 17 181 16 [1,3,9,0,0,11,10,0,14,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step106469 : Forces 17 181 16 [1,3,9,15,0,11,10,0,14,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step106470 : Forces 17 181 16 [1,3,9,0,15,11,10,0,14,8,0,6,0,0,5,2] [] Required := by
  refine priced 303 [(8,p 0x430a0d621416a1ab499310716830a41488e41872083902),(1,p 0x430a0d621416a1ab499310714830a41478e41872083902),(4,p 0x430a0d61b356a18b497290714830841478c41862083102),(11,p 0x430a0d61b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step134050 : Forces 17 181 17 [1,3,9,0,0,11,10,15,14,8,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step134051 : Forces 17 181 17 [1,3,9,16,0,11,10,15,14,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step134052 : Forces 17 181 17 [1,3,9,0,16,11,10,15,14,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step134053 : Forces 17 181 17 [1,3,9,0,0,11,10,15,14,8,16,6,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step134054 : Forces 17 181 17 [1,3,9,0,0,11,10,15,14,8,0,6,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step134055 : Forces 17 181 17 [1,3,9,0,0,11,10,15,14,8,0,6,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step106471 : Forces 17 181 16 [1,3,9,0,0,11,10,15,14,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step134050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134051⟩, step134052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134053⟩, True.intro⟩, step134054⟩, step134055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106472 : Forces 17 181 16 [1,3,9,0,0,11,10,0,14,8,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106473 : Forces 17 181 16 [1,3,9,0,0,11,10,0,14,8,0,6,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step106474 : Forces 17 181 16 [1,3,9,0,0,11,10,0,14,8,0,6,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step86138 : Forces 17 181 15 [1,3,9,0,0,11,10,0,14,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106469⟩, step106470⟩, True.intro⟩, True.intro⟩, step106471⟩, True.intro⟩, True.intro⟩, step106472⟩, True.intro⟩, step106473⟩, step106474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86139 : Forces 17 181 15 [1,3,9,0,0,11,10,0,0,8,14,6,0,0,5,2] [] Required := by
  refine priced 9996 [(38,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(379,p 0x86141ac20d5906a8db2620e2d062678e41872083902),(38,p 0x86141ac20d58e6a8db2620e29062678e41872083902),(76,p 0x86141ac20d58d6a8db25a0e29062278e41872083902),(228,p 0x216cd6b0aa6420e21061a48841842082102),(266,p 0x10b66b584d12107162108),(284,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step86140 : Forces 17 181 15 [1,3,9,0,0,11,10,0,0,8,0,6,14,0,5,2] [] Required := by
  refine priced 73 [(1,p 0x850734839884e5a8db25a0e29062278c41862083102),(3,p 0x850734839874d5a8cae520e25062278c41852082902),(3,p 0x850734839874d5a8caa520e25062268a41852082902),(2,p 0x264210)] ?_
  decide +kernel

theorem step86141 : Forces 17 181 15 [1,3,9,0,0,11,10,0,0,8,0,6,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step70399 : Forces 17 181 14 [1,3,9,0,0,11,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step86134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86135⟩, step86136⟩, True.intro⟩, True.intro⟩, step86137⟩, step86138⟩, True.intro⟩, step86139⟩, True.intro⟩, step86140⟩, step86141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51061 : Forces 17 181 13 [1,3,9,0,0,11,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step70399
  decide +kernel

theorem step28031 : Forces 17 181 12 [1,3,9,0,0,11,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step51061
  decide +kernel

theorem step86142 : Forces 17 181 15 [1,3,9,0,0,0,10,11,0,8,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step86143 : Forces 17 181 15 [1,3,9,14,0,0,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step86144 : Forces 17 181 15 [1,3,9,0,14,0,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9995 [(169,p 0x86141ac4282d46cc4a0624e54931488e41872083902),(85,p 0x86141ac366ad464b4a0524e4c831478c41852082902),(593,p 0x86141ac366ad464b4a0524e4c831468a41852082902),(170,p 0x42d9ad619316a2a4a503c631458841842082102),(847,p 0xe738318c)] ?_
  decide +kernel

theorem step106475 : Forces 17 181 16 [1,3,9,0,0,14,10,11,0,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106476 : Forces 17 181 16 [1,3,9,15,0,14,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step134056 : Forces 17 181 17 [1,3,9,0,15,14,10,11,0,8,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step134057 : Forces 17 181 17 [1,3,9,16,15,14,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step134058 : Forces 17 181 17 [1,3,9,0,15,14,10,11,16,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step134059 : Forces 17 181 17 [1,3,9,0,15,14,10,11,0,8,16,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step134060 : Forces 17 181 17 [1,3,9,0,15,14,10,11,0,8,0,6,16,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0e69073109cb51b312814938a49878c41862083102),(645,p 0x10a0e690730d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step134061 : Forces 17 181 17 [1,3,9,0,15,14,10,11,0,8,0,6,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step106477 : Forces 17 181 16 [1,3,9,0,15,14,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step134056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134058⟩, True.intro⟩, step134059⟩, True.intro⟩, step134060⟩, step134061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106478 : Forces 17 181 16 [1,3,9,0,0,14,10,11,15,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0e9ab50c5a462d02d672278c41862083102),(2,p 0x10c283586cd5a862d22d682268a41852082902),(1,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step106479 : Forces 17 181 16 [1,3,9,0,0,14,10,11,0,8,15,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step106480 : Forces 17 181 16 [1,3,9,0,0,14,10,11,0,8,0,6,15,0,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step134062 : Forces 17 181 17 [1,3,9,0,0,14,10,11,0,8,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134063 : Forces 17 181 17 [1,3,9,16,0,14,10,11,0,8,0,6,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x1b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step158993 : Forces 17 181 18 [1,3,9,0,16,14,10,11,0,8,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step158994 : Forces 17 181 18 [1,3,9,17,16,14,10,11,0,8,0,6,0,15,5,2] [] Required := by
  refine collision 0 4 4 6 30 ?_
  decide +kernel

theorem step158995 : Forces 17 181 18 [1,3,9,0,16,14,10,11,17,8,0,6,0,15,5,2] [] Required := by
  refine priced 5001 [(435,p 0x10a0d61b356a18b48b5a068a41852082902),(217,p 0x3a6b5864c5a858841842082102)] ?_
  decide +kernel

theorem step172861 : Forces 17 181 19 [1,3,9,0,16,14,10,11,0,8,17,6,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172862 : Forces 17 181 19 [1,3,9,18,16,14,10,11,0,8,17,6,0,15,5,2] [] Required := by
  refine collision 0 4 9 12 31 ?_
  decide +kernel

theorem step172863 : Forces 17 181 19 [1,3,9,0,16,14,10,11,18,8,17,6,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b42108)] ?_
  decide +kernel

theorem step172864 : Forces 17 181 19 [1,3,9,0,16,14,10,11,0,8,17,6,18,15,5,2] [] Required := by
  refine collision 4 7 12 16 40 ?_
  decide +kernel

theorem step158996 : Forces 17 181 18 [1,3,9,0,16,14,10,11,0,8,17,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step172861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158997 : Forces 17 181 18 [1,3,9,0,16,14,10,11,0,8,0,6,17,15,5,2] [] Required := by
  refine priced 40 [(1,p 0x109cb519312814938a49878c41862083102),(1,p 0xe9ab5192d2814938949868a41852082902),(2,p 0xd9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step134064 : Forces 17 181 17 [1,3,9,0,16,14,10,11,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158995⟩, True.intro⟩, step158996⟩, True.intro⟩, step158997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134065 : Forces 17 181 17 [1,3,9,0,0,14,10,11,16,8,0,6,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step134066 : Forces 17 181 17 [1,3,9,0,0,14,10,11,0,8,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step134067 : Forces 17 181 17 [1,3,9,0,0,14,10,11,0,8,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step106481 : Forces 17 181 16 [1,3,9,0,0,14,10,11,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step134062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134063⟩, step134064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134065⟩, True.intro⟩, step134066⟩, True.intro⟩, step134067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86145 : Forces 17 181 15 [1,3,9,0,0,14,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106476⟩, step106477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106478⟩, True.intro⟩, step106479⟩, True.intro⟩, step106480⟩, step106481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86146 : Forces 17 181 15 [1,3,9,0,0,0,10,11,14,8,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(732,p 0x430a0d61b356a18b48b5a09a268a41852082902),(244,p 0x430a0d61b316a18b48b5a09a268a41852082902),(244,p 0x10b66b5864c5a889a58841842082102),(487,p 0x739c2d6b1a294a)] ?_
  decide +kernel

theorem step86147 : Forces 17 181 15 [1,3,9,0,0,0,10,11,0,8,14,6,0,0,5,2] [] Required := by
  refine priced 10003 [(244,p 0x86141ac20d58f6a8d98940c49caa688e41872083902),(122,p 0x86141ac1cd58d6a8c96940a49c9a268c41852082902),(366,p 0x86141ac1ad58d6a8c96940a49c9a268a41852082902),(122,p 0x10b66b585494a089a48841842082102),(853,p 0xf9ad6894a46962108)] ?_
  decide +kernel

theorem step86148 : Forces 17 181 15 [1,3,9,0,0,0,10,11,0,8,0,6,14,0,5,2] [] Required := by
  refine priced 41 [(1,p 0x85073483987cd5a8c96940a49c9a278c41852082902),(2,p 0x850734839874d5a8c96940a49c9a278c41852082902),(1,p 0x850734839874d5a8c96940a49c9a258a41852082902)] ?_
  decide +kernel

theorem step86149 : Forces 17 181 15 [1,3,9,0,0,0,10,11,0,8,0,6,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step70400 : Forces 17 181 14 [1,3,9,0,0,0,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step86142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86143⟩, step86144⟩, step86145⟩, True.intro⟩, True.intro⟩, step86146⟩, True.intro⟩, step86147⟩, True.intro⟩, step86148⟩, step86149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51062 : Forces 17 181 13 [1,3,9,0,0,0,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step70400
  decide +kernel

theorem step28032 : Forces 17 181 12 [1,3,9,0,0,0,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step51062
  decide +kernel

theorem step28033 : Forces 17 181 12 [1,3,9,0,0,0,10,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(149,p 0x10c2835884e5a86ad264c41caa678e41872083902),(373,p 0x10c283586cd5a862d25ca41c9a268a41852082902),(224,p 0x10c283586cd5a862d25ca41c99e68a41852082902),(150,p 0x10c283586cc5a862d25ca41c99e68a41852082902),(223,p 0x85b35ac3262d44c841c79a48841842082102),(672,p 0x39ce1a294a),(522,p 0x318c)] ?_
  decide +kernel

theorem step28034 : Forces 17 181 12 [1,3,9,0,0,0,10,0,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 9999 [(340,p 0x10c2835841ab20d51b64c41cba688e41872083902),(171,p 0x10c2835839ab1ad5195ca41c9a278c41852082902),(170,p 0x10c2835835ab1ad5195ca41c99e68a41852082902),(85,p 0x42d9ad6174c841c79648841842082102),(468,p 0x426b5a4c84206962108)] ?_
  decide +kernel

theorem step28035 : Forces 17 181 12 [1,3,9,0,0,0,10,0,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 10002 [(35,p 0x10a0e690730e9ab51b5ca41c9a278c41852082902),(810,p 0x10a0e690730e9ab5195ca41c9a278c41852082902),(35,p 0x10a0e690730e9ab5195ca41c9a258841842082102),(35,p 0x10a0e690730d98b51754a41c9a258841842082102),(36,p 0x10a0e690730d98b51754a41c99e58841842082102),(176,p 0x10738c96b51544841c7962108),(35,p 0x39ce16b59321081a294a),(176,p 0x5ad64c8420318c),(35,p 0x4c8420318c)] ?_
  decide +kernel

theorem step28036 : Forces 17 181 12 [1,3,9,0,0,0,10,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step11257 : Forces 17 181 11 [1,3,9,0,0,0,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28029⟩, step28030⟩, step28031⟩, True.intro⟩, step28032⟩, step28033⟩, True.intro⟩, step28034⟩, True.intro⟩, step28035⟩, step28036⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
