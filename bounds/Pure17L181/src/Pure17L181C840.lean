import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step50393 : Forces 17 181 13 [1,3,0,0,0,8,0,0,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step50394 : Forces 17 181 13 [1,3,12,0,0,8,0,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step69786 : Forces 17 181 14 [1,3,0,12,0,8,0,0,11,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step69787 : Forces 17 181 14 [1,3,13,12,0,8,0,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step69788 : Forces 17 181 14 [1,3,0,12,13,8,0,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step69789 : Forces 17 181 14 [1,3,0,12,0,8,13,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step69790 : Forces 17 181 14 [1,3,0,12,0,8,0,13,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step69791 : Forces 17 181 14 [1,3,0,12,0,8,0,0,11,10,13,6,0,9,5,2] [] Required := by
  refine priced 10004 [(55,p 0x2141ac20d5906a8735265930e62641483c718838c2),(248,p 0x2141ac20d58e6a86b5265728e626394834618830c2),(138,p 0x2141ac20d58e6a86b5265728e622394834618830c2),(248,p 0x10a0d6106ac6b5465728e622394834618830c2),(523,p 0x113c7398294a1c318818c2)] ?_
  decide +kernel

theorem step69792 : Forces 17 181 14 [1,3,0,12,0,8,0,0,11,10,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step50395 : Forces 17 181 13 [1,3,0,12,0,8,0,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69787⟩, True.intro⟩, step69788⟩, True.intro⟩, step69789⟩, step69790⟩, True.intro⟩, True.intro⟩, step69791⟩, True.intro⟩, step69792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50396 : Forces 17 181 13 [1,3,0,0,12,8,0,0,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a862d265728e612728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step69793 : Forces 17 181 14 [1,3,0,0,0,8,12,0,11,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step69794 : Forces 17 181 14 [1,3,13,0,0,8,12,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step106110 : Forces 17 181 16 [1,3,0,13,0,8,12,0,11,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106111 : Forces 17 181 16 [1,3,15,13,0,8,12,0,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(455,p 0x10a0d621356a18b49929071483111ca40c51862883142),(454,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(909,p 0xb5ac4210)] ?_
  decide +kernel

theorem step106112 : Forces 17 181 16 [1,3,0,13,15,8,12,0,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 102 [(4,p 0x10a0d621396a1ab4992d0714830941442083c718838c2),(1,p 0x8506b0e9ab50c5a4b94838a4184a0a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step106113 : Forces 17 181 16 [1,3,0,13,0,8,12,15,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(141,p 0x10a0d621416a1ab48c5a062ce31662a49483c718838c2),(469,p 0x4283586cc5a862d22d682239482c518828c2),(423,p 0x2141ac3262d431691e314824418820c2),(375,p 0xc5ac294a1c318818c2)] ?_
  decide +kernel

theorem step106114 : Forces 17 181 16 [1,3,0,13,0,8,12,0,11,10,15,6,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step106115 : Forces 17 181 16 [1,3,0,13,0,8,12,0,11,10,0,6,15,9,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step85913 : Forces 17 181 15 [1,3,0,13,0,8,12,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106111⟩, True.intro⟩, step106112⟩, True.intro⟩, True.intro⟩, step106113⟩, True.intro⟩, True.intro⟩, step106114⟩, True.intro⟩, step106115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69795 : Forces 17 181 14 [1,3,0,13,0,8,12,0,11,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85913
  decide +kernel

theorem step69796 : Forces 17 181 14 [1,3,0,0,13,8,12,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step69797 : Forces 17 181 14 [1,3,0,0,0,8,12,13,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step69798 : Forces 17 181 14 [1,3,0,0,0,8,12,0,11,10,13,6,0,9,5,2] [] Required := by
  refine priced 9999 [(196,p 0x2141ac20d5906a883526cc41c620c4d13c718838c2),(392,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(785,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step69799 : Forces 17 181 14 [1,3,0,0,0,8,12,0,11,10,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step50397 : Forces 17 181 13 [1,3,0,0,0,8,12,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69794⟩, step69795⟩, step69796⟩, True.intro⟩, True.intro⟩, step69797⟩, True.intro⟩, True.intro⟩, step69798⟩, True.intro⟩, step69799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50398 : Forces 17 181 13 [1,3,0,0,0,8,0,12,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(266,p 0x42835884d5a862d231682e51cc4cf34618830c2),(160,p 0x42835874d5a862d231682a51cc44f34618830c2),(53,p 0x4283586cc5a862d231682a51cc44d2c518828c2),(212,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(266,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(213,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step50399 : Forces 17 181 13 [1,3,0,0,0,8,0,0,11,10,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(128,p 0x42835841ab20d5106a4db261cc4d13c718838c2),(385,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(128,p 0x2141ac20d58d6a8bae51cc44f34618830c2),(641,p 0x35ad2239ce2c91c318818c2),(256,p 0x739c2108)] ?_
  decide +kernel

theorem step50400 : Forces 17 181 13 [1,3,0,0,0,8,0,0,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step27575 : Forces 17 181 12 [1,3,0,0,0,8,0,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step50393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50394⟩, step50395⟩, step50396⟩, True.intro⟩, step50397⟩, step50398⟩, True.intro⟩, True.intro⟩, step50399⟩, True.intro⟩, step50400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27576 : Forces 17 181 12 [1,3,0,0,0,8,0,0,0,10,11,6,0,9,5,2] [] Required := by
  refine priced 10003 [(222,p 0x8506b0835641aa32cae51cc4d134618830c2),(222,p 0x8506b0835641aa32cae51cc45134618830c2),(223,p 0x8506b0835635aa32cae51cc44f34618830c2),(666,p 0x2689e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step27577 : Forces 17 181 12 [1,3,0,0,0,8,0,0,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11101 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 10 12 13 16 16 ?_
  decide +kernel

theorem step11102 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 11 13 13 16 16 ?_
  decide +kernel

theorem step3838 : Forces 17 181 10 [1,3,0,0,0,0,8,0,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x86141ac42db2c9683954cf34618830c2),(4,p 0x86141ac42db2b96839544f34618830c2),(12,p 0x86141ac3adb2b94839344f34518828c2),(8,p 0x86135ac32caea9283913cb24418820c2),(4,p 0x2135ad32baa890838f3491c318818c2),(2,p 0x84d6b4baa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11103 : Forces 17 181 11 [1,3,9,0,0,0,8,0,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d6216d964b41caa678c41862083102),(4,p 0x430a0d6216d95cb41caa278c41862083102),(12,p 0x430a0d61d6d95ca41c9a278c41852082902),(8,p 0x4309ad61965754941c89e58841842082102),(4,p 0x109ad6995d544841c79a2108),(2,p 0x426b5a5d54c84206962108)] ?_
  decide +kernel

theorem step11104 : Forces 17 181 11 [1,3,9,10,0,0,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x218506b0eb6cae520e4d11ca40c51852882942),(769,p 0x10b66b5865755321071e314a)] ?_
  decide +kernel

theorem step11105 : Forces 17 181 11 [1,3,9,0,10,0,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(219,p 0x218506b10badb2620e54931488e41872083902),(88,p 0x218506b0fb6cae520e4c831478c41862083102),(263,p 0x218506b0eb6caa520e4c831468a41852082902),(307,p 0x218506b0db2caa520e44831468a41852082902),(746,p 0x739c5d54c8420318c),(44,p 0x39ce2eaa64210)] ?_
  decide +kernel

theorem step27578 : Forces 17 181 12 [1,3,9,0,0,10,8,0,0,0,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6cb25a0e29062678c41862083102),(4,p 0x218506b10b6cae5a0e29062278c41862083102),(12,p 0x218506b0eb6cae520e25062278c41852082902),(8,p 0x2184d6b0cb2baa4a0e21061e58841842082102),(4,p 0x426b5a65755121071a2108),(2,p 0x109ad6975532108162108)] ?_
  decide +kernel

theorem step27579 : Forces 17 181 12 [1,3,9,11,0,10,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b65729071283111ca40c51852882942),(769,p 0x42d9ad6195d54c841c314a)] ?_
  decide +kernel

theorem step27580 : Forces 17 181 12 [1,3,9,0,11,10,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(395,p 0x10c2835885d6d92d0714830941488e41872083902),(131,p 0x10c2835875b657290714830941478e41872083902),(1185,p 0x42d9ad61955344841c2108),(1315,p 0x2a4a52),(132,p 0x5294)] ?_
  decide +kernel

theorem step27581 : Forces 17 181 12 [1,3,9,0,0,10,8,11,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(303,p 0x10c2835885b6cc4a0624e29262688e41872083902),(379,p 0x10c283586db64a4a0524e25262268a41852082902),(151,p 0x85b35ac32baa4a5025271a48841842082102),(834,p 0x10b66b586552529162108),(303,p 0x2a4a52),(454,p 0x5294)] ?_
  decide +kernel

theorem step85914 : Forces 17 181 15 [1,3,9,0,0,10,8,0,11,0,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e29062678c41862083102),(4,p 0x10c2835885b31492e5a0e29062278c41862083102),(12,p 0x10c2835875b31492e520e25062278c41852082902),(8,p 0x10c26b586592d492a4a0e21061e58841842082102),(4,p 0x2135ad32b94a49121071a2108),(2,p 0x2135ad2e52942108162108)] ?_
  decide +kernel

theorem step85915 : Forces 17 181 15 [1,3,9,14,0,10,8,0,11,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3ad98a49729071283111ca40c51852882942),(769,p 0x216cd6b0cae52924c841c314a)] ?_
  decide +kernel

theorem step85916 : Forces 17 181 15 [1,3,9,0,14,10,8,0,11,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x86141ac42d9aa499290714830941478e41862083102),(715,p 0x1ce70a5284210)] ?_
  decide +kernel

theorem step85917 : Forces 17 181 15 [1,3,9,0,0,10,8,14,11,0,0,6,0,0,5,2] [] Required := by
  refine priced 5000 [(154,p 0x86141ac42e9aa48c520628e29462688e41872083902),(115,p 0x430a0d61b6cc524529029472268a41852082902),(77,p 0x430a0d61b64c524529029472268a41852082902),(77,p 0x10b66b5865729491a48841842082102),(346,p 0x42d9ad619294a162108)] ?_
  decide +kernel

theorem step106116 : Forces 17 181 16 [1,3,9,0,0,10,8,0,11,14,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step106117 : Forces 17 181 16 [1,3,9,15,0,10,8,0,11,14,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step106118 : Forces 17 181 16 [1,3,9,0,15,10,8,0,11,14,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step106119 : Forces 17 181 16 [1,3,9,0,0,10,8,15,11,14,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(192,p 0x430a0d621396a1ab48c5a062ce2d662688e41872083902),(467,p 0x10c283586cd5a862d22d682278c41852082902),(83,p 0x86141ac3662d431691e68a41842082102),(55,p 0x42d9ad6192d6a1a48841842082102),(796,p 0x10b66b58316b162108)] ?_
  decide +kernel

theorem step106120 : Forces 17 181 16 [1,3,9,0,0,10,8,0,11,14,15,6,0,0,5,2] [] Required := by
  refine priced 10001 [(484,p 0x430a0d6106ac735435a932620e29062678e41872083902),(70,p 0x218506b0735635aa2a520e25061e68a41852082902),(207,p 0x42d9ad61321071a48841842082102),(761,p 0x42d9ad6112107162108),(35,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step106121 : Forces 17 181 16 [1,3,9,0,0,10,8,0,11,14,0,6,15,0,5,2] [] Required := by
  refine priced 9998 [(376,p 0x42839a41cc426ad4356932520e29062278c41862083102),(526,p 0x42839a41cc366ad431692a520e25062268a41852082902),(75,p 0x42839a41cc3662d42d692a4a0e25061e58841842082102),(76,p 0x39ce16b588420294a)] ?_
  decide +kernel

theorem step133882 : Forces 17 181 17 [1,3,9,0,0,10,8,0,11,14,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e29062678c41862083102),(4,p 0x2141ac426ad431692e5a0e29062278c41862083102),(12,p 0x2141ac3a6ad431692e520e25062278c41852082902),(8,p 0x2135ac3262d42d692a4a0e21061e58841842082102),(4,p 0xd6b4c96b51121071a2108),(2,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step133883 : Forces 17 181 17 [1,3,9,16,0,10,8,0,11,14,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step133884 : Forces 17 181 17 [1,3,9,0,16,10,8,0,11,14,0,6,0,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d61d356a18b497290714830841478c41862083102),(2,p 0x6cd6b062d644841c2108),(1,p 0x35ad18b5884202108)] ?_
  decide +kernel

theorem step133885 : Forces 17 181 17 [1,3,9,0,0,10,8,16,11,14,0,6,0,15,5,2] [] Required := by
  refine priced 10003 [(667,p 0x2141ac3662d431692278c41852082902),(1333,p 0x366b58316b162108),(1333,p 0x6b5a316b162108)] ?_
  decide +kernel

theorem step133886 : Forces 17 181 17 [1,3,9,0,0,10,8,0,11,14,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step133887 : Forces 17 181 17 [1,3,9,0,0,10,8,0,11,14,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step106122 : Forces 17 181 16 [1,3,9,0,0,10,8,0,11,14,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step133882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133883⟩, step133884⟩, True.intro⟩, True.intro⟩, step133885⟩, True.intro⟩, True.intro⟩, step133886⟩, True.intro⟩, step133887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85918 : Forces 17 181 15 [1,3,9,0,0,10,8,0,11,14,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106117⟩, step106118⟩, True.intro⟩, True.intro⟩, step106119⟩, True.intro⟩, True.intro⟩, step106120⟩, True.intro⟩, step106121⟩, step106122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85919 : Forces 17 181 15 [1,3,9,0,0,10,8,0,11,0,14,6,0,0,5,2] [] Required := by
  refine priced 10006 [(503,p 0x86141ac20d59d354932620e29062678e41872083902),(100,p 0x86141ac1ad59931492a4a0e25061e58841842082102),(201,p 0x216cd6b0b94a49321071a48841842082102),(503,p 0x85b35ac14a5112107162108),(150,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step85920 : Forces 17 181 15 [1,3,9,0,0,10,8,0,11,0,0,6,14,0,5,2] [] Required := by
  refine priced 10000 [(139,p 0x850734839885b354932520e29062678e41862083102),(278,p 0x850734839885b354932520e29062278c41862083102),(416,p 0x85073483986db31492a520e25062268a41852082902),(139,p 0x85073483986d92d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step85921 : Forces 17 181 15 [1,3,9,0,0,10,8,0,11,0,0,6,0,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x4283586d931492a520e25061e68a41852082902),(1,p 0x35ad3252942108162108),(1,p 0xb94a508420294a)] ?_
  decide +kernel

theorem step69800 : Forces 17 181 14 [1,3,9,0,0,10,8,0,11,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step85914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85915⟩, step85916⟩, True.intro⟩, True.intro⟩, step85917⟩, True.intro⟩, step85918⟩, step85919⟩, True.intro⟩, step85920⟩, step85921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50401 : Forces 17 181 13 [1,3,9,0,0,10,8,0,11,0,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step69800
  decide +kernel

theorem step27582 : Forces 17 181 12 [1,3,9,0,0,10,8,0,11,0,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step50401
  decide +kernel

theorem step85922 : Forces 17 181 15 [1,3,9,0,0,10,8,0,0,11,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step85923 : Forces 17 181 15 [1,3,9,14,0,10,8,0,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step85924 : Forces 17 181 15 [1,3,9,0,14,10,8,0,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(192,p 0x86141ac4272d46d92d0714830941488e41872083902),(96,p 0x86141ac426ad4659290714830941488e41872083902),(193,p 0x86141ac426ad4659290714830941478e41872083902),(96,p 0x86141ac366ad4655290712830841478c41862083102),(769,p 0x85b35ac18b59544841c2108),(866,p 0x3a6b5a2d6b264210)] ?_
  decide +kernel

theorem step106123 : Forces 17 181 16 [1,3,9,0,0,10,8,14,0,11,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106124 : Forces 17 181 16 [1,3,9,15,0,10,8,14,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step106125 : Forces 17 181 16 [1,3,9,0,15,10,8,14,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(208,p 0x430a0d621416a366250312714930a49488e41872083902),(209,p 0x430a0d621356a326250292714930949478e41862083102),(208,p 0x218506b0d9ab519292814938a49878c41862083102),(833,p 0x85b35ac18b58a4a42108)] ?_
  decide +kernel

theorem step133888 : Forces 17 181 17 [1,3,9,0,0,10,8,14,15,11,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step133889 : Forces 17 181 17 [1,3,9,16,0,10,8,14,15,11,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step133890 : Forces 17 181 17 [1,3,9,0,16,10,8,14,15,11,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step133891 : Forces 17 181 17 [1,3,9,0,0,10,8,14,15,11,16,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step133892 : Forces 17 181 17 [1,3,9,0,0,10,8,14,15,11,0,6,16,0,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step158919 : Forces 17 181 18 [1,3,9,0,0,10,8,14,15,11,0,6,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d672678c41862083102),(4,p 0x8506b109ab50c5a45ad02d672278c41862083102),(12,p 0x42835874d5a862d22d682278c41852082902),(8,p 0x2135ac3262d42d691e58841842082102),(4,p 0x1ad6992d6a1a2108),(2,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step158920 : Forces 17 181 18 [1,3,9,17,0,10,8,14,15,11,0,6,0,16,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step158921 : Forces 17 181 18 [1,3,9,0,17,10,8,14,15,11,0,6,0,16,5,2] [] Required := by
  refine priced 9998 [(357,p 0x2141ac4272d4356918b40c59c88e41872083902),(357,p 0x8506b0d98b50c5a468a41852082902),(715,p 0xd9ad60c5ac2108)] ?_
  decide +kernel

theorem step158922 : Forces 17 181 18 [1,3,9,0,0,10,8,14,15,11,17,6,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step158923 : Forces 17 181 18 [1,3,9,0,0,10,8,14,15,11,0,6,17,16,5,2] [] Required := by
  refine collision 11 13 13 16 23 ?_
  decide +kernel

theorem step133893 : Forces 17 181 17 [1,3,9,0,0,10,8,14,15,11,0,6,0,16,5,2] [] Required := by
  refine splitGap ?_ step158919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158920⟩, step158921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158922⟩, True.intro⟩, step158923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106126 : Forces 17 181 16 [1,3,9,0,0,10,8,14,15,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step133888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133889⟩, step133890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133891⟩, True.intro⟩, step133892⟩, step133893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106127 : Forces 17 181 16 [1,3,9,0,0,10,8,14,0,11,15,6,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step106128 : Forces 17 181 16 [1,3,9,0,0,10,8,14,0,11,0,6,15,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x42839a41cc4272d46cc4a0524e29262278c41862083102),(645,p 0x42839a41cc366ad464a4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step106129 : Forces 17 181 16 [1,3,9,0,0,10,8,14,0,11,0,6,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step85925 : Forces 17 181 15 [1,3,9,0,0,10,8,14,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106124⟩, step106125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106126⟩, True.intro⟩, step106127⟩, True.intro⟩, step106128⟩, step106129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106130 : Forces 17 181 16 [1,3,9,0,0,10,8,0,14,11,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step106131 : Forces 17 181 16 [1,3,9,15,0,10,8,0,14,11,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step106132 : Forces 17 181 16 [1,3,9,0,15,10,8,0,14,11,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step133894 : Forces 17 181 17 [1,3,9,0,0,10,8,15,14,11,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step133895 : Forces 17 181 17 [1,3,9,16,0,10,8,15,14,11,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step133896 : Forces 17 181 17 [1,3,9,0,16,10,8,15,14,11,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x86141ac4272d4356918b40c59c88e41872083902),(571,p 0x218506b0d9ab50c5a468a41852082902),(572,p 0xe7385ad6)] ?_
  decide +kernel

theorem step133897 : Forces 17 181 17 [1,3,9,0,0,10,8,15,14,11,16,6,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step133898 : Forces 17 181 17 [1,3,9,0,0,10,8,15,14,11,0,6,16,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x10a0e69073109cb50d5a462d02d672678c41862083102),(2,p 0x850734839884d5a86ad231682278c41862083102),(6,p 0x42839a41cc366ad431692268a41852082902),(1,p 0x42839a41cc366ad431691e68a41842082102)] ?_
  decide +kernel

theorem step133899 : Forces 17 181 17 [1,3,9,0,0,10,8,15,14,11,0,6,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step106133 : Forces 17 181 16 [1,3,9,0,0,10,8,15,14,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step133894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133895⟩, step133896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133897⟩, True.intro⟩, step133898⟩, step133899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106134 : Forces 17 181 16 [1,3,9,0,0,10,8,0,14,11,15,6,0,0,5,2] [] Required := by
  refine priced 10001 [(484,p 0x430a0d6106ac735435a932620e29062678e41872083902),(70,p 0x218506b0735635aa2a520e25061e68a41852082902),(207,p 0x42d9ad61321071a48841842082102),(761,p 0x42d9ad6112107162108),(35,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step106135 : Forces 17 181 16 [1,3,9,0,0,10,8,0,14,11,0,6,15,0,5,2] [] Required := by
  refine priced 9998 [(376,p 0x42839a41cc426ad4356932520e29062278c41862083102),(526,p 0x42839a41cc366ad431692a520e25062268a41852082902),(75,p 0x42839a41cc3662d42d692a4a0e25061e58841842082102),(76,p 0x39ce16b588420294a)] ?_
  decide +kernel

theorem step133900 : Forces 17 181 17 [1,3,9,0,0,10,8,0,14,11,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e29062678c41862083102),(4,p 0x2141ac426ad431692e5a0e29062278c41862083102),(12,p 0x2141ac3a6ad431692e520e25062278c41852082902),(8,p 0x2135ac3262d42d692a4a0e21061e58841842082102),(4,p 0xd6b4c96b51121071a2108),(2,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step133901 : Forces 17 181 17 [1,3,9,16,0,10,8,0,14,11,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step133902 : Forces 17 181 17 [1,3,9,0,16,10,8,0,14,11,0,6,0,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d61d356a18b497290714830841478c41862083102),(2,p 0x6cd6b062d644841c2108),(1,p 0x35ad18b5884202108)] ?_
  decide +kernel

theorem step133903 : Forces 17 181 17 [1,3,9,0,0,10,8,16,14,11,0,6,0,15,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3662d431692268a41852082902),(2,p 0x6b5a316b162108)] ?_
  decide +kernel

theorem step133904 : Forces 17 181 17 [1,3,9,0,0,10,8,0,14,11,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step133905 : Forces 17 181 17 [1,3,9,0,0,10,8,0,14,11,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step106136 : Forces 17 181 16 [1,3,9,0,0,10,8,0,14,11,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step133900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133901⟩, step133902⟩, True.intro⟩, True.intro⟩, step133903⟩, True.intro⟩, True.intro⟩, step133904⟩, True.intro⟩, step133905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85926 : Forces 17 181 15 [1,3,9,0,0,10,8,0,14,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106131⟩, step106132⟩, True.intro⟩, True.intro⟩, step106133⟩, True.intro⟩, True.intro⟩, step106134⟩, True.intro⟩, step106135⟩, step106136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85927 : Forces 17 181 15 [1,3,9,0,0,10,8,0,0,11,14,6,0,0,5,2] [] Required := by
  refine priced 9996 [(38,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(379,p 0x86141ac20d5906a8db2620e2d062678e41872083902),(38,p 0x86141ac20d58e6a8db2620e29062678e41872083902),(76,p 0x86141ac20d58d6a8db25a0e29062278e41872083902),(228,p 0x216cd6b0aa6420e21061a48841842082102),(266,p 0x10b66b584d12107162108),(284,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step85928 : Forces 17 181 15 [1,3,9,0,0,10,8,0,0,11,0,6,14,0,5,2] [] Required := by
  refine priced 73 [(1,p 0x850734839884e5a8db25a0e29062278c41862083102),(3,p 0x850734839874d5a8cae520e25062278c41852082902),(3,p 0x850734839874d5a8caa520e25062268a41852082902),(2,p 0x264210)] ?_
  decide +kernel

theorem step85929 : Forces 17 181 15 [1,3,9,0,0,10,8,0,0,11,0,6,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step69801 : Forces 17 181 14 [1,3,9,0,0,10,8,0,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step85922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85923⟩, step85924⟩, True.intro⟩, True.intro⟩, step85925⟩, step85926⟩, True.intro⟩, step85927⟩, True.intro⟩, step85928⟩, step85929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50402 : Forces 17 181 13 [1,3,9,0,0,10,8,0,0,11,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step69801
  decide +kernel

theorem step27583 : Forces 17 181 12 [1,3,9,0,0,10,8,0,0,11,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step50402
  decide +kernel

theorem step27584 : Forces 17 181 12 [1,3,9,0,0,10,8,0,0,0,11,6,0,0,5,2] [] Required := by
  refine priced 9997 [(136,p 0x10c2835841ab42db2620e31062688e41872083902),(136,p 0x10c2835841ab36cb25a0e29062678c41862083102),(408,p 0x10c2835841ab36cae5a0e29062278c41862083102),(136,p 0x42d9ad6154d12107162108),(204,p 0x426b5a5532108162108),(136,p 0xf9ad6954c84202108),(137,p 0x1ce7154c84202108)] ?_
  decide +kernel

theorem step27585 : Forces 17 181 12 [1,3,9,0,0,10,8,0,0,0,0,6,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0e690730eb6cae520e25062278c41852082902),(1,p 0x39ce2eaa64210)] ?_
  decide +kernel

theorem step27586 : Forces 17 181 12 [1,3,9,0,0,10,8,0,0,0,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step11106 : Forces 17 181 11 [1,3,9,0,0,10,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27579⟩, step27580⟩, True.intro⟩, True.intro⟩, step27581⟩, step27582⟩, step27583⟩, step27584⟩, True.intro⟩, step27585⟩, step27586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11107 : Forces 17 181 11 [1,3,9,0,0,0,8,10,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(206,p 0x218506b10bad98940c49caa688e41872083902),(258,p 0x218506b0db6c96940a49c9a268a41852082902),(361,p 0x218506b0db6c94940a49c9a268a41852082902),(51,p 0x2174d6b0cb2a94940949c89a58841842082102),(52,p 0x10b66b586575494a089a48841842082102),(464,p 0x109ad6995494a47962108)] ?_
  decide +kernel

theorem step27587 : Forces 17 181 12 [1,3,9,0,0,0,8,0,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6629264b41caa678c41862083102),(4,p 0x218506b10b662925cb41caa278c41862083102),(12,p 0x218506b0eb662925ca41c9a278c41852082902),(8,p 0x2184d6b0cb25a9254941c89e58841842082102),(4,p 0x84d6b4cae529244841c79a2108),(2,p 0x84d6b4b94a5084206962108)] ?_
  decide +kernel

theorem step27588 : Forces 17 181 12 [1,3,9,11,0,0,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b31492e520e4d11ca40c51852882942),(769,p 0x85b35ac32b94a49321071e314a)] ?_
  decide +kernel

theorem step27589 : Forces 17 181 12 [1,3,9,0,11,0,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(159,p 0x10c2835885d354932620e54931478e41872083902),(79,p 0x10c2835885d354932620e54931478c41862083102),(714,p 0x10c283586d931492a520e4c831468a41852082902),(477,p 0x739c5ca528318c)] ?_
  decide +kernel

theorem step85930 : Forces 17 181 15 [1,3,9,0,0,11,8,0,10,0,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e29062678c41862083102),(4,p 0x10c2835885b31492e5a0e29062278c41862083102),(12,p 0x10c2835875b31492e520e25062278c41852082902),(8,p 0x10c26b586592d492a4a0e21061e58841842082102),(4,p 0x2135ad32b94a49121071a2108),(2,p 0x2135ad2e52942108162108)] ?_
  decide +kernel

theorem step85931 : Forces 17 181 15 [1,3,9,14,0,11,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3ad98a49729071283111ca40c51852882942),(769,p 0x216cd6b0cae52924c841c314a)] ?_
  decide +kernel

theorem step85932 : Forces 17 181 15 [1,3,9,0,14,11,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(128,p 0x86141ac42e9aa4992d0714830941478e41872083902),(257,p 0x86141ac42d98a4992d0714830941478c41862083102),(64,p 0x86141ac3ad98a495290712830841468a41852082902),(448,p 0x86141ac36c98a495290712830841468a41852082902),(577,p 0x39ce2e5294)] ?_
  decide +kernel

theorem step85933 : Forces 17 181 15 [1,3,9,0,0,11,8,14,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x86141ac42d98a48c5205a8e29462678c41862083102),(416,p 0x430a0d61b64c5245a9029472268a41852082902),(417,p 0x42d9ad61954a5245922106)] ?_
  decide +kernel

theorem step106137 : Forces 17 181 16 [1,3,9,0,0,11,8,0,10,14,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step106138 : Forces 17 181 16 [1,3,9,15,0,11,8,0,10,14,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step106139 : Forces 17 181 16 [1,3,9,0,15,11,8,0,10,14,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(541,p 0x430a0d621356a1ab4992d0714830941478e41862083102),(270,p 0x430a0d61b316a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step106140 : Forces 17 181 16 [1,3,9,0,0,11,8,15,10,14,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(192,p 0x430a0d621396a1ab48c5a062ce2d662688e41872083902),(467,p 0x10c283586cd5a862d22d682278c41852082902),(83,p 0x86141ac3662d431691e68a41842082102),(55,p 0x42d9ad6192d6a1a48841842082102),(796,p 0x10b66b58316b162108)] ?_
  decide +kernel

theorem step106141 : Forces 17 181 16 [1,3,9,0,0,11,8,0,10,14,15,6,0,0,5,2] [] Required := by
  refine priced 10001 [(484,p 0x430a0d6106ac735435a932620e29062678e41872083902),(70,p 0x218506b0735635aa2a520e25061e68a41852082902),(207,p 0x42d9ad61321071a48841842082102),(761,p 0x42d9ad6112107162108),(35,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step106142 : Forces 17 181 16 [1,3,9,0,0,11,8,0,10,14,0,6,15,0,5,2] [] Required := by
  refine priced 9998 [(376,p 0x42839a41cc426ad4356932520e29062278c41862083102),(526,p 0x42839a41cc366ad431692a520e25062268a41852082902),(75,p 0x42839a41cc3662d42d692a4a0e25061e58841842082102),(76,p 0x39ce16b588420294a)] ?_
  decide +kernel

theorem step106143 : Forces 17 181 16 [1,3,9,0,0,11,8,0,10,14,0,6,0,15,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3662d431692a520e25062268a41852082902),(2,p 0xd6b462d62108162108)] ?_
  decide +kernel

theorem step85934 : Forces 17 181 15 [1,3,9,0,0,11,8,0,10,14,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106138⟩, step106139⟩, True.intro⟩, True.intro⟩, step106140⟩, True.intro⟩, True.intro⟩, step106141⟩, True.intro⟩, step106142⟩, step106143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85935 : Forces 17 181 15 [1,3,9,0,0,11,8,0,10,0,14,6,0,0,5,2] [] Required := by
  refine priced 10006 [(503,p 0x86141ac20d59d354932620e29062678e41872083902),(100,p 0x86141ac1ad59931492a4a0e25061e58841842082102),(201,p 0x216cd6b0b94a49321071a48841842082102),(503,p 0x85b35ac14a5112107162108),(150,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step85936 : Forces 17 181 15 [1,3,9,0,0,11,8,0,10,0,0,6,14,0,5,2] [] Required := by
  refine priced 10000 [(139,p 0x850734839885b354932520e29062678e41862083102),(278,p 0x850734839885b354932520e29062278c41862083102),(416,p 0x85073483986db31492a520e25062268a41852082902),(139,p 0x85073483986d92d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step85937 : Forces 17 181 15 [1,3,9,0,0,11,8,0,10,0,0,6,0,14,5,2] [] Required := by
  refine collision 5 7 13 15 19 ?_
  decide +kernel

theorem step69802 : Forces 17 181 14 [1,3,9,0,0,11,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step85930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85931⟩, step85932⟩, True.intro⟩, True.intro⟩, step85933⟩, True.intro⟩, step85934⟩, step85935⟩, True.intro⟩, step85936⟩, step85937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50403 : Forces 17 181 13 [1,3,9,0,0,11,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step69802
  decide +kernel

theorem step27590 : Forces 17 181 12 [1,3,9,0,0,11,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step50403
  decide +kernel

theorem step27591 : Forces 17 181 12 [1,3,9,0,0,0,8,11,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(361,p 0x10c2835885b314918a40b51caa678c41862083102),(139,p 0x10c2835875b314916a40a51c9a278c41852082902),(306,p 0x10c283586d9314916a40a51c9a268a41852082902),(27,p 0x85d35ac32b94a48a52089a58841842082102),(28,p 0x85b35ac32b94a48a52089a58841842082102),(56,p 0x42d9ad6195ca52479658841842082102),(27,p 0x42d9ad61954a52479648841842082102),(362,p 0x42d9ad61954a5247962108)] ?_
  decide +kernel

theorem step27592 : Forces 17 181 12 [1,3,9,0,0,0,8,0,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(282,p 0x10c2835884e5a86ad264c41caa678e41872083902),(141,p 0x10c283586cd5a862d25ca41c9a268a41852082902),(422,p 0x10c283586cc5a862d254a41c99e68a41852082902),(141,p 0x85b35ac325ad44c841c79a2108),(282,p 0x84d6b462d644841c7962108),(140,p 0x318c)] ?_
  decide +kernel

theorem step27593 : Forces 17 181 12 [1,3,9,0,0,0,8,0,10,0,11,6,0,0,5,2] [] Required := by
  refine priced 10001 [(248,p 0x10c2835841ab3a6a9264c41caa678e41872083902),(223,p 0x10c2835841ab366a9264c41caa678e41862083102),(49,p 0x10c283583dab3662925ca41c9a268a41852082902),(174,p 0x10c2835839ab32629254a41c99e68a41852082902),(99,p 0x85b35ac2e52924c841c79648841842082102),(124,p 0x216cd6b052944c841c7962108),(384,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step27594 : Forces 17 181 12 [1,3,9,0,0,0,8,0,10,0,0,6,11,0,5,2] [] Required := by
  refine priced 9999 [(95,p 0x10a0e6907310b66a9264b41caa678c41852082902),(762,p 0x10a0e690730eb662925ca41c9a278c41852082902),(95,p 0x10a0e690730db6629254a41c99e58841842082102),(96,p 0x84e734caa52924c841c7962108)] ?_
  decide +kernel

theorem step27595 : Forces 17 181 12 [1,3,9,0,0,0,8,0,10,0,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4b94a5084206962108)] ?_
  decide +kernel

theorem step11108 : Forces 17 181 11 [1,3,9,0,0,0,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27588⟩, step27589⟩, step27590⟩, True.intro⟩, step27591⟩, True.intro⟩, step27592⟩, step27593⟩, True.intro⟩, step27594⟩, step27595⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
