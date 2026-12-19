import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21598 : Forces 17 181 12 [1,3,0,0,0,0,6,10,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931281693954cf34618830c2),(4,p 0x218506b109ab5192d2816939544f34618830c2),(12,p 0x218506b0e9ab5192d2814939344f34518828c2),(8,p 0x2184d6b0c98b51729281293913cb24418820c2),(4,p 0x109ad6992d6a14948f3491c318818c2),(2,p 0x426b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step41520 : Forces 17 181 13 [1,3,11,0,0,0,6,10,0,9,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step41521 : Forces 17 181 13 [1,3,11,12,0,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step41522 : Forces 17 181 13 [1,3,11,0,12,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(112,p 0x86141ac4282d46cc4a0624e5ca31489041882084102),(111,p 0x86141ac4282d46cc4a0624e54a31489041872083902),(112,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(447,p 0x86141ac366ad464b4a0524e4c831468a41852082902),(503,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step41523 : Forces 17 181 13 [1,3,11,0,0,12,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(19,p 0x86141ac4282d46cc4a0624e31262a89041882084102),(234,p 0x86141ac4282d46cc4a0624e2d262689041872083902),(19,p 0x86141ac366ad464a4a0524e29262278a41852082902),(409,p 0x86141ac366ad464a4a0524e29262268a41852082902),(19,p 0x86141ac366ad45ca4a0524e25262268a41852082902),(137,p 0x2174d6b0c98b51525281a48841842082102),(817,p 0x7cd6b45ad62529162108)] ?_
  decide +kernel

theorem step41524 : Forces 17 181 13 [1,3,11,0,0,0,6,10,12,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(107,p 0x86141ac426ad4356918b40c59caaa88e41872083902),(160,p 0x430a0d61d356a18b48b5a0aa678c41852082902),(214,p 0x430a0d61d356a18b48b5a09a278c41852082902),(161,p 0x430a0d61b356a18b48b5a09a278a41852082902),(428,p 0x2184d6b0c98b50b5a489e58841842082102),(320,p 0x10b66b5864b5a86962108)] ?_
  decide +kernel

theorem step41525 : Forces 17 181 13 [1,3,11,0,0,0,6,10,0,9,12,8,0,0,5,2] [] Required := by
  refine priced 9999 [(283,p 0x86141ac20d5906a8d98940c49cba688e41872083902),(126,p 0x86141ac1cd58d6a8c98940b49c9a278c41852082902),(31,p 0x86141ac1cd58d6a8c96940b49c9a278c41852082902),(63,p 0x86141ac1cd58d6a8c96940a49c9a278c41852082902),(126,p 0x86141ac1cd58d6a8c96940a49c9a278a41852082902),(31,p 0x86141ac1cd58d6a8c96940a49c9a268a41852082902),(95,p 0x10b66b585494a079648841842082102),(849,p 0xf9ad6894a46962108)] ?_
  decide +kernel

theorem step41526 : Forces 17 181 13 [1,3,11,0,0,0,6,10,0,9,0,8,12,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x85073483988505a8d9a940c49cbaa89041872083902),(2,p 0x85073483986cd5a8b94940a49c9a268a41852082902),(1,p 0x85073483986cd5a8b94940a49c89e58841842082102)] ?_
  decide +kernel

theorem step41527 : Forces 17 181 13 [1,3,11,0,0,0,6,10,0,9,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step21599 : Forces 17 181 12 [1,3,11,0,0,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step41520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41521⟩, step41522⟩, step41523⟩, True.intro⟩, True.intro⟩, step41524⟩, True.intro⟩, step41525⟩, True.intro⟩, step41526⟩, step41527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21600 : Forces 17 181 12 [1,3,0,11,0,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(95,p 0x10c283588505a8d98940c49cba641483c718838c2),(57,p 0x10c283588505a8d98940c49caa641483c718838c2),(56,p 0x10c2835884e5a8c98940c49caa641483c718838c2),(512,p 0x10c283586cd5a8c96940a49c9a239482c518828c2),(378,p 0x10be6b5864c5a8a92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step21601 : Forces 17 181 12 [1,3,0,0,11,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(205,p 0x10c283588505a8d98940c49cb9462913c718838c2),(513,p 0x10c283586cd5a8c96940a49c990628f2c518828c2),(103,p 0x10c283586cc5a8b94940a49c890628d2c518828c2),(102,p 0x2135ad325ad425290e63091c318818c2),(359,p 0x84d6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step21602 : Forces 17 181 12 [1,3,0,0,0,11,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(156,p 0x10c283588505a8d98940c49c624c55344818840c2),(156,p 0x10c283588505a8d98940c49c5a4c4d13c718838c2),(157,p 0x10c2835874d5a8c96940a49c524c44f2c518828c2),(468,p 0x86139ac3262d454a4a04a4e3cb24418820c2),(157,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step21603 : Forces 17 181 12 [1,3,0,0,0,0,6,10,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x10c2835884d5a862d2316816b3954cf34618830c2),(1,p 0x86141ac3a6ad4316916b41344f34518828c2),(2,p 0x4309ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step21604 : Forces 17 181 12 [1,3,0,0,0,0,6,10,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 10005 [(167,p 0x10c2835841ab20d51b31281893994d144718838c2),(43,p 0x10c2835841ab20d51b312818939544f34518828c2),(142,p 0x10c2835839ab1ad519312816939544f34518828c2),(352,p 0x10c2835839ab1ad5192d2814939344f34518828c2),(43,p 0x10c2835839ab1ad5192d2814939344f2c518828c2),(31,p 0x216cd6b0a9294112c924418820c2),(463,p 0x2135ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step21605 : Forces 17 181 12 [1,3,0,0,0,0,6,10,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x10a0e690730e9ab5192d2814939344f34518828c2),(167,p 0x10a0e690730e9ab5192d2814939344b24418820c2)] ?_
  decide +kernel

theorem step21606 : Forces 17 181 12 [1,3,0,0,0,0,6,10,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 6 8 13 15 16 ?_
  decide +kernel

theorem step8908 : Forces 17 181 11 [1,3,0,0,0,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21599⟩, step21600⟩, step21601⟩, step21602⟩, True.intro⟩, True.intro⟩, step21603⟩, True.intro⟩, step21604⟩, True.intro⟩, step21605⟩, step21606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8909 : Forces 17 181 11 [1,3,0,0,0,0,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(242,p 0x218506b10a0b50d5a4c9883975513c718838c2),(61,p 0x218506b0d9ab50c5a4b94839544f2c518828c2),(61,p 0x218506b0d9ab50c5a4b94839344f2c518828c2),(484,p 0x218506b0d98b50c5a4a9483933cd2c518828c2),(182,p 0x426b5a64b5a8890838f2c91c318818c2),(122,p 0x426b5a2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step8910 : Forces 17 181 11 [1,3,0,0,0,0,6,0,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 357 [(10,p 0x218506b0835641aa36c9883974d13c718838c2),(2,p 0x218506b0835641aa36c98839544f34518828c2),(4,p 0x218506b0735635aa32c96839344f34518828c2),(2,p 0x218506b0735635aa32b94839344f34518828c2),(6,p 0x218506b0735635aa32b94839344f2c518828c2),(2,p 0x85b35ac2a890838f2cb24318818c2),(8,p 0x2135ad2a890838f2cb24318818c2),(2,p 0x2135ad26890838f2c91c318818c2),(7,p 0x84d6b4990840d2c91c318818c2)] ?_
  decide +kernel

theorem step8911 : Forces 17 181 11 [1,3,0,0,0,0,6,0,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 9998 [(40,p 0x2141cd20e621416a3ad9a83995513c718838c2),(766,p 0x2141cd20e61d356a32b94839344f34518828c2),(162,p 0x2141cd20e61b356a2ea9483933cb24418820c2),(80,p 0x20e7192d6a2a890838f3491c318818c2),(41,p 0x10840631818c6)] ?_
  decide +kernel

theorem step21607 : Forces 17 181 12 [1,3,0,0,0,0,6,0,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step21608 : Forces 17 181 12 [1,3,11,0,0,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step41528 : Forces 17 181 13 [1,3,0,11,0,0,6,0,0,9,0,8,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step41529 : Forces 17 181 13 [1,3,12,11,0,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step41530 : Forces 17 181 13 [1,3,0,11,12,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(154,p 0x42835884f5a8cb2620e54931441883c718838c2),(308,p 0x42835874d5a8cae520e4c8314398834518828c2),(461,p 0x4283586cc5a8cae520e44831439882c518828c2),(154,p 0x35ad325ad455121071e318a1c318818c2)] ?_
  decide +kernel

theorem step63706 : Forces 17 181 14 [1,3,0,11,0,12,6,0,0,9,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step63707 : Forces 17 181 14 [1,3,13,11,0,12,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step63708 : Forces 17 181 14 [1,3,0,11,13,12,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(59,p 0x2141ac4272d4659310716830a4144a083c718838c2),(40,p 0x2141ac3a6ad46592d0714830a41442083c718838c2),(769,p 0x10a0d61d356a32b948389418420a34518828c2),(276,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step63709 : Forces 17 181 14 [1,3,0,11,0,12,6,13,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 102 [(3,p 0x2141ac4282d46cc4a0624e2d262641483c718838c2),(1,p 0x2141ac3662d464b4a0524e25262239482c518828c2),(2,p 0x2141ac3662d464a4a0524e25262239482c518828c2),(3,p 0x109cd619316a2a525025271e294824418820c2),(2,p 0xe9ad619316a2a4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step63710 : Forces 17 181 14 [1,3,0,11,0,12,6,0,13,9,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(20,p 0x2141ac4282d4356932620e2d062a41483c718838c2),(243,p 0x2141ac4282d4356932620e2d062641483c718838c2),(424,p 0x2141ac3662d431692a520e25061e39482c518828c2),(343,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(61,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step63711 : Forces 17 181 14 [1,3,0,11,0,12,6,0,0,9,13,8,0,10,5,2] [] Required := by
  refine priced 42 [(2,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(1,p 0x84d6b0baa4a0e21061e294824418820c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step63712 : Forces 17 181 14 [1,3,0,11,0,12,6,0,0,9,0,8,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step41531 : Forces 17 181 13 [1,3,0,11,0,12,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step63706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63707⟩, True.intro⟩, step63708⟩, True.intro⟩, True.intro⟩, step63709⟩, step63710⟩, True.intro⟩, step63711⟩, True.intro⟩, step63712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63713 : Forces 17 181 14 [1,3,0,11,0,0,6,12,0,9,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step63714 : Forces 17 181 14 [1,3,13,11,0,0,6,12,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step63715 : Forces 17 181 14 [1,3,0,11,13,0,6,12,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(192,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(193,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(577,p 0x2141ac3662d464b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step63716 : Forces 17 181 14 [1,3,0,11,0,13,6,12,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 102 [(3,p 0x2141ac4282d46cc4a0624e2d262641483c718838c2),(1,p 0x2141ac3662d464b4a0524e25262239482c518828c2),(2,p 0x2141ac3662d464a4a0524e25262239482c518828c2),(3,p 0x109cd619316a2a525025271e294824418820c2),(2,p 0xe9ad619316a2a4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step63717 : Forces 17 181 14 [1,3,0,11,0,0,6,12,13,9,0,8,0,10,5,2] [] Required := by
  refine priced 5002 [(44,p 0x2141ac4282d4356918b40c59cbaa49483c718838c2),(307,p 0x2141ac3662d4316916b40b59c9a239482c518828c2),(263,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step63718 : Forces 17 181 14 [1,3,0,11,0,0,6,12,0,9,13,8,0,10,5,2] [] Required := by
  refine priced 10001 [(231,p 0x2141ac20d5906a8c98940c49cba641483c718838c2),(538,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(77,p 0x1ad6894a4796294824418820c2),(308,p 0x6b5a25291e294a24318818c2)] ?_
  decide +kernel

theorem step63719 : Forces 17 181 14 [1,3,0,11,0,0,6,12,0,9,0,8,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step41532 : Forces 17 181 13 [1,3,0,11,0,0,6,12,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step63713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63714⟩, True.intro⟩, step63715⟩, step63716⟩, True.intro⟩, True.intro⟩, step63717⟩, True.intro⟩, step63718⟩, True.intro⟩, step63719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41533 : Forces 17 181 13 [1,3,0,11,0,0,6,0,12,9,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(128,p 0x4283588505a872d264c41cba641483c718838c2),(769,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(129,p 0x42735864c5a862d254941c89e314824418820c2),(128,p 0x325ad421081e294a1c318818c2)] ?_
  decide +kernel

theorem step41534 : Forces 17 181 13 [1,3,0,11,0,0,6,0,0,9,12,8,0,10,5,2] [] Required := by
  refine priced 9996 [(318,p 0x42835841ab20d51b64c41cba641483c718838c2),(227,p 0x42835841ab1cd5195cb41c9a239482c518828c2),(91,p 0x2141ac1ad5995ca41c99e39482c518828c2),(591,p 0x1ad69544841c796294824318818c2)] ?_
  decide +kernel

theorem step41535 : Forces 17 181 13 [1,3,0,11,0,0,6,0,0,9,0,8,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step21609 : Forces 17 181 12 [1,3,0,11,0,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step41528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41529⟩, True.intro⟩, step41530⟩, step41531⟩, True.intro⟩, step41532⟩, step41533⟩, True.intro⟩, step41534⟩, True.intro⟩, step41535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21610 : Forces 17 181 12 [1,3,0,0,11,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 9996 [(175,p 0x8506b10a0b51b64c41ca9462913c718838c2),(351,p 0x8506b0d9ab5195ca41c990628f2c518828c2),(351,p 0x8506b0d98b51954a41c890628d2c518828c2),(351,p 0xd6b4c96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step21611 : Forces 17 181 12 [1,3,0,0,0,11,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step21612 : Forces 17 181 12 [1,3,0,0,0,0,6,11,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 13 16 17 ?_
  decide +kernel

theorem step41536 : Forces 17 181 13 [1,3,0,0,0,0,6,0,11,9,0,8,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step41537 : Forces 17 181 13 [1,3,12,0,0,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step41538 : Forces 17 181 13 [1,3,0,12,0,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(128,p 0x4283588505a872d264c41cba641483c718838c2),(769,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(129,p 0x42735864c5a862d254941c89e314824418820c2),(128,p 0x325ad421081e294a1c318818c2)] ?_
  decide +kernel

theorem step41539 : Forces 17 181 13 [1,3,0,0,12,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 10001 [(278,p 0x4283588505a86ad264c41ca9462913c718838c2),(416,p 0x4283586cc5a862d254a41c990628d2c518828c2),(139,p 0x4283586cc5a862d254a41c88e628d2c518828c2),(278,p 0xd6b4c96b51121070e63091c318818c2)] ?_
  decide +kernel

theorem step41540 : Forces 17 181 13 [1,3,0,0,0,12,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(272,p 0x4283588505a872d264c41c5a0c5513c718838c2),(136,p 0x4283586cc5a862d254a41c4a0c44f2c518828c2),(272,p 0x4283586cc5a862d254a41c4a0c3cf2c418820c2),(136,p 0x42835864c5a862d254a41c4a0c3cf2c418820c2),(340,p 0x1ad68b5ac42102c91c318818c2),(273,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step41541 : Forces 17 181 13 [1,3,0,0,0,0,6,12,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(143,p 0x42835874d5a862d2316818b3954cf34518828c2),(128,p 0x42835874d5a862d2316818b3954cf2c518828c2),(86,p 0x2141ac3a6ad4316916b4154cf2c518828c2),(57,p 0x2141ac3a6ad4316916b41344f2c518828c2),(356,p 0x2141ac3662d4316916b41344f2c518828c2),(15,p 0x10a0d61b316a16b49344b24418820c2),(370,p 0x109ad619316a16b4913cb24418820c2),(15,p 0x109ad619316a16b4913cb24318818c2),(185,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step41542 : Forces 17 181 13 [1,3,0,0,0,0,6,0,11,9,12,8,0,10,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step41543 : Forces 17 181 13 [1,3,0,0,0,0,6,0,11,9,0,8,12,10,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step21613 : Forces 17 181 12 [1,3,0,0,0,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step41536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41537⟩, step41538⟩, step41539⟩, step41540⟩, True.intro⟩, step41541⟩, True.intro⟩, True.intro⟩, step41542⟩, True.intro⟩, step41543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21614 : Forces 17 181 12 [1,3,0,0,0,0,6,0,0,9,11,8,0,10,5,2] [] Required := by
  refine priced 10001 [(333,p 0x8506b0835641aa36c9883954d13c718838c2),(334,p 0x8506b0735635aa32b96839144f2c518828c2),(666,p 0x35ad2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step21615 : Forces 17 181 12 [1,3,0,0,0,0,6,0,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step8912 : Forces 17 181 11 [1,3,0,0,0,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step21607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21608⟩, step21609⟩, step21610⟩, step21611⟩, True.intro⟩, step21612⟩, step21613⟩, True.intro⟩, step21614⟩, True.intro⟩, step21615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3373 : Forces 17 181 10 [1,3,0,0,0,0,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 10006 [(260,p 0x430a0d6106aceb6c9883954d13c718838c2),(29,p 0x430a0d6106acdb2c96839344f3c618830c2),(404,p 0x430a0d6106acdb2c96839344f34518828c2),(86,p 0x216cd6b0baa990838f2c924418820c2),(303,p 0x2135ad2a990840f2c91c318818c2),(44,p 0x41ce2a990840f2c91c318818c2),(43,p 0x41ce2a990840d2c91c318818c2)] ?_
  decide +kernel

theorem step3374 : Forces 17 181 10 [1,3,0,0,0,0,6,0,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 10000 [(169,p 0x42839a41cc42eb6c9683954cf3c618830c2),(611,p 0x42839a41cc3adb2b94839344f34518828c2),(67,p 0x42839a41cc36daea94839344b24418820c2),(68,p 0x42839a41cc36caaa9283933c924418820c2),(68,p 0x42839a39cc36caaa9283913c924418820c2),(34,p 0x1755521080e63091c318818c2),(68,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step8913 : Forces 17 181 11 [1,3,0,0,0,0,6,0,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac42db2c9683954cf34618830c2),(4,p 0x2141ac42db2b96839544f34618830c2),(12,p 0x2141ac3adb2b94839344f34518828c2),(8,p 0x2135ac32caea9283913cb24418820c2),(4,p 0x35ad32baa890838f3491c318818c2),(2,p 0xd6b4baa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step8914 : Forces 17 181 11 [1,3,10,0,0,0,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 15 14 ?_
  decide +kernel

theorem step21616 : Forces 17 181 12 [1,3,0,10,0,0,6,0,0,0,0,8,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d6216d964b41caa6394834618830c2),(4,p 0x10a0d6216d95cb41caa2394834618830c2),(12,p 0x10a0d61d6d95ca41c9a2394834518828c2),(8,p 0x109ad61965754941c89e294824418820c2),(4,p 0x6b5a65755121071e314a1c318818c2),(2,p 0x1ad69755321081a294a1c318818c2)] ?_
  decide +kernel

theorem step21617 : Forces 17 181 12 [1,3,11,10,0,0,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step21618 : Forces 17 181 12 [1,3,0,10,11,0,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine priced 40 [(3,p 0x8506b0eb6cae520e4c8314398834518828c2),(1,p 0x84e6b0db2cae520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step41544 : Forces 17 181 13 [1,3,0,10,0,11,6,0,0,0,0,8,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6cb25a0e290626394834618830c2),(4,p 0x8506b10b6cae5a0e290622394834618830c2),(12,p 0x8506b0eb6cae520e250622394834518828c2),(8,p 0x84d6b0cb2baa4a0e21061e294824418820c2),(4,p 0x1ad6995d544841c314a1c318818c2),(2,p 0x6b5a5d54c8420294a1c318818c2)] ?_
  decide +kernel

theorem step41545 : Forces 17 181 13 [1,3,12,10,0,11,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step41546 : Forces 17 181 13 [1,3,0,10,12,11,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x4283588616d9310716830941442083c718838c2),(41,p 0x2141ac42eb2c96838a4184a0a34618830c2),(16,p 0x2141ac42eb2c96838a418420a34618830c2),(106,p 0x2141ac42eb2c94838a418420a34618830c2),(58,p 0x2141ac42db2c94838a418420a34618830c2),(90,p 0x2141ac3edb2c94838a418420a34618830c2),(16,p 0x2141ac3edb2c94838a418420a34518828c2),(344,p 0x2141ac36cb2a948389418420a2c518828c2),(24,p 0x10a0d61b65954a41c4a0c2c418820c2),(115,p 0x6cd6b0caeaa6420e24318818c2),(24,p 0xd6b4caaaa2420e24318818c2),(33,p 0xd6b4caaaa2420e1c318818c2),(25,p 0xcaa9a2420e1c318818c2),(90,p 0x2eaa642101c318818c2)] ?_
  decide +kernel

theorem step41547 : Forces 17 181 13 [1,3,0,10,0,11,6,12,0,0,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(110,p 0x4283588616cc4a0624e2d262641483c718838c2),(659,p 0x42835875964b4a0524e25262239482c518828c2),(110,p 0x4283586d964a4a0524e25262239482c418820c2),(550,p 0x1ad6995494a4294a1c318818c2)] ?_
  decide +kernel

theorem step41548 : Forces 17 181 13 [1,3,0,10,0,11,6,0,12,0,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(161,p 0x42835885f354932620e2d062641483c718838c2),(162,p 0x42835875931492a520e25062239482c518828c2),(483,p 0x4283586d931492a520e25061e39482c518828c2),(162,p 0x4283586d931492a520e25061e39482c418820c2),(645,p 0xb94a50842018c6)] ?_
  decide +kernel

theorem step63720 : Forces 17 181 14 [1,3,0,10,0,11,6,0,0,12,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step63721 : Forces 17 181 14 [1,3,13,10,0,11,6,0,0,12,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step63722 : Forces 17 181 14 [1,3,0,10,13,11,6,0,0,12,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(59,p 0x2141ac4272d4659310716830a4144a083c718838c2),(40,p 0x2141ac3a6ad46592d0714830a41442083c718838c2),(769,p 0x10a0d61d356a32b948389418420a34518828c2),(276,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step63723 : Forces 17 181 14 [1,3,0,10,0,11,6,13,0,12,0,8,0,9,5,2] [] Required := by
  refine priced 102 [(3,p 0x2141ac4282d46cc4a0624e2d262641483c718838c2),(1,p 0x2141ac3662d464b4a0524e25262239482c518828c2),(2,p 0x2141ac3662d464a4a0524e25262239482c518828c2),(3,p 0x109cd619316a2a525025271e294824418820c2),(2,p 0xe9ad619316a2a4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step63724 : Forces 17 181 14 [1,3,0,10,0,11,6,0,13,12,0,8,0,9,5,2] [] Required := by
  refine priced 9997 [(227,p 0x2141ac4282d4356932620e2d062641483c718838c2),(568,p 0x2141ac3662d431692a520e25061e39482c518828c2),(114,p 0x2141ac3662d431692a520e25061e39482c418820c2),(682,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step63725 : Forces 17 181 14 [1,3,0,10,0,11,6,0,0,12,13,8,0,9,5,2] [] Required := by
  refine priced 9997 [(536,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(77,p 0x10a0d60e6acba64a0e21061a294824418820c2),(115,p 0x6b5a4c8420294a1c318818c2),(383,p 0x2642101c318818c2)] ?_
  decide +kernel

theorem step63726 : Forces 17 181 14 [1,3,0,10,0,11,6,0,0,12,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step41549 : Forces 17 181 13 [1,3,0,10,0,11,6,0,0,12,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step63720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63721⟩, True.intro⟩, step63722⟩, True.intro⟩, True.intro⟩, step63723⟩, step63724⟩, True.intro⟩, step63725⟩, True.intro⟩, step63726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41550 : Forces 17 181 13 [1,3,0,10,0,11,6,0,0,0,12,8,0,9,5,2] [] Required := by
  refine priced 9996 [(370,p 0x42835841ab42db2620e2d062641483c718838c2),(62,p 0x42835841ab36cae520e250622394834518828c2),(124,p 0x42835841ab32cae520e250622394834518828c2),(61,p 0x42835841ab32cae520e25062239482c518828c2),(556,p 0x6b5a55344841c294a1c318818c2),(123,p 0x1ad6954c8420294a1c318818c2)] ?_
  decide +kernel

theorem step41551 : Forces 17 181 13 [1,3,0,10,0,11,6,0,0,0,0,8,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6cb25a0e290626394834618830c2),(4,p 0x10b6cae5a0e290622394834618830c2),(12,p 0xeb6cae520e250622394834518828c2),(8,p 0xcb2baa4a0e21061e294824418820c2),(4,p 0x195d544841c314a1c318818c2),(2,p 0x5d54c8420294a1c318818c2)] ?_
  decide +kernel

theorem step21619 : Forces 17 181 12 [1,3,0,10,0,11,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step41544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41545⟩, True.intro⟩, step41546⟩, True.intro⟩, True.intro⟩, step41547⟩, step41548⟩, step41549⟩, step41550⟩, True.intro⟩, step41551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21620 : Forces 17 181 12 [1,3,0,10,0,0,6,11,0,0,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x8506b0eb2c96940a49c9a239482c518828c2),(477,p 0x6b5a65525291e294a1c318818c2),(476,p 0x5ca528318c)] ?_
  decide +kernel

theorem step21621 : Forces 17 181 12 [1,3,0,10,0,0,6,0,11,0,0,8,0,9,5,2] [] Required := by
  refine priced 9996 [(150,p 0x8506b10c26a9264c41cba641483c718838c2),(126,p 0x8506b0eb262925ca41c9a239482c518828c2),(326,p 0x8506b0eb262925ca41c99e39482c518828c2),(75,p 0x8506b0db262925ca41c99e39482c518828c2),(250,p 0x8506b0db2629254a41c99e39482c518828c2),(176,p 0xc94a51121071e294a1c318818c2),(225,p 0x17294a10840731818c6)] ?_
  decide +kernel

theorem step41552 : Forces 17 181 13 [1,3,0,10,0,0,6,0,0,11,0,8,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step41553 : Forces 17 181 13 [1,3,12,10,0,0,6,0,0,11,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step41554 : Forces 17 181 13 [1,3,0,10,12,0,6,0,0,11,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(154,p 0x42835884f5a8cb2620e54931441883c718838c2),(308,p 0x42835874d5a8cae520e4c8314398834518828c2),(461,p 0x4283586cc5a8cae520e44831439882c518828c2),(154,p 0x35ad325ad455121071e318a1c318818c2)] ?_
  decide +kernel

theorem step63727 : Forces 17 181 14 [1,3,0,10,0,12,6,0,0,11,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step63728 : Forces 17 181 14 [1,3,13,10,0,12,6,0,0,11,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step63729 : Forces 17 181 14 [1,3,0,10,13,12,6,0,0,11,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(59,p 0x2141ac4272d4659310716830a4144a083c718838c2),(40,p 0x2141ac3a6ad46592d0714830a41442083c718838c2),(769,p 0x10a0d61d356a32b948389418420a34518828c2),(276,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step100360 : Forces 17 181 16 [1,3,0,10,0,12,6,13,0,11,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step100361 : Forces 17 181 16 [1,3,15,10,0,12,6,13,0,11,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step100362 : Forces 17 181 16 [1,3,0,10,15,12,6,13,0,11,0,8,0,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step100363 : Forces 17 181 16 [1,3,0,10,0,12,6,13,15,11,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4283586cc5a862d22d682239482c518828c2),(278,p 0x2141ac3662d431691e314824418820c2),(278,p 0xb5ac294a1c318818c2),(1111,p 0x5ad6)] ?_
  decide +kernel

theorem step100364 : Forces 17 181 16 [1,3,0,10,0,12,6,13,0,11,15,8,0,9,5,2] [] Required := by
  refine priced 10003 [(417,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(416,p 0x2139ac2e525025271e314824418820c2),(417,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step100365 : Forces 17 181 16 [1,3,0,10,0,12,6,13,0,11,0,8,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step79767 : Forces 17 181 15 [1,3,0,10,0,12,6,13,0,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step100360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100361⟩, True.intro⟩, step100362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100363⟩, True.intro⟩, step100364⟩, True.intro⟩, step100365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63730 : Forces 17 181 14 [1,3,0,10,0,12,6,13,0,11,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step79767
  decide +kernel

theorem step63731 : Forces 17 181 14 [1,3,0,10,0,12,6,0,13,11,0,8,0,9,5,2] [] Required := by
  refine priced 9997 [(227,p 0x2141ac4282d4356932620e2d062641483c718838c2),(568,p 0x2141ac3662d431692a520e25061e39482c518828c2),(114,p 0x2141ac3662d431692a520e25061e39482c418820c2),(682,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step63732 : Forces 17 181 14 [1,3,0,10,0,12,6,0,0,11,13,8,0,9,5,2] [] Required := by
  refine priced 9997 [(536,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(77,p 0x10a0d60e6acba64a0e21061a294824418820c2),(115,p 0x6b5a4c8420294a1c318818c2),(383,p 0x2642101c318818c2)] ?_
  decide +kernel

theorem step63733 : Forces 17 181 14 [1,3,0,10,0,12,6,0,0,11,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step41555 : Forces 17 181 13 [1,3,0,10,0,12,6,0,0,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step63727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63728⟩, True.intro⟩, step63729⟩, True.intro⟩, True.intro⟩, step63730⟩, step63731⟩, True.intro⟩, step63732⟩, True.intro⟩, step63733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63734 : Forces 17 181 14 [1,3,0,10,0,0,6,12,0,11,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step63735 : Forces 17 181 14 [1,3,13,10,0,0,6,12,0,11,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step63736 : Forces 17 181 14 [1,3,0,10,13,0,6,12,0,11,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(192,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(193,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(577,p 0x2141ac3662d464b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step100366 : Forces 17 181 16 [1,3,0,10,0,13,6,12,0,11,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step100367 : Forces 17 181 16 [1,3,15,10,0,13,6,12,0,11,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step100368 : Forces 17 181 16 [1,3,0,10,15,13,6,12,0,11,0,8,0,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step100369 : Forces 17 181 16 [1,3,0,10,0,13,6,12,15,11,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4283586cc5a862d22d682239482c518828c2),(278,p 0x2141ac3662d431691e314824418820c2),(278,p 0xb5ac294a1c318818c2),(1111,p 0x5ad6)] ?_
  decide +kernel

theorem step100370 : Forces 17 181 16 [1,3,0,10,0,13,6,12,0,11,15,8,0,9,5,2] [] Required := by
  refine priced 9997 [(504,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(168,p 0x2139ac2a525025271a294824418820c2),(420,p 0x1ad6894a4294a1c318818c2),(169,p 0x94a418c6)] ?_
  decide +kernel

theorem step100371 : Forces 17 181 16 [1,3,0,10,0,13,6,12,0,11,0,8,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step79768 : Forces 17 181 15 [1,3,0,10,0,13,6,12,0,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step100366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100367⟩, True.intro⟩, step100368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100369⟩, True.intro⟩, step100370⟩, True.intro⟩, step100371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63737 : Forces 17 181 14 [1,3,0,10,0,13,6,12,0,11,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step79768
  decide +kernel

theorem step63738 : Forces 17 181 14 [1,3,0,10,0,0,6,12,13,11,0,8,0,9,5,2] [] Required := by
  refine priced 5002 [(44,p 0x2141ac4282d4356918b40c59cbaa49483c718838c2),(307,p 0x2141ac3662d4316916b40b59c9a239482c518828c2),(263,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step63739 : Forces 17 181 14 [1,3,0,10,0,0,6,12,0,11,13,8,0,9,5,2] [] Required := by
  refine priced 10001 [(231,p 0x2141ac20d5906a8c98940c49cba641483c718838c2),(538,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(77,p 0x1ad6894a4796294824418820c2),(308,p 0x6b5a25291e294a24318818c2)] ?_
  decide +kernel

theorem step63740 : Forces 17 181 14 [1,3,0,10,0,0,6,12,0,11,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step41556 : Forces 17 181 13 [1,3,0,10,0,0,6,12,0,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step63734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63735⟩, True.intro⟩, step63736⟩, step63737⟩, True.intro⟩, True.intro⟩, step63738⟩, True.intro⟩, step63739⟩, True.intro⟩, step63740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41557 : Forces 17 181 13 [1,3,0,10,0,0,6,0,12,11,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(128,p 0x4283588505a872d264c41cba641483c718838c2),(769,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(129,p 0x42735864c5a862d254941c89e314824418820c2),(128,p 0x325ad421081e294a1c318818c2)] ?_
  decide +kernel

theorem step41558 : Forces 17 181 13 [1,3,0,10,0,0,6,0,0,11,12,8,0,9,5,2] [] Required := by
  refine priced 10002 [(163,p 0x42835841ab20d51b64c41cba641483c718838c2),(262,p 0x42835841ab20d51b64c41caa641483c718838c2),(163,p 0x42835841ab1ad51964b41c9a239482c518828c2),(147,p 0xe9ad6154c841c796294824418820c2),(213,p 0x1ad6954c841c796294824418820c2)] ?_
  decide +kernel

theorem step41559 : Forces 17 181 13 [1,3,0,10,0,0,6,0,0,11,0,8,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step21622 : Forces 17 181 12 [1,3,0,10,0,0,6,0,0,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step41552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41553⟩, True.intro⟩, step41554⟩, step41555⟩, True.intro⟩, step41556⟩, step41557⟩, True.intro⟩, step41558⟩, True.intro⟩, step41559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21623 : Forces 17 181 12 [1,3,0,10,0,0,6,0,0,0,11,8,0,9,5,2] [] Required := by
  refine priced 10006 [(169,p 0x8506b0835685b64c41cba641483c718838c2),(112,p 0x8506b0835675964c41caa641483c718838c2),(56,p 0x8506b083566d95cb41c9a239482c518828c2),(450,p 0x8506b073566595ca41c99e39482c518828c2),(112,p 0x1ad6974d121071e294a24318818c2),(112,p 0x1ad6954d121071e294a24318818c2),(113,p 0x1ad6954d121071e294a1c318818c2)] ?_
  decide +kernel

theorem step21624 : Forces 17 181 12 [1,3,0,10,0,0,6,0,0,0,0,8,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x216d964b41caa6394834618830c2),(4,p 0x216d95cb41caa2394834618830c2),(12,p 0x1d6d95ca41c9a2394834518828c2),(8,p 0x1965754941c89e294824418820c2),(4,p 0x65755121071e314a1c318818c2),(2,p 0x1755321081a294a1c318818c2)] ?_
  decide +kernel

theorem step8915 : Forces 17 181 11 [1,3,0,10,0,0,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21617⟩, True.intro⟩, step21618⟩, step21619⟩, True.intro⟩, step21620⟩, step21621⟩, step21622⟩, step21623⟩, True.intro⟩, step21624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8916 : Forces 17 181 11 [1,3,0,0,10,0,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine priced 999996 [(22222,p 0x10a0d62185b64c41ca9462913c718838c2),(44445,p 0x10a0d61d6595ca41c990628f2c518828c2),(17777,p 0x10a0d61d65954a41c890628f2c518828c2),(35556,p 0x5d54c8420318c1c318818c2)] ?_
  decide +kernel

theorem step8917 : Forces 17 181 11 [1,3,0,0,0,10,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 5 7 13 16 16 ?_
  decide +kernel

theorem step8918 : Forces 17 181 11 [1,3,0,0,0,0,6,10,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 6 8 13 16 16 ?_
  decide +kernel

end Pure17L181
