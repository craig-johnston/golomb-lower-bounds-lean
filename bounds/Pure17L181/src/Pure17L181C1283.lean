import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13594 : Forces 17 181 11 [1,6,0,0,0,0,9,0,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32c9683954cf34618830c2),(4,p 0x430a0d621356a32b96839544f34618830c2),(12,p 0x430a0d61d356a32b94839344f34518828c2),(8,p 0x4309ad619316a2ea9283913cb24418820c2),(4,p 0x109ad6992d6a2a890838f3491c318818c2),(2,p 0x109ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step30938 : Forces 17 181 12 [1,6,10,0,0,0,9,0,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step30939 : Forces 17 181 12 [1,6,10,11,0,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step30940 : Forces 17 181 12 [1,6,10,0,11,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(98,p 0x10c283588505a8db25a0e54a31488e41872083902),(392,p 0x10c283586cd5a8cae520e4c831478c41852082902),(392,p 0x10c283586cd5a8cae520e44831468a41852082902),(196,p 0x426b5a64b5a8aa2420e3c63142108),(295,p 0x426b5a5cb5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step56325 : Forces 17 181 13 [1,6,10,0,0,11,9,0,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step56326 : Forces 17 181 13 [1,6,10,12,0,11,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(68,p 0x86141ac4282d46d9310716831120a40e51872883942),(440,p 0x86141ac3a6ad465729071483111ca40c51852882942),(102,p 0x86141ac3a6ad465729071283111ca40c51852882942),(170,p 0x86141ac366ad4657290712830f1ca40c51852882942),(169,p 0x10c26b5864c5a8aaa420e21061a2948),(339,p 0x84d6b4c96b51544841c314a)] ?_
  decide +kernel

theorem step56327 : Forces 17 181 13 [1,6,10,0,12,11,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10005 [(189,p 0x86141ac4282d46d9310716830a41488e41872083902),(188,p 0x86141ac3a6ad4657290714830841478c41852082902),(189,p 0x86141ac3a6ad4657290712830841478c41852082902),(189,p 0x86141ac366ad4657290712830841478c41852082902),(188,p 0x216cd6b0b96b51544841c2108),(378,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step56328 : Forces 17 181 13 [1,6,10,0,0,11,9,12,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x86141ac4282d46cc4a0624e2d262a88e41872083902),(257,p 0x86141ac366ad464b4a0524e29262268c41852082902),(598,p 0x2184d6b0c98b51529281e58841842082102),(86,p 0x2135ad2e5ad429291a2108)] ?_
  decide +kernel

theorem step56329 : Forces 17 181 13 [1,6,10,0,0,11,9,0,12,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step56330 : Forces 17 181 13 [1,6,10,0,0,11,9,0,0,4,12,8,0,0,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step56331 : Forces 17 181 13 [1,6,10,0,0,11,9,0,0,4,0,8,12,0,3,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step56332 : Forces 17 181 13 [1,6,10,0,0,11,9,0,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step30941 : Forces 17 181 12 [1,6,10,0,0,11,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step56325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56326⟩, step56327⟩, True.intro⟩, True.intro⟩, step56328⟩, step56329⟩, True.intro⟩, step56330⟩, True.intro⟩, step56331⟩, step56332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56333 : Forces 17 181 13 [1,6,10,0,0,0,9,11,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step56334 : Forces 17 181 13 [1,6,10,12,0,0,9,11,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(715,p 0x85d35ac3262d454a4a089a2948)] ?_
  decide +kernel

theorem step56335 : Forces 17 181 13 [1,6,10,0,12,0,9,11,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 200 [(3,p 0x86141ac4282d46cc4a0624e5ca31489041872083902),(1,p 0x86141ac4282d464c4a05a4e54a31489041872083902),(4,p 0x86141ac366ad464b4a0524e54831478c41852082902),(9,p 0x86141ac366ad464b4a0524e44831468a41852082902),(3,p 0x109ad6972d6a1494863182108),(7,p 0xf738318c)] ?_
  decide +kernel

theorem step56336 : Forces 17 181 13 [1,6,10,0,0,12,9,11,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0x86141ac4282d46cc4a0624e2d262a89041872083902),(209,p 0x86141ac366ad464b4a0524e29262268c41852082902),(208,p 0x86141ac366ad464b4a0524e25262268a41852082902),(417,p 0x2184d6b0c98b51529281e58841842082102),(208,p 0x2135ad2e5ad42529162108)] ?_
  decide +kernel

theorem step56337 : Forces 17 181 13 [1,6,10,0,0,0,9,11,12,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step56338 : Forces 17 181 13 [1,6,10,0,0,0,9,11,0,4,12,8,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step56339 : Forces 17 181 13 [1,6,10,0,0,0,9,11,0,4,0,8,12,0,3,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step56340 : Forces 17 181 13 [1,6,10,0,0,0,9,11,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step30942 : Forces 17 181 12 [1,6,10,0,0,0,9,11,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step56333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56334⟩, step56335⟩, step56336⟩, True.intro⟩, True.intro⟩, step56337⟩, True.intro⟩, step56338⟩, True.intro⟩, step56339⟩, step56340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30943 : Forces 17 181 12 [1,6,10,0,0,0,9,0,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(213,p 0x10c283588505a86ad264c41cbaa88e41872083902),(107,p 0x10c283586cd5a862d25ca41caa278c41852082902),(213,p 0x10c283586cd5a862d25ca41ca9e78c41852082902),(107,p 0x10c283586cd5a862d25ca41ca9e68a41852082902),(160,p 0x10c283586cd5a862d25ca41c89e68a41852082902),(53,p 0x2135ad16b5884207962108),(400,p 0x2135ad16b5884206962108),(54,p 0x426b5a21081a294a)] ?_
  decide +kernel

theorem step30944 : Forces 17 181 12 [1,6,10,0,0,0,9,0,0,4,11,8,0,0,3,2] [] Required := by
  refine priced 9996 [(449,p 0x10c2835841ab20d51b64c41cba278e41872083902),(225,p 0x10c2735835ab1ad5195ca41c89e68a41852082902),(225,p 0x109ad69544841c79a2108),(337,p 0x426b5a4c84206962108)] ?_
  decide +kernel

theorem step30945 : Forces 17 181 12 [1,6,10,0,0,0,9,0,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 10005 [(39,p 0x10a0e6907310a0b51b6cc41cbaa88e41862083102),(96,p 0x10a0e690730e9ab5195ca41caa278c41852082902),(655,p 0x10a0e690730e9ab5195ca41c9a278c41852082902),(96,p 0x10a0e690730d9ab5195ca41c9a258a41842082102),(116,p 0x10a0e690730d9ab51754941c89e58841842082102)] ?_
  decide +kernel

theorem step30946 : Forces 17 181 12 [1,6,10,0,0,0,9,0,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step13595 : Forces 17 181 11 [1,6,10,0,0,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step30938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30939⟩, step30940⟩, step30941⟩, True.intro⟩, step30942⟩, step30943⟩, True.intro⟩, step30944⟩, True.intro⟩, step30945⟩, step30946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13596 : Forces 17 181 11 [1,6,0,10,0,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10005 [(128,p 0x218506b10a0b51b64c41caa241483c718838c2),(85,p 0x218506b10a0b51964c41caa241483c618830c2),(425,p 0x218506b0d9ab5195ca41caa2394834518828c2),(85,p 0x218506b0d9ab5195ca41c99e39482c518828c2),(86,p 0x218506b0d98b51954a41c89e31482c518828c2),(85,p 0x2184d6b0c98b51554841c89a294824418820c2),(170,p 0x2135ad325ad455121071e294a24318818c2)] ?_
  decide +kernel

theorem step13597 : Forces 17 181 11 [1,6,0,0,10,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(270,p 0x218506b10a0b51b64c41ca9462913c718838c2),(135,p 0x218506b0e9ab5195ca41ca90628f34518828c2),(136,p 0x218506b0e9ab5195ca41c990628f34518828c2),(135,p 0x218506b0d98b5195ca41c990628d2c518828c2),(135,p 0x218506b0d98b5195ca41c890628d2c518828c2),(811,p 0xe73818c6)] ?_
  decide +kernel

theorem step13598 : Forces 17 181 11 [1,6,0,0,0,10,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10006 [(277,p 0x218506b10a0b51b64c41c520c4d13c718838c2),(316,p 0x218506b0d9ab5195ca41c520c44f34518828c2),(198,p 0x218506b0d98b51754a41c420c3cd2c418820c2),(79,p 0x426b5a5cb5a8aa2420e2c924318818c2),(276,p 0x426b5a5cb5a8aa2420e2c91c318818c2),(158,p 0xe73818c6)] ?_
  decide +kernel

theorem step13599 : Forces 17 181 11 [1,6,0,0,0,0,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9996 [(91,p 0x218506b10a0b51b312818939755144718838c2),(68,p 0x218506b10a0b51931281893954d13c618830c2),(547,p 0x218506b0d9ab5192d2814939344f2c518828c2),(68,p 0x218506b0d9ab5192d2814939344d2c518828c2),(114,p 0x2184d6b0c98b51529281293913cb24418820c2),(46,p 0x10c26b5864c5a8a94941134b24418820c2),(23,p 0x10ba6b5864c5a8a94941134b24418820c2),(341,p 0x109ad6972d6a12948f2c91c318818c2)] ?_
  decide +kernel

theorem step13600 : Forces 17 181 11 [1,6,0,0,0,0,9,0,10,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(235,p 0x218506b10a0b50e5a4c9883975513c718838c2),(236,p 0x218506b0d9ab50c5a4b9483953cf34518828c2),(470,p 0x2184f6b0c98b50c5a4a9483913cd2c418820c2),(118,p 0x426b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step13601 : Forces 17 181 11 [1,6,0,0,0,0,9,0,0,4,10,8,0,0,3,2] [] Required := by
  refine priced 10002 [(403,p 0x218506b0835641aa36c9883974513c718838c2),(134,p 0x218506b0735635aa32c98839544f34518828c2),(134,p 0x2184e6b06b5635aa32b9483913cd2c518828c2),(470,p 0x84d6b4990840d2c91c318818c2)] ?_
  decide +kernel

theorem step13602 : Forces 17 181 11 [1,6,0,0,0,0,9,0,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x2141cd20e61d356a32b94839344f34518828c2),(167,p 0x2141cd20e61d356a32b9483933cb24418820c2)] ?_
  decide +kernel

theorem step30947 : Forces 17 181 12 [1,6,0,0,0,0,9,0,0,4,0,8,0,10,3,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step30948 : Forces 17 181 12 [1,6,11,0,0,0,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(241,p 0x8506b10a0b51b64c41caaa88e41872083902),(120,p 0x8506b0d98b51954a41c8a268a41852082902),(241,p 0x8506b0d98b51954a41c89e68a41852082902),(121,p 0x8506b0d98b51754a41c89e68a41852082902),(120,p 0x84e6b0c98b51554841c89e58841842082102),(844,p 0xd6b4b96b51544841c7962108),(120,p 0x84206962108)] ?_
  decide +kernel

theorem step30949 : Forces 17 181 12 [1,6,0,11,0,0,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10003 [(43,p 0x8506b10a0b51b64c41cba641483c718838c2),(177,p 0x8506b10a0b51964b41caa241483c618830c2),(380,p 0x8506b0d9ab5195ca41caa2394834518828c2),(86,p 0x8506b0d9ab5195ca41c9a239482c518828c2),(107,p 0x8506b0d98b51954a41c89e31482c518828c2),(70,p 0x8506b0c98b51954a41c89e31482c418820c2),(257,p 0x35ad325ad455121071e294a24318818c2)] ?_
  decide +kernel

theorem step30950 : Forces 17 181 12 [1,6,0,0,11,0,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9999 [(270,p 0x8506b10a0b51b64c41ca9462913c718838c2),(180,p 0x8506b0d9ab5195ca41c990628f2c518828c2),(361,p 0x8506b0d98b51954a41c890628d2c518828c2),(360,p 0x35ad2e5ad455121070e63091c318818c2)] ?_
  decide +kernel

theorem step30951 : Forces 17 181 12 [1,6,0,0,0,11,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9998 [(304,p 0x8506b10a0b51b64c41c520c4d13c718838c2),(190,p 0x8506b0d9ab5195ca41c520c44f34518828c2),(38,p 0x8506b0d9ab51954a41c4a0c44f34518828c2),(266,p 0x8506b0c98b51754a41c420c3cd2c418820c2),(39,p 0x6b5a64b5a8aa2420e2c924318818c2),(380,p 0x6b5a5cb5a8aa2420e2c91c318818c2)] ?_
  decide +kernel

theorem step56341 : Forces 17 181 13 [1,6,0,0,0,0,9,11,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step56342 : Forces 17 181 13 [1,6,12,0,0,0,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10004 [(435,p 0x4283586cd5a8c94940a49c8a268a41852082902),(435,p 0x4283586cc5a8b94940a49c8a268a41852082902),(1739,p 0xd6b4b96b50a4a47962108),(434,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step56343 : Forces 17 181 13 [1,6,0,12,0,0,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(74,p 0x4283588505a8c98940b49caa241483c618830c2),(74,p 0x4283588505a8c98940b49caa2414834618830c2),(74,p 0x42835884f5a8c98940b49caa2414834618830c2),(259,p 0x4283586cd5a8c96940a49caa2394834518828c2),(260,p 0x4283586cd5a8c96940a49c9a239482c518828c2),(37,p 0x4283586cc5a8c96940a49c8a239482c518828c2),(333,p 0x1d35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step56344 : Forces 17 181 13 [1,6,0,0,12,0,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9997 [(98,p 0x4283588505a8c98940c49ca94629144718838c2),(196,p 0x4283588505a8c98940c49ca9462913c618830c2),(588,p 0x4283586cc5a8c96940a49c890628d2c518828c2),(589,p 0x631818c6)] ?_
  decide +kernel

theorem step56345 : Forces 17 181 13 [1,6,0,0,0,12,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(263,p 0x4283588505a8d98940c49c5a4c5513c718838c2),(53,p 0x4283588505a8c98940b49c524c4513c618830c2),(263,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(210,p 0x2139ac3262d454a4a04a4e3cb24418820c2),(158,p 0x109ad619316a2a525034b24418820c2)] ?_
  decide +kernel

theorem step56346 : Forces 17 181 13 [1,6,0,0,0,0,9,11,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 34 [(1,p 0x42835884d5a862d2316816b3954cf34618830c2),(1,p 0x2141ac3a6ad4316916b41344f34518828c2),(2,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step56347 : Forces 17 181 13 [1,6,0,0,0,0,9,11,0,4,12,8,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step56348 : Forces 17 181 13 [1,6,0,0,0,0,9,11,0,4,0,8,12,10,3,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step30952 : Forces 17 181 12 [1,6,0,0,0,0,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step56341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56342⟩, step56343⟩, step56344⟩, step56345⟩, True.intro⟩, True.intro⟩, step56346⟩, True.intro⟩, step56347⟩, True.intro⟩, step56348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30953 : Forces 17 181 12 [1,6,0,0,0,0,9,0,11,4,0,8,0,10,3,2] [] Required := by
  refine collision 8 10 13 16 15 ?_
  decide +kernel

theorem step30954 : Forces 17 181 12 [1,6,0,0,0,0,9,0,0,4,11,8,0,10,3,2] [] Required := by
  refine collision 9 11 13 16 15 ?_
  decide +kernel

theorem step30955 : Forces 17 181 12 [1,6,0,0,0,0,9,0,0,4,0,8,11,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step13603 : Forces 17 181 11 [1,6,0,0,0,0,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step30947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30948⟩, step30949⟩, step30950⟩, step30951⟩, True.intro⟩, step30952⟩, step30953⟩, True.intro⟩, step30954⟩, True.intro⟩, step30955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4759 : Forces 17 181 10 [1,6,0,0,0,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step13594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13595⟩, step13596⟩, step13597⟩, step13598⟩, True.intro⟩, step13599⟩, step13600⟩, True.intro⟩, step13601⟩, True.intro⟩, step13602⟩, step13603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13604 : Forces 17 181 11 [1,6,0,0,0,0,0,9,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262505d54cf34618830c2),(4,p 0x430a0d621356a325a505d544f34618830c2),(12,p 0x430a0d61d356a325a5055344f34518828c2),(8,p 0x4309ad619316a2e52504d13cb24418820c2),(4,p 0x426b5a64b5a8525244f3491c318818c2),(2,p 0x109ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step30956 : Forces 17 181 12 [1,6,10,0,0,0,0,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282eaa678c41862083102),(4,p 0x218506b109ab5192d282eaa278c41862083102),(12,p 0x218506b0e9ab5192d282a9a278c41852082902),(8,p 0x2184d6b0c98b51729282689e58841842082102),(4,p 0x2135ad325ad429292279a2108),(2,p 0x84d6b45ad625291e6962108)] ?_
  decide +kernel

theorem step30957 : Forces 17 181 12 [1,6,10,11,0,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8c9694154d11ca40c51852882942),(769,p 0x85b35ac325ad45494a089e314a)] ?_
  decide +kernel

theorem step30958 : Forces 17 181 12 [1,6,10,0,11,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(127,p 0x10c283588505a8d98941954a31488e41872083902),(506,p 0x10c283586cd5a8c9694154c831468c41852082902),(253,p 0x10c283586cd5a8c96941544831468c41852082902),(253,p 0x109ad6992d6a1494913c63142108),(253,p 0x3dce1e318c)] ?_
  decide +kernel

theorem step56349 : Forces 17 181 13 [1,6,10,0,0,11,0,9,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56350 : Forces 17 181 13 [1,6,10,12,0,11,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(84,p 0x86141ac4282d46cc4a0b94731120a40e51862883142),(378,p 0x86141ac3a6ad464c4a0a9473111ca40c51862883142),(168,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(631,p 0x10be6b5864c5a8a94941120e61a2948),(42,p 0x426b5a64b5a85252447398314a)] ?_
  decide +kernel

theorem step56351 : Forces 17 181 13 [1,6,10,0,12,11,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x86141ac4282d46cc4a0c96730a39489041872083902),(1,p 0x86141ac4282d464c4a0b94730a39488e41862083102),(4,p 0x86141ac366ad464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step73510 : Forces 17 181 14 [1,6,10,0,0,11,12,9,0,4,0,8,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step73511 : Forces 17 181 14 [1,6,10,13,0,11,12,9,0,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step73512 : Forces 17 181 14 [1,6,10,0,13,11,12,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 101 [(3,p 0x430a0d621416a366250312716930a49489041872083902),(3,p 0x218506b0d9ab5192d2814938a49868c41852082902),(1,p 0x10c283586cd5a8b94940a49c68c41852082902),(1,p 0x10c283586cd5a8b94940a49c68a41842082102),(11,p 0x739c)] ?_
  decide +kernel

theorem step73513 : Forces 17 181 14 [1,6,10,0,0,11,12,9,13,4,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step73514 : Forces 17 181 14 [1,6,10,0,0,11,12,9,0,4,13,8,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step73515 : Forces 17 181 14 [1,6,10,0,0,11,12,9,0,4,0,8,13,0,3,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step73516 : Forces 17 181 14 [1,6,10,0,0,11,12,9,0,4,0,8,0,13,3,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step56352 : Forces 17 181 13 [1,6,10,0,0,11,12,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73511⟩, step73512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73513⟩, True.intro⟩, step73514⟩, True.intro⟩, step73515⟩, step73516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56353 : Forces 17 181 13 [1,6,10,0,0,11,0,9,12,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step56354 : Forces 17 181 13 [1,6,10,0,0,11,0,9,0,4,12,8,0,0,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step56355 : Forces 17 181 13 [1,6,10,0,0,11,0,9,0,4,0,8,12,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x85073483988505a8d9a94192ce62a88e41872083902),(4,p 0x850734839874d5a8c96941524e62278c41852082902),(2,p 0x85073483986cd5a8c96941524e62268a41852082902),(3,p 0x85073483986cd5a8b94941520e61e68a41842082102)] ?_
  decide +kernel

theorem step56356 : Forces 17 181 13 [1,6,10,0,0,11,0,9,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step30959 : Forces 17 181 12 [1,6,10,0,0,11,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step56349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56350⟩, step56351⟩, True.intro⟩, step56352⟩, True.intro⟩, step56353⟩, True.intro⟩, step56354⟩, True.intro⟩, step56355⟩, step56356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56357 : Forces 17 181 13 [1,6,10,0,0,0,11,9,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step56358 : Forces 17 181 13 [1,6,10,12,0,0,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(715,p 0x85d35ac3262d454a4a089a2948)] ?_
  decide +kernel

theorem step56359 : Forces 17 181 13 [1,6,10,0,12,0,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 200 [(3,p 0x86141ac4282d46cc4a0624e5ca31489041872083902),(1,p 0x86141ac4282d464c4a05a4e54a31489041872083902),(4,p 0x86141ac366ad464b4a0524e54831478c41852082902),(9,p 0x86141ac366ad464b4a0524e44831468a41852082902),(3,p 0x109ad6972d6a1494863182108),(7,p 0xf738318c)] ?_
  decide +kernel

theorem step73517 : Forces 17 181 14 [1,6,10,0,0,12,11,9,0,4,0,8,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step73518 : Forces 17 181 14 [1,6,10,13,0,12,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step73519 : Forces 17 181 14 [1,6,10,0,13,12,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 101 [(3,p 0x430a0d621416a366250312716930a49489041872083902),(3,p 0x218506b0d9ab5192d2814938a49868c41852082902),(1,p 0x10c283586cd5a8b94940a49c68c41852082902),(1,p 0x10c283586cd5a8b94940a49c68a41842082102),(11,p 0x739c)] ?_
  decide +kernel

theorem step73520 : Forces 17 181 14 [1,6,10,0,0,12,11,9,13,4,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step73521 : Forces 17 181 14 [1,6,10,0,0,12,11,9,0,4,13,8,0,0,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step73522 : Forces 17 181 14 [1,6,10,0,0,12,11,9,0,4,0,8,13,0,3,2] [] Required := by
  refine priced 10006 [(26,p 0x42839a41cc4282d47cd4a06a4e31262a88e41872083902),(51,p 0x42839a41cc3a6ad464c4a0524e29262278c41852082902),(692,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(52,p 0x42839a41cc3a6ad464b4a0524e25262268a41842082102),(51,p 0x2141cd20e61b356a325a5029272258a41842082102),(77,p 0x2141cd20e61b356a2e525029272258a41842082102),(51,p 0x2141cd20e61b356a2e525029271e58841842082102)] ?_
  decide +kernel

theorem step73523 : Forces 17 181 14 [1,6,10,0,0,12,11,9,0,4,0,8,0,13,3,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step56360 : Forces 17 181 13 [1,6,10,0,0,12,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73518⟩, step73519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73520⟩, True.intro⟩, step73521⟩, True.intro⟩, step73522⟩, step73523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56361 : Forces 17 181 13 [1,6,10,0,0,0,11,9,12,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step56362 : Forces 17 181 13 [1,6,10,0,0,0,11,9,0,4,12,8,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step56363 : Forces 17 181 13 [1,6,10,0,0,0,11,9,0,4,0,8,12,0,3,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step56364 : Forces 17 181 13 [1,6,10,0,0,0,11,9,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step30960 : Forces 17 181 12 [1,6,10,0,0,0,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step56357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56358⟩, step56359⟩, step56360⟩, True.intro⟩, True.intro⟩, step56361⟩, True.intro⟩, step56362⟩, True.intro⟩, step56363⟩, step56364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30961 : Forces 17 181 12 [1,6,10,0,0,0,0,9,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(376,p 0x10c283586cd5a862d231682eaa278c41862083102),(47,p 0x10c283586cd5a862d231682eaa268a41852082902),(375,p 0x10c283586cd5a862d231682aaa268a41852082902),(94,p 0x10c283586cd5a862d231682a89a68a41842082102),(657,p 0x426b5a2d6b1e6962108)] ?_
  decide +kernel

theorem step30962 : Forces 17 181 12 [1,6,10,0,0,0,0,9,0,4,11,8,0,0,3,2] [] Required := by
  refine priced 200 [(3,p 0x10c2835841ab20d519312832aa688e41862083102),(2,p 0x10c2835841ab1cd51931282eaa688c41862083102),(1,p 0x10c2835841ab1ad51931282eaa688c41862083102),(6,p 0x10c2835841ab1ad51931282eaa278c41862083102),(2,p 0x10c2835841ab1ad51931282e9a268c41852082902),(2,p 0x109ad69525282289658841842082102),(5,p 0x426b5a2529226962108)] ?_
  decide +kernel

theorem step30963 : Forces 17 181 12 [1,6,10,0,0,0,0,9,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 10003 [(16,p 0x10a0e6907310a0b51b352832ba688e41862083102),(24,p 0x10a0e6907310a0b51b31282eaa278c41852082902),(730,p 0x10a0e690730e9ab5192d282a9a278c41852082902),(24,p 0x10a0e690730e9ab5192d282a9a268c41852082902),(199,p 0x10a0e690730d9ab5172d282a9a258a41842082102),(8,p 0x10a0e690730d9ab51729282689a48841842082102),(47,p 0x2d6b22318c)] ?_
  decide +kernel

theorem step30964 : Forces 17 181 12 [1,6,10,0,0,0,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step13605 : Forces 17 181 11 [1,6,10,0,0,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step30956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30957⟩, step30958⟩, step30959⟩, step30960⟩, True.intro⟩, step30961⟩, True.intro⟩, step30962⟩, True.intro⟩, step30963⟩, step30964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13606 : Forces 17 181 11 [1,6,0,10,0,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 84 [(1,p 0x218506b10a0b519312832aa2414834618830c2),(2,p 0x218506b109ab51931282eaa2414834618830c2),(1,p 0x218506b0e9ab5192d282a9a2394834518828c2),(2,p 0x218506b0d98b5192d282a9a2394834518828c2),(2,p 0x2184d6b0c98b51529282689a294824418820c2),(1,p 0x2174d6b0c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step13607 : Forces 17 181 11 [1,6,0,0,10,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(8,p 0x218506b10a0b51b312832b94629144718838c2),(342,p 0x218506b10a0b51931282ea9462913c618830c2),(214,p 0x218506b0d98b5192d282a990628d34518828c2),(61,p 0x218506b0d98b5192d282a890628d34518828c2),(213,p 0x218506b0d98b5192d282a890628d2c518828c2),(61,p 0x10738b96b50a4a488c63091c318818c2),(53,p 0x7b9c3c631818c6),(69,p 0x1ce70739c18c6)] ?_
  decide +kernel

theorem step30965 : Forces 17 181 12 [1,6,0,0,0,10,0,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step56365 : Forces 17 181 13 [1,6,11,0,0,10,0,9,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56366 : Forces 17 181 13 [1,6,11,12,0,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(84,p 0x86141ac4282d46cc4a0b94731120a40e51862883142),(378,p 0x86141ac3a6ad464c4a0a9473111ca40c51862883142),(168,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(631,p 0x10be6b5864c5a8a94941120e61a2948),(42,p 0x426b5a64b5a85252447398314a)] ?_
  decide +kernel

theorem step56367 : Forces 17 181 13 [1,6,11,0,12,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x86141ac4282d46cc4a0c96730a39489041872083902),(1,p 0x86141ac4282d464c4a0b94730a39488e41862083102),(4,p 0x86141ac366ad464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step56368 : Forces 17 181 13 [1,6,11,0,0,10,12,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(270,p 0x86141ac4282d46cc4a0624e2d262a89041872083902),(271,p 0x86141ac366ad464b4a0524e29262268a41852082902),(540,p 0x2184d6b0c98b51529281e58841842082102)] ?_
  decide +kernel

theorem step56369 : Forces 17 181 13 [1,6,11,0,0,10,0,9,12,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x86141ac366ad4316916b41528e62268c41852082902),(477,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step56370 : Forces 17 181 13 [1,6,11,0,0,10,0,9,0,4,12,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x2135ad1294911ce6162108)] ?_
  decide +kernel

theorem step56371 : Forces 17 181 13 [1,6,11,0,0,10,0,9,0,4,0,8,12,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x85073483988505a8d9a94192ce62a88e41872083902),(4,p 0x850734839874d5a8c96941524e62278c41852082902),(2,p 0x85073483986cd5a8c96941524e62268a41852082902),(3,p 0x85073483986cd5a8b94941520e61e68a41842082102)] ?_
  decide +kernel

theorem step56372 : Forces 17 181 13 [1,6,11,0,0,10,0,9,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step30966 : Forces 17 181 12 [1,6,11,0,0,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step56365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56366⟩, step56367⟩, True.intro⟩, step56368⟩, True.intro⟩, step56369⟩, True.intro⟩, step56370⟩, True.intro⟩, step56371⟩, step56372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30967 : Forces 17 181 12 [1,6,0,11,0,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(59,p 0x10c2835884f5a8c98941728e62241483c618830c2),(137,p 0x10c2835884f5a8c98941728e622414834618830c2),(58,p 0x10c2835874d5a8c98941728e622414834618830c2),(196,p 0x10c2835874d5a8c98941528e622394834518828c2),(39,p 0x10c283586cd5a8c98941528e622394834518828c2),(255,p 0x10c283586cd5a8c96941524e622394834518828c2),(332,p 0x10be6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step30968 : Forces 17 181 12 [1,6,0,0,11,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(385,p 0x10c283588505a8c98941728e61472913c618830c2),(384,p 0x10c283586cd5a8c96941524e610728f34518828c2),(769,p 0xe73818c6)] ?_
  decide +kernel

theorem step30969 : Forces 17 181 12 [1,6,0,0,0,10,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 4999 [(169,p 0x10c283588505a8d98940c49c5a4c55144718838c2),(19,p 0x10c283586cd5a8c96940a49c524c44d2c418820c2),(19,p 0x10c2835864c5a8b94940a49c4a4c44d2c418820c2),(94,p 0x86139ac3262d454a4a04a4e3cb24418820c2),(150,p 0x86135ac3262d454a4a04a4e3cb24418820c2),(94,p 0x4309ad619316a2a52503cb24418820c2)] ?_
  decide +kernel

theorem step30970 : Forces 17 181 12 [1,6,0,0,0,10,0,9,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(162,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(65,p 0x10c283586cd5a862d231682a51cc44f34618830c2),(130,p 0x10c283586cd5a862d231682a51cc44d34518828c2),(421,p 0x10c283586cd5a862d231682a51cc3cd34518828c2),(65,p 0x10c283586cc5a862d231682a51cc3cd34518828c2),(129,p 0x86141ac3262d42d692a51cc3cd24418820c2),(114,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30971 : Forces 17 181 12 [1,6,0,0,0,10,0,9,0,4,11,8,0,0,3,2] [] Required := by
  refine priced 10002 [(227,p 0x10c2835841ab20d51b31283259cc4d13c618830c2),(228,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(227,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(227,p 0x426b5a29292239cc3491c318818c2),(455,p 0x39ce1218c6)] ?_
  decide +kernel

theorem step30972 : Forces 17 181 12 [1,6,0,0,0,10,0,9,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 10000 [(231,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(19,p 0x10a0e690730e9ab5192d282a51cc44f34518828c2),(501,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(20,p 0x10a0e690730d9ab51729282a49cc44d24418820c2),(135,p 0x10a0e690730d9ab51729282641cc3cb24418820c2),(19,p 0x10a0e690730c98b51729282641cc3cb24418820c2),(77,p 0x850734c98b51729282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step56373 : Forces 17 181 13 [1,6,0,0,0,10,0,9,0,4,0,8,0,11,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step73524 : Forces 17 181 14 [1,6,12,0,0,10,0,9,0,4,0,8,0,11,3,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73525 : Forces 17 181 14 [1,6,12,13,0,10,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10000 [(714,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step73526 : Forces 17 181 14 [1,6,12,0,13,10,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10004 [(101,p 0x2141ac4282d46cc4a0b94730a39488e41862083102),(152,p 0x2141ac427ad464c4a0b94730a39488e41862083102),(101,p 0x2141ac427ad464c4a0b94730a39488c41862083102),(75,p 0x2141ac3a6ad464c4a0a94730839488c41862083102),(127,p 0x2141ac3a6ad464b4a0a94730839478c41852082902),(25,p 0x2141ac366ad464b4a0a94730839478c41852082902),(50,p 0x2141ac366ad464b4a0a92730839478c41852082902),(152,p 0x2141ac366ad464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step117451 : Forces 17 181 16 [1,6,12,0,0,10,13,9,0,4,0,8,0,11,3,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step117452 : Forces 17 181 16 [1,6,12,15,0,10,13,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 9997 [(53,p 0x10a0d621416a366250312716931520a41051872883942),(214,p 0x10a0d6213d6a3262502d2714931120a40e51862883142),(375,p 0x10a0d61b356a325a5029271493111ca40c51852882942),(534,p 0x7cd6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step117453 : Forces 17 181 16 [1,6,12,0,15,10,13,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10001 [(385,p 0x10a0d621416a3262502d2714930a49488e41862083102),(384,p 0x8506b0d9ab5192d2814938a49878c41852082902)] ?_
  decide +kernel

theorem step117454 : Forces 17 181 16 [1,6,12,0,0,10,13,9,15,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117455 : Forces 17 181 16 [1,6,12,0,0,10,13,9,0,4,15,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step117456 : Forces 17 181 16 [1,6,12,0,0,10,13,9,0,4,0,8,15,11,3,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step92933 : Forces 17 181 15 [1,6,12,0,0,10,13,9,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step117451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117452⟩, step117453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117454⟩, True.intro⟩, step117455⟩, True.intro⟩, step117456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73527 : Forces 17 181 14 [1,6,12,0,0,10,13,9,0,4,0,8,0,11,3,2] [] Required := by
  refine advance 13 15 ?_ step92933
  decide +kernel

theorem step73528 : Forces 17 181 14 [1,6,12,0,0,10,0,9,13,4,0,8,0,11,3,2] [] Required := by
  refine priced 5000 [(184,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(184,p 0x2141ac366ad4316916b41528e62268c41852082902),(92,p 0x2141ac3662d4316916b41524e61e68a41842082102),(31,p 0x84d6b0c98b51120e61a58841842082102),(153,p 0xd6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step73529 : Forces 17 181 14 [1,6,12,0,0,10,0,9,0,4,13,8,0,11,3,2] [] Required := by
  refine priced 10003 [(363,p 0x2141ac20d5906a8c9894172ce62688e41862083102),(259,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(155,p 0x84d6b0b94941120e61a58841842082102),(52,p 0x35ad2a4a504483986922106)] ?_
  decide +kernel

theorem step73530 : Forces 17 181 14 [1,6,12,0,0,10,0,9,0,4,0,8,13,11,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56374 : Forces 17 181 13 [1,6,12,0,0,10,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step73524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73525⟩, step73526⟩, True.intro⟩, step73527⟩, True.intro⟩, step73528⟩, True.intro⟩, step73529⟩, True.intro⟩, step73530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56375 : Forces 17 181 13 [1,6,0,12,0,10,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10002 [(189,p 0x4283588505a8c98941728e62241483c618830c2),(188,p 0x42835874d5a8c98941528e622394834618830c2),(189,p 0x42835874d5a8c98941528e622394834518828c2),(189,p 0x4283586cd5a8c96941528e622394834518828c2),(188,p 0x426b5864c5a8b94941120e61a294824418820c2),(378,p 0x739c18c6)] ?_
  decide +kernel

theorem step56376 : Forces 17 181 13 [1,6,0,0,12,10,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 50 [(1,p 0x4283588505a8c98941728e61472913c618830c2),(1,p 0x42835884d5a8c98941728e612728f34618830c2),(1,p 0x42835874d5a8c96941528e610728f34518828c2),(1,p 0x4283586cd5a8c96941524e610728f34518828c2)] ?_
  decide +kernel

theorem step56377 : Forces 17 181 13 [1,6,0,0,0,10,12,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10000 [(263,p 0x4283588505a8d98940c49c5a4c5513c718838c2),(53,p 0x4283588505a8c98940b49c524c4513c618830c2),(263,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(210,p 0x2139ac3262d454a4a04a4e3cb24418820c2),(158,p 0x109ad619316a2a525034b24418820c2)] ?_
  decide +kernel

theorem step56378 : Forces 17 181 13 [1,6,0,0,0,10,0,9,12,4,0,8,0,11,3,2] [] Required := by
  refine collision 8 10 13 16 16 ?_
  decide +kernel

theorem step56379 : Forces 17 181 13 [1,6,0,0,0,10,0,9,0,4,12,8,0,11,3,2] [] Required := by
  refine collision 9 11 13 16 16 ?_
  decide +kernel

theorem step56380 : Forces 17 181 13 [1,6,0,0,0,10,0,9,0,4,0,8,12,11,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step30973 : Forces 17 181 12 [1,6,0,0,0,10,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step56373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56374⟩, step56375⟩, step56376⟩, True.intro⟩, step56377⟩, True.intro⟩, step56378⟩, True.intro⟩, step56379⟩, True.intro⟩, step56380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13608 : Forces 17 181 11 [1,6,0,0,0,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step30965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30966⟩, step30967⟩, step30968⟩, True.intro⟩, step30969⟩, True.intro⟩, step30970⟩, True.intro⟩, step30971⟩, True.intro⟩, step30972⟩, step30973⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
