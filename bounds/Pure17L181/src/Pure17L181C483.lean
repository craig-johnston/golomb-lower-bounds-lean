import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21895 : Forces 17 181 12 [1,3,0,0,0,0,6,0,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step21896 : Forces 17 181 12 [1,3,11,0,0,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step42073 : Forces 17 181 13 [1,3,0,11,0,0,6,0,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step42074 : Forces 17 181 13 [1,3,12,11,0,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42075 : Forces 17 181 13 [1,3,0,11,12,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(259,p 0x4283588505a8cb2620e54931441883c718838c2),(23,p 0x42835884d5a8cb2620e54931441883c718838c2),(229,p 0x4283586cc5a8cae5a0e4c831439882c518828c2),(388,p 0x4283586cc5a8caa520e44731439882c518828c2),(71,p 0xc96b51544841c398c1c318818c2)] ?_
  decide +kernel

theorem step80247 : Forces 17 181 15 [1,3,0,11,0,12,6,0,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step80248 : Forces 17 181 15 [1,3,14,11,0,12,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step80249 : Forces 17 181 15 [1,3,0,11,14,12,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d46592d0714830941442083c718838c2),(1,p 0x10a0d61d356a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step80250 : Forces 17 181 15 [1,3,0,11,0,12,6,14,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 99 [(3,p 0x2141ac4282d464c4a0624e2d262641483c718838c2),(1,p 0x2141ac3662d464a4a0524e25262239482c518828c2),(6,p 0x109cd619316a2e525025271e314824418820c2),(1,p 0x109cd619316a2a525025271e294824418820c2),(1,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step126660 : Forces 17 181 17 [1,3,0,11,0,12,6,0,14,9,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step126661 : Forces 17 181 17 [1,3,16,11,0,12,6,0,14,9,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step126662 : Forces 17 181 17 [1,3,0,11,16,12,6,0,14,9,0,10,0,8,5,2] [] Required := by
  refine priced 9995 [(133,p 0x10a0d621416a1ab499310716830a4144a083c718838c2),(267,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(533,p 0x8506b0d98b50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step126663 : Forces 17 181 17 [1,3,0,11,0,12,6,16,14,9,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(805,p 0x4283586cc5a862d22d682239482c518828c2),(115,p 0x2141ac3662d431691e314824418820c2),(344,p 0x2135ac3262d42d691e294824418820c2)] ?_
  decide +kernel

theorem step154008 : Forces 17 181 18 [1,3,0,11,0,12,6,0,14,9,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step154009 : Forces 17 181 18 [1,3,17,11,0,12,6,0,14,9,16,10,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1ad595290712830f1ca40a51852882942),(1,p 0x6b5a44841c294a)] ?_
  decide +kernel

theorem step154010 : Forces 17 181 18 [1,3,0,11,17,12,6,0,14,9,16,10,0,8,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step154011 : Forces 17 181 18 [1,3,0,11,0,12,6,17,14,9,16,10,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step154012 : Forces 17 181 18 [1,3,0,11,0,12,6,0,14,9,16,10,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step126664 : Forces 17 181 17 [1,3,0,11,0,12,6,0,14,9,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step154008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154009⟩, True.intro⟩, step154010⟩, True.intro⟩, True.intro⟩, step154011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126665 : Forces 17 181 17 [1,3,0,11,0,12,6,0,14,9,0,10,16,8,5,2] [] Required := by
  refine priced 10002 [(235,p 0x4272d43169325a0e29062241483c618830c2),(176,p 0x426ad431692e5a0e290622394834618830c2),(58,p 0x3a6ad431692e520e250622394834518828c2),(30,p 0x3a62d431692e520e25061e394834518828c2),(146,p 0x3a62d431692e520e25061e39482c518828c2),(29,p 0x3262d431692e520e25061e39482c518828c2),(30,p 0x3262d431692a520e25061e39482c418820c2),(58,p 0x3262d42d692a4a0e21061e39482c418820c2),(88,p 0x3262d42d692a4a0e21061e314824418820c2),(59,p 0x3262d42d692a4a0e21061e294824418820c2),(88,p 0x3262d42d692a4a0e21061a294824418820c2),(59,p 0xc96b513210716294824418820c2)] ?_
  decide +kernel

theorem step100460 : Forces 17 181 16 [1,3,0,11,0,12,6,0,14,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step126660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126661⟩, True.intro⟩, step126662⟩, True.intro⟩, True.intro⟩, step126663⟩, True.intro⟩, True.intro⟩, step126664⟩, True.intro⟩, step126665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80251 : Forces 17 181 15 [1,3,0,11,0,12,6,0,14,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100460
  decide +kernel

theorem step80252 : Forces 17 181 15 [1,3,0,11,0,12,6,0,0,9,14,10,0,8,5,2] [] Required := by
  refine priced 10006 [(423,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(140,p 0x84e6b0baa4a0e21061e314824418820c2),(282,p 0x84e6b0ba64a0e21061e314824418820c2),(282,p 0x1ad69544841c294a24318818c2)] ?_
  decide +kernel

theorem step80253 : Forces 17 181 15 [1,3,0,11,0,12,6,0,0,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step63916 : Forces 17 181 14 [1,3,0,11,0,12,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80248⟩, True.intro⟩, step80249⟩, True.intro⟩, True.intro⟩, step80250⟩, step80251⟩, True.intro⟩, step80252⟩, True.intro⟩, step80253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42076 : Forces 17 181 13 [1,3,0,11,0,12,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63916
  decide +kernel

theorem step80254 : Forces 17 181 15 [1,3,0,11,0,0,6,12,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step80255 : Forces 17 181 15 [1,3,14,11,0,0,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step80256 : Forces 17 181 15 [1,3,0,11,14,0,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(93,p 0x2141ac4282d46cc4a0624e5ca31449883c718838c2),(374,p 0x2141ac3662d464b4a05a4e4c831439882c518828c2),(561,p 0x2141ac3662d45ca4a0524e44831439882c518828c2),(187,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step126666 : Forces 17 181 17 [1,3,0,11,0,14,6,12,0,9,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step126667 : Forces 17 181 17 [1,3,16,11,0,14,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step126668 : Forces 17 181 17 [1,3,0,11,16,14,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(227,p 0x8506b109cb519312818938a498524a3c718838c2),(455,p 0x42835874d5a8c96940a49c4a4c34518828c2),(227,p 0x42835864c5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step126669 : Forces 17 181 17 [1,3,0,11,0,14,6,12,16,9,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(805,p 0x4283586cc5a862d22d682239482c518828c2),(115,p 0x2141ac3662d431691e314824418820c2),(344,p 0x2135ac3262d42d691e294824418820c2)] ?_
  decide +kernel

theorem step154013 : Forces 17 181 18 [1,3,0,11,0,14,6,12,0,9,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step154014 : Forces 17 181 18 [1,3,17,11,0,14,6,12,0,9,16,10,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step154015 : Forces 17 181 18 [1,3,0,11,17,14,6,12,0,9,16,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835841ab1cd519312818938a4984a4a3c718838c2),(1,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step154016 : Forces 17 181 18 [1,3,0,11,0,14,6,12,17,9,16,10,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step154017 : Forces 17 181 18 [1,3,0,11,0,14,6,12,0,9,16,10,17,8,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step126670 : Forces 17 181 17 [1,3,0,11,0,14,6,12,0,9,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step154013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154014⟩, True.intro⟩, step154015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126671 : Forces 17 181 17 [1,3,0,11,0,14,6,12,0,9,0,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step100461 : Forces 17 181 16 [1,3,0,11,0,14,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step126666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126667⟩, True.intro⟩, step126668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126669⟩, True.intro⟩, step126670⟩, True.intro⟩, step126671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80257 : Forces 17 181 15 [1,3,0,11,0,14,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100461
  decide +kernel

theorem step80258 : Forces 17 181 15 [1,3,0,11,0,0,6,12,14,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(76,p 0x2141ac426ad4316918b40b59caa241482c518828c2),(153,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(458,p 0x10a0d619316a18b48b5a09a239482c518828c2),(153,p 0x10a0d619316a18b48b5a09a239482c418820c2),(458,p 0x84e6b0c98b50b5a489e294824418820c2),(1145,p 0x5ad6)] ?_
  decide +kernel

theorem step80259 : Forces 17 181 15 [1,3,0,11,0,0,6,12,0,9,14,10,0,8,5,2] [] Required := by
  refine priced 9999 [(139,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(139,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(555,p 0x2141ac1cd58d6a8c96940a49c9a239482c518828c2),(556,p 0x25291e294a1c318818c2)] ?_
  decide +kernel

theorem step80260 : Forces 17 181 15 [1,3,0,11,0,0,6,12,0,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step63917 : Forces 17 181 14 [1,3,0,11,0,0,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80255⟩, True.intro⟩, step80256⟩, step80257⟩, True.intro⟩, True.intro⟩, step80258⟩, True.intro⟩, step80259⟩, True.intro⟩, step80260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42077 : Forces 17 181 13 [1,3,0,11,0,0,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63917
  decide +kernel

theorem step42078 : Forces 17 181 13 [1,3,0,11,0,0,6,0,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(128,p 0x4283588505a872d264c41cba641483c718838c2),(769,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(129,p 0x42735864c5a862d254941c89e314824418820c2),(128,p 0x325ad421081e294a1c318818c2)] ?_
  decide +kernel

theorem step42079 : Forces 17 181 13 [1,3,0,11,0,0,6,0,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 41 [(1,p 0x42835841ab20d51b64c41cba641483c718838c2),(2,p 0x42835839ab1ad5195ca41c9a239482c518828c2),(1,p 0x1ad69544841c796294824318818c2),(1,p 0x6b5a55121071e294a24318818c2)] ?_
  decide +kernel

theorem step42080 : Forces 17 181 13 [1,3,0,11,0,0,6,0,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step21897 : Forces 17 181 12 [1,3,0,11,0,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42074⟩, True.intro⟩, step42075⟩, step42076⟩, True.intro⟩, step42077⟩, step42078⟩, True.intro⟩, step42079⟩, True.intro⟩, step42080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42081 : Forces 17 181 13 [1,3,0,0,11,0,6,0,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step42082 : Forces 17 181 13 [1,3,12,0,11,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42083 : Forces 17 181 13 [1,3,0,12,11,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(259,p 0x4283588505a8cb2620e54931441883c718838c2),(23,p 0x42835884d5a8cb2620e54931441883c718838c2),(229,p 0x4283586cc5a8cae5a0e4c831439882c518828c2),(388,p 0x4283586cc5a8caa520e44731439882c518828c2),(71,p 0xc96b51544841c398c1c318818c2)] ?_
  decide +kernel

theorem step42084 : Forces 17 181 13 [1,3,0,0,11,12,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(265,p 0x4283588505a8db2620e29061482913c718838c2),(105,p 0x42835884e5a8cb25a0e29061482913c718838c2),(318,p 0x42835874d5a8caa520e250610828f2c518828c2),(423,p 0x6b5a2d6b2a89083891c318818c2),(106,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step42085 : Forces 17 181 13 [1,3,0,0,11,0,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x4283588505a8d98940c49ca9462913c718838c2),(513,p 0x42835874c5a8c96940a49c990628f2c518828c2),(513,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step80261 : Forces 17 181 15 [1,3,0,0,11,0,6,0,12,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step80262 : Forces 17 181 15 [1,3,14,0,11,0,6,0,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac3662d431692a520e4c831478a41852082902),(714,p 0x2141ac3662d431692a520e44731468a41852082902),(358,p 0x35ad16b588420318c),(1428,p 0x16b588420318c),(714,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80263 : Forces 17 181 15 [1,3,0,14,11,0,6,0,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731439882c518828c2),(741,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80264 : Forces 17 181 15 [1,3,0,0,11,14,6,0,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(185,p 0x2141ac4282d4416932620e2d061482913c718838c2),(648,p 0x2141ac3662d431692a520e250610828f2c518828c2),(371,p 0x6b5a64b5a889083891c318818c2),(92,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step80265 : Forces 17 181 15 [1,3,0,0,11,0,6,14,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(238,p 0x2141ac426ad4316916b40b59ca92628f2c518828c2),(714,p 0x2141ac3662d4316916b40b59c990628f2c518828c2),(238,p 0x1ad68b5ac78c62891c318818c2),(239,p 0x6b5a2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step80266 : Forces 17 181 15 [1,3,0,0,11,0,6,0,12,9,14,10,0,8,5,2] [] Required := by
  refine priced 9997 [(288,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(97,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(384,p 0x8506b06b565ca41c890628f2c518828c2),(289,p 0x1ad69121070e63091c318818c2),(480,p 0x18c6)] ?_
  decide +kernel

theorem step80267 : Forces 17 181 15 [1,3,0,0,11,0,6,0,12,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step63918 : Forces 17 181 14 [1,3,0,0,11,0,6,0,12,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80262⟩, step80263⟩, True.intro⟩, step80264⟩, True.intro⟩, step80265⟩, True.intro⟩, True.intro⟩, step80266⟩, True.intro⟩, step80267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42086 : Forces 17 181 13 [1,3,0,0,11,0,6,0,12,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63918
  decide +kernel

theorem step42087 : Forces 17 181 13 [1,3,0,0,11,0,6,0,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 10003 [(67,p 0x42835841ab20d51b64c41cb9462913c718838c2),(333,p 0x42835841ab20d51b64c41ca9262913c718838c2),(267,p 0x2141ac1cd5995ca41c890628f2c518828c2),(533,p 0x6b5a55121070c63091c318818c2)] ?_
  decide +kernel

theorem step42088 : Forces 17 181 13 [1,3,0,0,11,0,6,0,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step21898 : Forces 17 181 12 [1,3,0,0,11,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42082⟩, step42083⟩, True.intro⟩, step42084⟩, True.intro⟩, step42085⟩, step42086⟩, True.intro⟩, step42087⟩, True.intro⟩, step42088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42089 : Forces 17 181 13 [1,3,0,0,0,11,6,0,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step42090 : Forces 17 181 13 [1,3,12,0,0,11,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step80268 : Forces 17 181 15 [1,3,0,12,0,11,6,0,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step80269 : Forces 17 181 15 [1,3,14,12,0,11,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step80270 : Forces 17 181 15 [1,3,0,12,14,11,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d46592d0714830941442083c718838c2),(1,p 0x10a0d61d356a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step80271 : Forces 17 181 15 [1,3,0,12,0,11,6,14,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 99 [(3,p 0x2141ac4282d464c4a0624e2d262641483c718838c2),(1,p 0x2141ac3662d464a4a0524e25262239482c518828c2),(6,p 0x109cd619316a2e525025271e314824418820c2),(1,p 0x109cd619316a2a525025271e294824418820c2),(1,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step80272 : Forces 17 181 15 [1,3,0,12,0,11,6,0,14,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(61,p 0x2141ac4282d4356932620e2d062a41483c718838c2),(214,p 0x2141ac4282d4356932620e2d062641483c718838c2),(245,p 0x2141ac3662d431692a520e25061e39482c518828c2),(520,p 0x2139ac3262d42d692a4a0e21061e314824418820c2),(183,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step80273 : Forces 17 181 15 [1,3,0,12,0,11,6,0,0,9,14,10,0,8,5,2] [] Required := by
  refine priced 10006 [(423,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(140,p 0x84e6b0baa4a0e21061e314824418820c2),(282,p 0x84e6b0ba64a0e21061e314824418820c2),(282,p 0x1ad69544841c294a24318818c2)] ?_
  decide +kernel

theorem step80274 : Forces 17 181 15 [1,3,0,12,0,11,6,0,0,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step63919 : Forces 17 181 14 [1,3,0,12,0,11,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80269⟩, True.intro⟩, step80270⟩, True.intro⟩, True.intro⟩, step80271⟩, step80272⟩, True.intro⟩, step80273⟩, True.intro⟩, step80274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42091 : Forces 17 181 13 [1,3,0,12,0,11,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63919
  decide +kernel

theorem step42092 : Forces 17 181 13 [1,3,0,0,12,11,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(265,p 0x4283588505a8db2620e29061482913c718838c2),(105,p 0x42835884e5a8cb25a0e29061482913c718838c2),(318,p 0x42835874d5a8caa520e250610828f2c518828c2),(423,p 0x6b5a2d6b2a89083891c318818c2),(106,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step42093 : Forces 17 181 13 [1,3,0,0,0,11,6,12,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(270,p 0x4283588505a8c98940c49c5a4c5513c718838c2),(541,p 0x4283586cc5a8b94940a49c4a4c44f24418820c2),(811,p 0x1ad68b5ac4a522c91c318818c2),(270,p 0x16b5894a459218c6),(540,p 0xb5ac2108)] ?_
  decide +kernel

theorem step42094 : Forces 17 181 13 [1,3,0,0,0,11,6,0,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(106,p 0x4283588505a872d264c41c5a0c5513c718838c2),(52,p 0x4283588505a86ad264c41c5a0c5513c718838c2),(106,p 0x4283588505a86ad264c41c5a0c4d13c718838c2),(158,p 0x4283586cc5a862d254a41c4a0c44f2c518828c2),(422,p 0x4283586cc5a862d254a41c4a0c3cf2c418820c2),(185,p 0x1ad68b5ac42102c91c318818c2),(369,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step42095 : Forces 17 181 13 [1,3,0,0,0,11,6,0,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 10002 [(130,p 0x42835841ab20d51d64c41c620c5513c718838c2),(317,p 0x42835841ab20d51964b41c520c4513c718838c2),(149,p 0x42835841ab1ad5195cb41c520c44f2c518828c2),(652,p 0xd6b4aa2420e2c91c318818c2),(186,p 0x94a42108)] ?_
  decide +kernel

theorem step42096 : Forces 17 181 13 [1,3,0,0,0,11,6,0,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step21899 : Forces 17 181 12 [1,3,0,0,0,11,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42090⟩, step42091⟩, step42092⟩, True.intro⟩, True.intro⟩, step42093⟩, step42094⟩, True.intro⟩, step42095⟩, True.intro⟩, step42096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42097 : Forces 17 181 13 [1,3,0,0,0,0,6,11,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step42098 : Forces 17 181 13 [1,3,12,0,0,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step80275 : Forces 17 181 15 [1,3,0,12,0,0,6,11,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step80276 : Forces 17 181 15 [1,3,14,12,0,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step80277 : Forces 17 181 15 [1,3,0,12,14,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(93,p 0x2141ac4282d46cc4a0624e5ca31449883c718838c2),(374,p 0x2141ac3662d464b4a05a4e4c831439882c518828c2),(561,p 0x2141ac3662d45ca4a0524e44831439882c518828c2),(187,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step80278 : Forces 17 181 15 [1,3,0,12,0,14,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(149,p 0x2141ac4282d464c4a0624e29262641483c718838c2),(548,p 0x2141ac3662d464b4a0524e25262239482c518828c2),(447,p 0x109cd619316a2a525025271e294824418820c2),(50,p 0x16b5894a4294a1c318818c2),(1095,p 0x5ad6)] ?_
  decide +kernel

theorem step80279 : Forces 17 181 15 [1,3,0,12,0,0,6,11,14,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(76,p 0x2141ac426ad4316918b40b59caa241482c518828c2),(153,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(458,p 0x10a0d619316a18b48b5a09a239482c518828c2),(153,p 0x10a0d619316a18b48b5a09a239482c418820c2),(458,p 0x84e6b0c98b50b5a489e294824418820c2),(1145,p 0x5ad6)] ?_
  decide +kernel

theorem step80280 : Forces 17 181 15 [1,3,0,12,0,0,6,11,0,9,14,10,0,8,5,2] [] Required := by
  refine priced 9999 [(139,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(139,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(555,p 0x2141ac1cd58d6a8c96940a49c9a239482c518828c2),(556,p 0x25291e294a1c318818c2)] ?_
  decide +kernel

theorem step80281 : Forces 17 181 15 [1,3,0,12,0,0,6,11,0,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step63920 : Forces 17 181 14 [1,3,0,12,0,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80276⟩, True.intro⟩, step80277⟩, step80278⟩, True.intro⟩, True.intro⟩, step80279⟩, True.intro⟩, step80280⟩, True.intro⟩, step80281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42099 : Forces 17 181 13 [1,3,0,12,0,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63920
  decide +kernel

theorem step42100 : Forces 17 181 13 [1,3,0,0,12,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x4283588505a8d98940c49ca9462913c718838c2),(513,p 0x42835874c5a8c96940a49c990628f2c518828c2),(513,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step42101 : Forces 17 181 13 [1,3,0,0,0,12,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(270,p 0x4283588505a8c98940c49c5a4c5513c718838c2),(541,p 0x4283586cc5a8b94940a49c4a4c44f24418820c2),(811,p 0x1ad68b5ac4a522c91c318818c2),(270,p 0x16b5894a459218c6),(540,p 0xb5ac2108)] ?_
  decide +kernel

theorem step42102 : Forces 17 181 13 [1,3,0,0,0,0,6,11,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(143,p 0x42835874d5a862d2316818b3954cf34518828c2),(128,p 0x42835874d5a862d2316818b3954cf2c518828c2),(86,p 0x2141ac3a6ad4316916b4154cf2c518828c2),(57,p 0x2141ac3a6ad4316916b41344f2c518828c2),(356,p 0x2141ac3662d4316916b41344f2c518828c2),(15,p 0x10a0d61b316a16b49344b24418820c2),(370,p 0x109ad619316a16b4913cb24418820c2),(15,p 0x109ad619316a16b4913cb24318818c2),(185,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step42103 : Forces 17 181 13 [1,3,0,0,0,0,6,11,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 9999 [(294,p 0x42835841ab20d51b31281893974d13c718838c2),(294,p 0x42835841ab1cd519312816939545134518828c2),(883,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step42104 : Forces 17 181 13 [1,3,0,0,0,0,6,11,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step21900 : Forces 17 181 12 [1,3,0,0,0,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42098⟩, step42099⟩, step42100⟩, step42101⟩, True.intro⟩, True.intro⟩, step42102⟩, True.intro⟩, step42103⟩, True.intro⟩, step42104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42105 : Forces 17 181 13 [1,3,0,0,0,0,6,0,11,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step42106 : Forces 17 181 13 [1,3,12,0,0,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42107 : Forces 17 181 13 [1,3,0,12,0,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(128,p 0x4283588505a872d264c41cba641483c718838c2),(769,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(129,p 0x42735864c5a862d254941c89e314824418820c2),(128,p 0x325ad421081e294a1c318818c2)] ?_
  decide +kernel

theorem step80282 : Forces 17 181 15 [1,3,0,0,12,0,6,0,11,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step80283 : Forces 17 181 15 [1,3,14,0,12,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac3662d431692a520e4c831478a41852082902),(714,p 0x2141ac3662d431692a520e44731468a41852082902),(358,p 0x35ad16b588420318c),(1428,p 0x16b588420318c),(714,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80284 : Forces 17 181 15 [1,3,0,14,12,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731439882c518828c2),(741,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80285 : Forces 17 181 15 [1,3,0,0,12,14,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step80286 : Forces 17 181 15 [1,3,0,0,12,0,6,14,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step80287 : Forces 17 181 15 [1,3,0,0,12,0,6,0,11,9,14,10,0,8,5,2] [] Required := by
  refine priced 9997 [(288,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(97,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(384,p 0x8506b06b565ca41c890628f2c518828c2),(289,p 0x1ad69121070e63091c318818c2),(480,p 0x18c6)] ?_
  decide +kernel

theorem step80288 : Forces 17 181 15 [1,3,0,0,12,0,6,0,11,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step63921 : Forces 17 181 14 [1,3,0,0,12,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80283⟩, step80284⟩, True.intro⟩, step80285⟩, True.intro⟩, step80286⟩, True.intro⟩, True.intro⟩, step80287⟩, True.intro⟩, step80288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42108 : Forces 17 181 13 [1,3,0,0,12,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63921
  decide +kernel

theorem step42109 : Forces 17 181 13 [1,3,0,0,0,12,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(106,p 0x4283588505a872d264c41c5a0c5513c718838c2),(52,p 0x4283588505a86ad264c41c5a0c5513c718838c2),(106,p 0x4283588505a86ad264c41c5a0c4d13c718838c2),(158,p 0x4283586cc5a862d254a41c4a0c44f2c518828c2),(422,p 0x4283586cc5a862d254a41c4a0c3cf2c418820c2),(185,p 0x1ad68b5ac42102c91c318818c2),(369,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step42110 : Forces 17 181 13 [1,3,0,0,0,0,6,12,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(143,p 0x42835874d5a862d2316818b3954cf34518828c2),(128,p 0x42835874d5a862d2316818b3954cf2c518828c2),(86,p 0x2141ac3a6ad4316916b4154cf2c518828c2),(57,p 0x2141ac3a6ad4316916b41344f2c518828c2),(356,p 0x2141ac3662d4316916b41344f2c518828c2),(15,p 0x10a0d61b316a16b49344b24418820c2),(370,p 0x109ad619316a16b4913cb24418820c2),(15,p 0x109ad619316a16b4913cb24318818c2),(185,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step42111 : Forces 17 181 13 [1,3,0,0,0,0,6,0,11,9,12,10,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x42835841ab20d50e6a4c9883974d13c718838c2),(513,p 0x10a0d60e6acb9483933cf2c518828c2),(257,p 0xd6b4990838f2c91c318818c2),(256,p 0x10840f2c91c318818c2)] ?_
  decide +kernel

theorem step42112 : Forces 17 181 13 [1,3,0,0,0,0,6,0,11,9,0,10,12,8,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step21901 : Forces 17 181 12 [1,3,0,0,0,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42106⟩, step42107⟩, step42108⟩, step42109⟩, True.intro⟩, step42110⟩, True.intro⟩, True.intro⟩, step42111⟩, True.intro⟩, step42112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21902 : Forces 17 181 12 [1,3,0,0,0,0,6,0,0,9,11,10,0,8,5,2] [] Required := by
  refine priced 10006 [(265,p 0x8506b0835641aa3ac9883974d13c718838c2),(105,p 0x8506b07b5635aa32b96839344f2c518828c2),(318,p 0x8506b0735635aa32b94839144f2c518828c2),(264,p 0x35ad2a890838f2cb1c318818c2),(212,p 0x35ad2a890838f2c91c318818c2),(265,p 0x26890838f2c91c318818c2)] ?_
  decide +kernel

theorem step21903 : Forces 17 181 12 [1,3,0,0,0,0,6,0,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step9001 : Forces 17 181 11 [1,3,0,0,0,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21896⟩, step21897⟩, step21898⟩, step21899⟩, True.intro⟩, step21900⟩, step21901⟩, True.intro⟩, step21902⟩, True.intro⟩, step21903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9002 : Forces 17 181 11 [1,3,0,0,0,0,6,0,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 10003 [(270,p 0x85d356a32b94839344f34518828c2),(271,p 0x85d356a2eb94839344f2c518828c2),(540,p 0x75b316a2ea9283913cd24418820c2),(270,p 0x6d92d6a2e990838f34b1c318818c2),(271,p 0x6572d6a2a890838f34b1c318818c2)] ?_
  decide +kernel

theorem step9003 : Forces 17 181 11 [1,3,0,0,0,0,6,0,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb2c9683954cf34618830c2),(4,p 0x2185062cdb2b96839544f34618830c2),(12,p 0x2184e62cdb2b94839344f34518828c2),(8,p 0x216cc62ccaea9283913cb24418820c2),(4,p 0x1b64c62cbaa890838f3491c318818c2),(2,p 0x1b318c2a990840d2c91c318818c2)] ?_
  decide +kernel

theorem step9004 : Forces 17 181 11 [1,3,10,0,0,0,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

end Pure17L181
