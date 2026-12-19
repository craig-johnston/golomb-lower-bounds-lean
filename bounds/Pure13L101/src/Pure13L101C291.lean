import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5032 : Forces 13 101 7 [1,0,0,0,2,0,5,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step26082 : Forces 13 101 9 [1,6,0,0,2,0,5,0,4,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step26083 : Forces 13 101 9 [1,6,8,0,2,0,5,0,4,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0x65931492e520e4c931478c41852082902),(666,p 0x1964c524992838f1cc5162906)] ?_
  decide +kernel

theorem step26084 : Forces 13 101 9 [1,6,0,8,2,0,5,0,4,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(257,p 0x659314932520e4c831439882c518828c2),(384,p 0x65931492a520e44831439882c518828c2),(257,p 0x65931492a4a0e44831439882c518828c2),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step26085 : Forces 13 101 9 [1,6,0,0,2,8,5,0,4,0,0,3] [] Required := by
  refine priced 9999 [(345,p 0x659314932620e29061482913c718838c2),(172,p 0x659314932520e250612828f3c618830c2),(604,p 0x1964a524990838b1c318818c2),(258,p 0x659294910840b1c318818c2)] ?_
  decide +kernel

theorem step26086 : Forces 13 101 9 [1,6,0,0,2,0,5,8,4,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step26087 : Forces 13 101 9 [1,6,0,0,2,0,5,0,4,8,0,3] [] Required := by
  refine priced 10000 [(192,p 0x64c5a862d264b41c992628f34518828c2),(193,p 0x64c5a862d25ca41c992628f34518828c2),(384,p 0x64c5a862d254a41c88e628f2c518828c2),(193,p 0x64c5a862d254941c78e628b2c318818c2),(576,p 0x64c5a862d24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step57253 : Forces 13 101 10 [1,6,0,0,2,0,5,0,4,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109390 : Forces 13 101 11 [1,6,9,0,2,0,5,0,4,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step109391 : Forces 13 101 11 [1,6,9,10,2,0,5,0,4,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step109392 : Forces 13 101 11 [1,6,9,0,2,10,5,0,4,0,8,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step109393 : Forces 13 101 11 [1,6,9,0,2,0,5,10,4,0,8,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step109394 : Forces 13 101 11 [1,6,9,0,2,0,5,0,4,10,8,3] [] Required := by
  refine priced 10003 [(435,p 0x2e520e44831468a41852082902),(435,p 0x2a4a0e3c731458a41852082902),(1304,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step57254 : Forces 13 101 10 [1,6,9,0,2,0,5,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step109390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109391⟩, True.intro⟩, step109392⟩, True.intro⟩, step109393⟩, True.intro⟩, step109394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57255 : Forces 13 101 10 [1,6,0,9,2,0,5,0,4,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57256 : Forces 13 101 10 [1,6,0,0,2,9,5,0,4,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57257 : Forces 13 101 10 [1,6,0,0,2,0,5,9,4,0,8,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step57258 : Forces 13 101 10 [1,6,0,0,2,0,5,0,4,9,8,3] [] Required := by
  refine priced 10001 [(345,p 0x5ca41c990628f2c518828c2),(345,p 0x54a41c88e628f2c518828c2),(344,p 0x4c941c78e628d2c318818c2),(690,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26088 : Forces 13 101 9 [1,6,0,0,2,0,5,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step57253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57254⟩, step57255⟩, True.intro⟩, step57256⟩, True.intro⟩, step57257⟩, True.intro⟩, step57258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11869 : Forces 13 101 8 [1,6,0,0,2,0,5,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step26082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26083⟩, step26084⟩, True.intro⟩, step26085⟩, True.intro⟩, step26086⟩, True.intro⟩, step26087⟩, step26088⟩, True.intro⟩
  decide +kernel

theorem step5033 : Forces 13 101 7 [1,6,0,0,2,0,5,0,4,0,0,3] [] Required := by
  refine advance 0 2 ?_ step11869
  decide +kernel

theorem step5034 : Forces 13 101 7 [1,0,6,0,2,0,5,0,4,0,0,3] [] Required := by
  refine priced 9999 [(526,p 0xcb262925ca41c992628f1883162882),(1053,p 0xcb25a924c941c78e628b14830e1882),(789,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5035 : Forces 13 101 7 [1,0,0,6,2,0,5,0,4,0,0,3] [] Required := by
  refine priced 9998 [(13,p 0xcb2629264c41ca94628931079e3882),(868,p 0xcb2629264941c99062873105962882),(80,p 0xcb262924c941c78e62873105962882),(174,p 0xcb262924c841c78e628731058e1882),(80,p 0xcb262924c841c78e628631058e1882)] ?_
  decide +kernel

theorem step5036 : Forces 13 101 7 [1,0,0,0,2,6,5,0,4,0,0,3] [] Required := by
  refine priced 9999 [(385,p 0xcb2629264c41c620c31052679e3882),(68,p 0xcb2629254941c4a0c25051e79e3882),(304,p 0x32c98a49321071e38e1882),(764,p 0x19294a1238e1882)] ?_
  decide +kernel

theorem step5037 : Forces 13 101 7 [1,0,0,0,2,0,5,6,4,0,0,3] [] Required := by
  refine priced 10004 [(99,p 0xcb26292314818a39930c52679a3082),(131,p 0xcb26292314818a39324c51e5962882),(592,p 0x659314918a41320c51e5962882),(132,p 0x659314918a41320c51a5962882),(132,p 0xc94a50631838e1882),(625,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5038 : Forces 13 101 7 [1,0,0,0,2,0,5,0,4,6,0,3] [] Required := by
  refine priced 10002 [(381,p 0xc98b50c5a4c98839528c51e7962882),(238,p 0xc98b50c5a4a94838f1cc51e5962882),(79,p 0xc98b50c5a4a94838f1cc51658e1882),(635,p 0xc98b50c5a4990838f1cc51658e1882),(96,p 0x3262d42d6910840f1cc51638a1082)] ?_
  decide +kernel

theorem step11870 : Forces 13 101 8 [1,0,0,0,2,0,5,0,4,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step109395 : Forces 13 101 11 [1,7,0,0,2,0,5,0,4,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176078 : Forces 13 101 12 [1,7,10,0,2,0,5,0,4,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176079 : Forces 13 101 12 [1,7,10,11,2,0,5,0,4,0,6,3] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step176080 : Forces 13 101 12 [1,7,10,0,2,11,5,0,4,0,6,3] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step176081 : Forces 13 101 12 [1,7,10,0,2,0,5,11,4,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step176082 : Forces 13 101 12 [1,7,10,0,2,0,5,0,4,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step109396 : Forces 13 101 11 [1,7,10,0,2,0,5,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step176078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176079⟩, True.intro⟩, step176080⟩, True.intro⟩, step176081⟩, True.intro⟩, step176082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109397 : Forces 13 101 11 [1,7,0,10,2,0,5,0,4,0,6,3] [] Required := by
  refine priced 10000 [(200,p 0x19314932620e4c931441883c518828c2),(533,p 0x1931492e520e44831439882c518828c2),(167,p 0x193149264a0e44831439882c518828c2),(300,p 0x193149264a0e3c731439882c318818c2)] ?_
  decide +kernel

theorem step176083 : Forces 13 101 12 [1,7,0,0,2,10,5,0,4,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354076 : Forces 13 101 14 [1,7,11,0,2,10,5,0,4,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354077 : Forces 13 101 14 [1,7,11,13,2,10,5,0,4,0,6,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step354078 : Forces 13 101 14 [1,7,11,0,2,10,5,13,4,0,6,3] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step354079 : Forces 13 101 14 [1,7,11,0,2,10,5,0,4,13,6,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step263972 : Forces 13 101 13 [1,7,11,0,2,10,5,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step354076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354078⟩, True.intro⟩, step354079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176084 : Forces 13 101 12 [1,7,11,0,2,10,5,0,4,0,6,3] [] Required := by
  refine advance 4 6 ?_ step263972
  decide +kernel

theorem step176085 : Forces 13 101 12 [1,7,0,11,2,10,5,0,4,0,6,3] [] Required := by
  refine priced 10002 [(247,p 0x64c524c9883894184a0a34618830c2),(123,p 0x64c524c9283894184a0a34618830c2),(247,p 0x64c524c9283894184a0a34518828c2),(618,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step176086 : Forces 13 101 12 [1,7,0,0,2,10,5,11,4,0,6,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step176087 : Forces 13 101 12 [1,7,0,0,2,10,5,0,4,11,6,3] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step109398 : Forces 13 101 11 [1,7,0,0,2,10,5,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step176083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176084⟩, step176085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176086⟩, True.intro⟩, step176087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109399 : Forces 13 101 11 [1,7,0,0,2,0,5,10,4,0,6,3] [] Required := by
  refine priced 164 [(2,p 0x19314918a40c51c992629134518828c2),(10,p 0x19314918a40b51c992629134518828c2),(2,p 0x19314918a40b51c890628d2c518828c2),(1,p 0xc98a48b520890628b1c318818c2)] ?_
  decide +kernel

theorem step109400 : Forces 13 101 11 [1,7,0,0,2,0,5,0,4,10,6,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d2c318818c2)] ?_
  decide +kernel

theorem step57259 : Forces 13 101 10 [1,7,0,0,2,0,5,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step109395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109396⟩, step109397⟩, True.intro⟩, step109398⟩, True.intro⟩, step109399⟩, True.intro⟩, step109400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26089 : Forces 13 101 9 [1,7,0,0,2,0,5,0,4,0,6,3] [] Required := by
  refine advance 10 12 ?_ step57259
  decide +kernel

theorem step11871 : Forces 13 101 8 [1,7,0,0,2,0,5,0,4,0,6,3] [] Required := by
  refine advance 0 2 ?_ step26089
  decide +kernel

theorem step11872 : Forces 13 101 8 [1,0,7,0,2,0,5,0,4,0,6,3] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step11873 : Forces 13 101 8 [1,0,0,7,2,0,5,0,4,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11874 : Forces 13 101 8 [1,0,0,0,2,7,5,0,4,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11875 : Forces 13 101 8 [1,0,0,0,2,0,5,7,4,0,6,3] [] Required := by
  refine priced 9999 [(667,p 0x326292314818a39324c5227962882),(166,p 0x326292314818a39324c5165962882),(1167,p 0x38a1082)] ?_
  decide +kernel

theorem step11876 : Forces 13 101 8 [1,0,0,0,2,0,5,0,4,7,6,3] [] Required := by
  refine priced 10003 [(93,p 0xc94839320c51e5962882),(463,p 0xc92839320c51e5962882),(92,p 0xa92838f1cc51e5962882),(278,p 0x992838f1cc51e58e1882),(926,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step5039 : Forces 13 101 7 [1,0,0,0,2,0,5,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step11870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11871⟩, step11872⟩, step11873⟩, True.intro⟩, step11874⟩, True.intro⟩, step11875⟩, True.intro⟩, step11876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1846 : Forces 13 101 6 [1,0,0,0,2,0,5,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step5032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5033⟩, step5034⟩, step5035⟩, True.intro⟩, step5036⟩, True.intro⟩, step5037⟩, True.intro⟩, step5038⟩, step5039⟩, True.intro⟩
  decide +kernel

theorem step1847 : Forces 13 101 6 [1,0,0,0,2,0,0,5,4,0,0,3] [] Required := by
  refine priced 10000 [(74,p 0x1964c52462905d524c52669a3082),(148,p 0x1964c524629055324c51a6962882),(297,p 0x1964c524629055320c51a5962882),(148,p 0x1964c52462904d320c51a5962882),(370,p 0x1964c52462904d320c51a5922082),(222,p 0x18b58f18c61238e1882),(371,p 0x18b58f18c61238a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step1848 : Forces 13 101 6 [1,0,0,0,2,0,0,0,4,5,0,3] [] Required := by
  refine priced 5000 [(55,p 0x19316a18b4995d528c51e79e3882),(110,p 0x19316a18b4994d320c51e5962882),(604,p 0x19316a18b4954cf1cc51a58e1882)] ?_
  decide +kernel

theorem step5040 : Forces 13 101 7 [1,0,0,0,2,0,0,0,4,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step57260 : Forces 13 101 10 [1,6,0,0,2,0,0,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step109401 : Forces 13 101 11 [1,6,9,0,2,0,0,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step109402 : Forces 13 101 11 [1,6,9,10,2,0,0,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step176088 : Forces 13 101 12 [1,6,9,0,2,10,0,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step176089 : Forces 13 101 12 [1,6,9,11,2,10,0,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step354080 : Forces 13 101 14 [1,6,9,0,2,10,11,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354081 : Forces 13 101 14 [1,6,9,13,2,10,11,0,4,0,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step406419 : Forces 13 101 15 [1,6,9,0,2,10,11,13,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406420 : Forces 13 101 15 [1,6,9,14,2,10,11,13,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step406421 : Forces 13 101 15 [1,6,9,0,2,10,11,13,4,14,5,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step354082 : Forces 13 101 14 [1,6,9,0,2,10,11,13,4,0,5,3] [] Required := by
  refine splitGap ?_ step406419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354083 : Forces 13 101 14 [1,6,9,0,2,10,11,0,4,13,5,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step263973 : Forces 13 101 13 [1,6,9,0,2,10,11,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step354080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354082⟩, True.intro⟩, step354083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176090 : Forces 13 101 12 [1,6,9,0,2,10,11,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step263973
  decide +kernel

theorem step176091 : Forces 13 101 12 [1,6,9,0,2,10,0,11,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step176092 : Forces 13 101 12 [1,6,9,0,2,10,0,0,4,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step109403 : Forces 13 101 11 [1,6,9,0,2,10,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step176088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176089⟩, True.intro⟩, True.intro⟩, step176090⟩, step176091⟩, True.intro⟩, step176092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176093 : Forces 13 101 12 [1,6,9,0,2,0,10,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176094 : Forces 13 101 12 [1,6,9,11,2,0,10,0,4,0,5,3] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step263974 : Forces 13 101 13 [1,6,9,0,2,11,10,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263975 : Forces 13 101 13 [1,6,9,12,2,11,10,0,4,0,5,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step263976 : Forces 13 101 13 [1,6,9,0,2,11,10,12,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step263977 : Forces 13 101 13 [1,6,9,0,2,11,10,0,4,12,5,3] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step176095 : Forces 13 101 12 [1,6,9,0,2,11,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step263974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263976⟩, True.intro⟩, step263977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176096 : Forces 13 101 12 [1,6,9,0,2,0,10,11,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step176097 : Forces 13 101 12 [1,6,9,0,2,0,10,0,4,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step109404 : Forces 13 101 11 [1,6,9,0,2,0,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step176093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176094⟩, True.intro⟩, step176095⟩, True.intro⟩, step176096⟩, True.intro⟩, step176097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109405 : Forces 13 101 11 [1,6,9,0,2,0,0,10,4,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c931468c41852082902),(527,p 0x19314918a4134c931468a41852082902)] ?_
  decide +kernel

theorem step109406 : Forces 13 101 11 [1,6,9,0,2,0,0,0,4,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step57261 : Forces 13 101 10 [1,6,9,0,2,0,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step109401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109402⟩, True.intro⟩, step109403⟩, step109404⟩, step109405⟩, True.intro⟩, step109406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57262 : Forces 13 101 10 [1,6,0,9,2,0,0,0,4,0,5,3] [] Required := by
  refine priced 10002 [(667,p 0x3262926554c9314398834518828c2),(285,p 0x3262925533c731439882c518828c2),(191,p 0x3262924d13c7314318824318818c2),(190,p 0xa52839ce)] ?_
  decide +kernel

theorem step109407 : Forces 13 101 11 [1,6,0,0,2,9,0,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step263978 : Forces 13 101 13 [1,6,10,0,2,9,0,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step263979 : Forces 13 101 13 [1,6,10,12,2,9,0,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step354084 : Forces 13 101 14 [1,6,10,0,2,9,12,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354085 : Forces 13 101 14 [1,6,10,13,2,9,12,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step354086 : Forces 13 101 14 [1,6,10,0,2,9,12,13,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step354087 : Forces 13 101 14 [1,6,10,0,2,9,12,0,4,13,5,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step263980 : Forces 13 101 13 [1,6,10,0,2,9,12,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step354084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354086⟩, True.intro⟩, step354087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263981 : Forces 13 101 13 [1,6,10,0,2,9,0,12,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step263982 : Forces 13 101 13 [1,6,10,0,2,9,0,0,4,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step176098 : Forces 13 101 12 [1,6,10,0,2,9,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step263978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263979⟩, True.intro⟩, True.intro⟩, step263980⟩, step263981⟩, True.intro⟩, step263982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109408 : Forces 13 101 11 [1,6,10,0,2,9,0,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step176098
  decide +kernel

theorem step109409 : Forces 13 101 11 [1,6,0,10,2,9,0,0,4,0,5,3] [] Required := by
  refine priced 9998 [(517,p 0x19314932a92730939439c834618830c2),(345,p 0x19314932992730839439c82c518828c2),(172,p 0xc98a4933c739839ca24318818c2),(690,p 0xa52839ce)] ?_
  decide +kernel

theorem step263983 : Forces 13 101 13 [1,6,0,0,2,9,10,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step263984 : Forces 13 101 13 [1,6,12,0,2,9,10,0,4,0,5,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step354088 : Forces 13 101 14 [1,6,0,12,2,9,10,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354089 : Forces 13 101 14 [1,6,13,12,2,9,10,0,4,0,5,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step354090 : Forces 13 101 14 [1,6,0,12,2,9,10,13,4,0,5,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step354091 : Forces 13 101 14 [1,6,0,12,2,9,10,0,4,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step263985 : Forces 13 101 13 [1,6,0,12,2,9,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step354088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354090⟩, True.intro⟩, step354091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263986 : Forces 13 101 13 [1,6,0,0,2,9,10,12,4,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2)] ?_
  decide +kernel

theorem step263987 : Forces 13 101 13 [1,6,0,0,2,9,10,0,4,12,5,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step176099 : Forces 13 101 12 [1,6,0,0,2,9,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step263983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263984⟩, step263985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263986⟩, True.intro⟩, step263987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109410 : Forces 13 101 11 [1,6,0,0,2,9,10,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step176099
  decide +kernel

theorem step109411 : Forces 13 101 11 [1,6,0,0,2,9,0,10,4,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728d34518828c2),(527,p 0x19314918a41324e612728d2c518828c2)] ?_
  decide +kernel

theorem step109412 : Forces 13 101 11 [1,6,0,0,2,9,0,0,4,10,5,3] [] Required := by
  refine priced 10005 [(556,p 0x65524e612728f34618830c2),(555,p 0x5511ce60e728d1c318818c2),(556,p 0x4cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step57263 : Forces 13 101 10 [1,6,0,0,2,9,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step109407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109408⟩, step109409⟩, True.intro⟩, True.intro⟩, step109410⟩, step109411⟩, True.intro⟩, step109412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109413 : Forces 13 101 11 [1,6,0,0,2,0,9,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176100 : Forces 13 101 12 [1,6,10,0,2,0,9,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176101 : Forces 13 101 12 [1,6,10,11,2,0,9,0,4,0,5,3] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step263988 : Forces 13 101 13 [1,6,10,0,2,11,9,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263989 : Forces 13 101 13 [1,6,10,12,2,11,9,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step263990 : Forces 13 101 13 [1,6,10,0,2,11,9,12,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step263991 : Forces 13 101 13 [1,6,10,0,2,11,9,0,4,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step176102 : Forces 13 101 12 [1,6,10,0,2,11,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step263988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263990⟩, True.intro⟩, step263991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176103 : Forces 13 101 12 [1,6,10,0,2,0,9,11,4,0,5,3] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step176104 : Forces 13 101 12 [1,6,10,0,2,0,9,0,4,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step109414 : Forces 13 101 11 [1,6,10,0,2,0,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step176100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176101⟩, True.intro⟩, step176102⟩, True.intro⟩, step176103⟩, True.intro⟩, step176104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176105 : Forces 13 101 12 [1,6,0,10,2,0,9,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step176106 : Forces 13 101 12 [1,6,11,10,2,0,9,0,4,0,5,3] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step406422 : Forces 13 101 15 [1,6,0,10,2,11,9,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406423 : Forces 13 101 15 [1,6,14,10,2,11,9,0,4,0,5,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step406424 : Forces 13 101 15 [1,6,0,10,2,11,9,14,4,0,5,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step406425 : Forces 13 101 15 [1,6,0,10,2,11,9,0,4,14,5,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step354092 : Forces 13 101 14 [1,6,0,10,2,11,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step406422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406424⟩, True.intro⟩, step406425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263992 : Forces 13 101 13 [1,6,0,10,2,11,9,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step354092
  decide +kernel

theorem step176107 : Forces 13 101 12 [1,6,0,10,2,11,9,0,4,0,5,3] [] Required := by
  refine advance 3 5 ?_ step263992
  decide +kernel

theorem step176108 : Forces 13 101 12 [1,6,0,10,2,0,9,11,4,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(263,p 0xc98a48c520528e44831439882c518828c2),(264,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step176109 : Forces 13 101 12 [1,6,0,10,2,0,9,0,4,11,5,3] [] Required := by
  refine priced 5 [(1,p 0x2a4a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step109415 : Forces 13 101 11 [1,6,0,10,2,0,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step176105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176106⟩, True.intro⟩, True.intro⟩, step176107⟩, True.intro⟩, step176108⟩, True.intro⟩, step176109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176110 : Forces 13 101 12 [1,6,0,0,2,10,9,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354093 : Forces 13 101 14 [1,6,11,0,2,10,9,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354094 : Forces 13 101 14 [1,6,11,13,2,10,9,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step354095 : Forces 13 101 14 [1,6,11,0,2,10,9,13,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step354096 : Forces 13 101 14 [1,6,11,0,2,10,9,0,4,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step263993 : Forces 13 101 13 [1,6,11,0,2,10,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step354093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354095⟩, True.intro⟩, step354096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176111 : Forces 13 101 12 [1,6,11,0,2,10,9,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step263993
  decide +kernel

theorem step406426 : Forces 13 101 15 [1,6,0,11,2,10,9,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406427 : Forces 13 101 15 [1,6,14,11,2,10,9,0,4,0,5,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step406428 : Forces 13 101 15 [1,6,0,11,2,10,9,14,4,0,5,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step406429 : Forces 13 101 15 [1,6,0,11,2,10,9,0,4,14,5,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step354097 : Forces 13 101 14 [1,6,0,11,2,10,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step406426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406428⟩, True.intro⟩, step406429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263994 : Forces 13 101 13 [1,6,0,11,2,10,9,0,4,0,5,3] [] Required := by
  refine advance 3 5 ?_ step354097
  decide +kernel

theorem step176112 : Forces 13 101 12 [1,6,0,11,2,10,9,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step263994
  decide +kernel

theorem step176113 : Forces 13 101 12 [1,6,0,0,2,10,9,11,4,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step176114 : Forces 13 101 12 [1,6,0,0,2,10,9,0,4,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step109416 : Forces 13 101 11 [1,6,0,0,2,10,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step176110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176111⟩, step176112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176113⟩, True.intro⟩, step176114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109417 : Forces 13 101 11 [1,6,0,0,2,0,9,10,4,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step109418 : Forces 13 101 11 [1,6,0,0,2,0,9,0,4,10,5,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d2c318818c2)] ?_
  decide +kernel

theorem step57264 : Forces 13 101 10 [1,6,0,0,2,0,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step109413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109414⟩, step109415⟩, True.intro⟩, step109416⟩, True.intro⟩, step109417⟩, True.intro⟩, step109418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57265 : Forces 13 101 10 [1,6,0,0,2,0,0,9,4,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a992628d34518828c2),(527,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step57266 : Forces 13 101 10 [1,6,0,0,2,0,0,0,4,9,5,3] [] Required := by
  refine priced 33 [(1,p 0xca678e628d2c518828c2),(8,p 0x9a278c628b1c318818c2),(2,p 0x44f3463142908),(2,p 0x739c2908)] ?_
  decide +kernel

theorem step26090 : Forces 13 101 9 [1,6,0,0,2,0,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step57260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57261⟩, step57262⟩, True.intro⟩, step57263⟩, step57264⟩, step57265⟩, True.intro⟩, step57266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11877 : Forces 13 101 8 [1,6,0,0,2,0,0,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step26090
  decide +kernel

theorem step5041 : Forces 13 101 7 [1,6,0,0,2,0,0,0,4,0,5,3] [] Required := by
  refine advance 0 2 ?_ step11877
  decide +kernel

theorem step11878 : Forces 13 101 8 [1,0,6,0,2,0,0,0,4,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step11879 : Forces 13 101 8 [1,7,6,0,2,0,0,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11880 : Forces 13 101 8 [1,0,6,7,2,0,0,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step11881 : Forces 13 101 8 [1,0,6,0,2,7,0,0,4,0,5,3] [] Required := by
  refine priced 9999 [(263,p 0x32629265524e612728f1c831a3082),(526,p 0x32629265324e612728d1883162882),(527,p 0xc96a4933c739839ca14840e1882),(526,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step11882 : Forces 13 101 8 [1,0,6,0,2,0,7,0,4,0,5,3] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step11883 : Forces 13 101 8 [1,0,6,0,2,0,0,7,4,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11884 : Forces 13 101 8 [1,0,6,0,2,0,0,0,4,7,5,3] [] Required := by
  refine priced 10002 [(75,p 0xcaa990628f1883162882),(298,p 0xcaa990628f1483162882),(75,p 0xca6990628f1483162882),(74,p 0xca6890628f1483162882),(299,p 0xca6890628d1483162882),(75,p 0xaa2890628d1483161882),(149,p 0x2689e398a18840e1882),(373,p 0x2289e398a14840e1882),(149,p 0x2279e318a14840e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step5042 : Forces 13 101 7 [1,0,6,0,2,0,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step11878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11879⟩, True.intro⟩, step11880⟩, True.intro⟩, step11881⟩, step11882⟩, step11883⟩, True.intro⟩, step11884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5043 : Forces 13 101 7 [1,0,0,6,2,0,0,0,4,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step5044 : Forces 13 101 7 [1,0,0,0,2,6,0,0,4,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step11885 : Forces 13 101 8 [1,0,0,0,2,0,6,0,4,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step11886 : Forces 13 101 8 [1,7,0,0,2,0,6,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11887 : Forces 13 101 8 [1,0,7,0,2,0,6,0,4,0,5,3] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step11888 : Forces 13 101 8 [1,0,0,7,2,0,6,0,4,0,5,3] [] Required := by
  refine priced 10004 [(60,p 0x32629264c41cc98628a31079e3882),(44,p 0x32629264b41c992628831079e3882),(709,p 0x32629264941c99062873105962882),(229,p 0x3262924c941c78e62873105962882),(625,p 0x294a0a1082)] ?_
  decide +kernel

theorem step11889 : Forces 13 101 8 [1,0,0,0,2,7,6,0,4,0,5,3] [] Required := by
  refine priced 10002 [(335,p 0x32629264c41c620c31052679e3882),(117,p 0x32629254941c4a0c25051e79e3882),(525,p 0xc98a49321071e38e1882),(1239,p 0x38a1082)] ?_
  decide +kernel

theorem step11890 : Forces 13 101 8 [1,0,0,0,2,0,6,7,4,0,5,3] [] Required := by
  refine priced 9999 [(667,p 0x326292314818a39324c5227962882),(166,p 0x326292314818a39324c5165962882),(1167,p 0x38a1082)] ?_
  decide +kernel

theorem step11891 : Forces 13 101 8 [1,0,0,0,2,0,6,0,4,7,5,3] [] Required := by
  refine priced 10003 [(93,p 0xc94839320c51e5962882),(463,p 0xc92839320c51e5962882),(92,p 0xa92838f1cc51e5962882),(278,p 0x992838f1cc51e58e1882),(926,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step5045 : Forces 13 101 7 [1,0,0,0,2,0,6,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step11885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11886⟩, step11887⟩, step11888⟩, True.intro⟩, step11889⟩, True.intro⟩, step11890⟩, True.intro⟩, step11891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5046 : Forces 13 101 7 [1,0,0,0,2,0,0,6,4,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x64c52462905d324c51e6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step5047 : Forces 13 101 7 [1,0,0,0,2,0,0,0,4,6,5,3] [] Required := by
  refine priced 10002 [(75,p 0x1955320c51e6962882),(298,p 0x1955320c51e5962882),(75,p 0x194d320c51e5962882),(74,p 0x194d120c51e5962882),(299,p 0x194d120c51a5962882),(75,p 0x1545120c51a5961882),(149,p 0x1344f1cc51a38e1882),(373,p 0x1144f1cc51638e1882),(149,p 0x113cf18c51638e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step1849 : Forces 13 101 6 [1,0,0,0,2,0,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step5040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5041⟩, step5042⟩, step5043⟩, True.intro⟩, step5044⟩, step5045⟩, step5046⟩, True.intro⟩, step5047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1850 : Forces 13 101 6 [1,0,0,0,2,0,0,0,0,4,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d320c51e5962882),(1,p 0x3262d46534d11cc51a4922082),(1,p 0x3262d44d344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
