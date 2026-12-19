import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4982 : Forces 13 101 7 [1,0,0,0,2,0,4,0,5,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step25995 : Forces 13 101 9 [1,6,0,0,2,0,4,0,5,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step25996 : Forces 13 101 9 [1,6,8,0,2,0,4,0,5,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0x65931492e520e4c931478c41852082902),(666,p 0x1964c524992838f1cc5162906)] ?_
  decide +kernel

theorem step25997 : Forces 13 101 9 [1,6,0,8,2,0,4,0,5,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(257,p 0x659314932520e4c831439882c518828c2),(384,p 0x65931492a520e44831439882c518828c2),(257,p 0x65931492a4a0e44831439882c518828c2),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step25998 : Forces 13 101 9 [1,6,0,0,2,8,4,0,5,0,0,3] [] Required := by
  refine priced 9999 [(345,p 0x659314932620e29061482913c718838c2),(172,p 0x659314932520e250612828f3c618830c2),(604,p 0x1964a524990838b1c318818c2),(258,p 0x659294910840b1c318818c2)] ?_
  decide +kernel

theorem step25999 : Forces 13 101 9 [1,6,0,0,2,0,4,8,5,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step26000 : Forces 13 101 9 [1,6,0,0,2,0,4,0,5,8,0,3] [] Required := by
  refine priced 10000 [(192,p 0x64c5a862d264b41c992628f34518828c2),(193,p 0x64c5a862d25ca41c992628f34518828c2),(384,p 0x64c5a862d254a41c88e628f2c518828c2),(193,p 0x64c5a862d254941c78e628b2c318818c2),(576,p 0x64c5a862d24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step57073 : Forces 13 101 10 [1,6,0,0,2,0,4,0,5,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109205 : Forces 13 101 11 [1,6,9,0,2,0,4,0,5,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step109206 : Forces 13 101 11 [1,6,9,10,2,0,4,0,5,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step109207 : Forces 13 101 11 [1,6,9,0,2,10,4,0,5,0,8,3] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step109208 : Forces 13 101 11 [1,6,9,0,2,0,4,10,5,0,8,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step109209 : Forces 13 101 11 [1,6,9,0,2,0,4,0,5,10,8,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step57074 : Forces 13 101 10 [1,6,9,0,2,0,4,0,5,0,8,3] [] Required := by
  refine splitGap ?_ step109205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109206⟩, True.intro⟩, step109207⟩, True.intro⟩, step109208⟩, True.intro⟩, step109209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57075 : Forces 13 101 10 [1,6,0,9,2,0,4,0,5,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57076 : Forces 13 101 10 [1,6,0,0,2,9,4,0,5,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57077 : Forces 13 101 10 [1,6,0,0,2,0,4,9,5,0,8,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step57078 : Forces 13 101 10 [1,6,0,0,2,0,4,0,5,9,8,3] [] Required := by
  refine priced 10001 [(345,p 0x5ca41c990628f2c518828c2),(345,p 0x54a41c88e628f2c518828c2),(344,p 0x4c941c78e628d2c318818c2),(690,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26001 : Forces 13 101 9 [1,6,0,0,2,0,4,0,5,0,8,3] [] Required := by
  refine splitGap ?_ step57073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57074⟩, step57075⟩, True.intro⟩, step57076⟩, True.intro⟩, step57077⟩, True.intro⟩, step57078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11771 : Forces 13 101 8 [1,6,0,0,2,0,4,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step25995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25996⟩, step25997⟩, True.intro⟩, step25998⟩, True.intro⟩, step25999⟩, True.intro⟩, step26000⟩, step26001⟩, True.intro⟩
  decide +kernel

theorem step4983 : Forces 13 101 7 [1,6,0,0,2,0,4,0,5,0,0,3] [] Required := by
  refine advance 0 2 ?_ step11771
  decide +kernel

theorem step4984 : Forces 13 101 7 [1,0,6,0,2,0,4,0,5,0,0,3] [] Required := by
  refine priced 9999 [(526,p 0xcb262925ca41c992628f1883162882),(1053,p 0xcb25a924c941c78e628b14830e1882),(789,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4985 : Forces 13 101 7 [1,0,0,6,2,0,4,0,5,0,0,3] [] Required := by
  refine priced 9998 [(13,p 0xcb2629264c41ca94628931079e3882),(868,p 0xcb2629264941c99062873105962882),(80,p 0xcb262924c941c78e62873105962882),(174,p 0xcb262924c841c78e628731058e1882),(80,p 0xcb262924c841c78e628631058e1882)] ?_
  decide +kernel

theorem step4986 : Forces 13 101 7 [1,0,0,0,2,6,4,0,5,0,0,3] [] Required := by
  refine priced 9999 [(385,p 0xcb2629264c41c620c31052679e3882),(68,p 0xcb2629254941c4a0c25051e79e3882),(304,p 0x32c98a49321071e38e1882),(764,p 0x19294a1238e1882)] ?_
  decide +kernel

theorem step4987 : Forces 13 101 7 [1,0,0,0,2,0,4,6,5,0,0,3] [] Required := by
  refine priced 10004 [(99,p 0xcb26292314818a39930c52679a3082),(131,p 0xcb26292314818a39324c51e5962882),(592,p 0x659314918a41320c51e5962882),(132,p 0x659314918a41320c51a5962882),(132,p 0xc94a50631838e1882),(625,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step4988 : Forces 13 101 7 [1,0,0,0,2,0,4,0,5,6,0,3] [] Required := by
  refine priced 10002 [(381,p 0xc98b50c5a4c98839528c51e7962882),(238,p 0xc98b50c5a4a94838f1cc51e5962882),(79,p 0xc98b50c5a4a94838f1cc51658e1882),(635,p 0xc98b50c5a4990838f1cc51658e1882),(96,p 0x3262d42d6910840f1cc51638a1082)] ?_
  decide +kernel

theorem step11772 : Forces 13 101 8 [1,0,0,0,2,0,4,0,5,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step109210 : Forces 13 101 11 [1,7,0,0,2,0,4,0,5,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175916 : Forces 13 101 12 [1,7,10,0,2,0,4,0,5,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175917 : Forces 13 101 12 [1,7,10,11,2,0,4,0,5,0,6,3] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step175918 : Forces 13 101 12 [1,7,10,0,2,11,4,0,5,0,6,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step175919 : Forces 13 101 12 [1,7,10,0,2,0,4,11,5,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step175920 : Forces 13 101 12 [1,7,10,0,2,0,4,0,5,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step109211 : Forces 13 101 11 [1,7,10,0,2,0,4,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step175916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175917⟩, True.intro⟩, step175918⟩, True.intro⟩, step175919⟩, True.intro⟩, step175920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109212 : Forces 13 101 11 [1,7,0,10,2,0,4,0,5,0,6,3] [] Required := by
  refine priced 10000 [(200,p 0x19314932620e4c931441883c518828c2),(533,p 0x1931492e520e44831439882c518828c2),(167,p 0x193149264a0e44831439882c518828c2),(300,p 0x193149264a0e3c731439882c318818c2)] ?_
  decide +kernel

theorem step175921 : Forces 13 101 12 [1,7,0,0,2,10,4,0,5,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354002 : Forces 13 101 14 [1,7,11,0,2,10,4,0,5,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354003 : Forces 13 101 14 [1,7,11,13,2,10,4,0,5,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step354004 : Forces 13 101 14 [1,7,11,0,2,10,4,13,5,0,6,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354005 : Forces 13 101 14 [1,7,11,0,2,10,4,0,5,13,6,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step263882 : Forces 13 101 13 [1,7,11,0,2,10,4,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step354002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354004⟩, True.intro⟩, step354005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175922 : Forces 13 101 12 [1,7,11,0,2,10,4,0,5,0,6,3] [] Required := by
  refine advance 4 6 ?_ step263882
  decide +kernel

theorem step175923 : Forces 13 101 12 [1,7,0,11,2,10,4,0,5,0,6,3] [] Required := by
  refine priced 9998 [(625,p 0xc98a4992907128309414420834618830c2),(208,p 0x64c524b928389418420a34618830c2),(2084,p 0x5294)] ?_
  decide +kernel

theorem step175924 : Forces 13 101 12 [1,7,0,0,2,10,4,11,5,0,6,3] [] Required := by
  refine collision 4 7 7 9 16 ?_
  decide +kernel

theorem step175925 : Forces 13 101 12 [1,7,0,0,2,10,4,0,5,11,6,3] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step109213 : Forces 13 101 11 [1,7,0,0,2,10,4,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step175921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175922⟩, step175923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175924⟩, True.intro⟩, step175925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109214 : Forces 13 101 11 [1,7,0,0,2,0,4,10,5,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262913c518828c2)] ?_
  decide +kernel

theorem step109215 : Forces 13 101 11 [1,7,0,0,2,0,4,0,5,10,6,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step57079 : Forces 13 101 10 [1,7,0,0,2,0,4,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step109210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109211⟩, step109212⟩, True.intro⟩, step109213⟩, True.intro⟩, step109214⟩, True.intro⟩, step109215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26002 : Forces 13 101 9 [1,7,0,0,2,0,4,0,5,0,6,3] [] Required := by
  refine advance 10 12 ?_ step57079
  decide +kernel

theorem step11773 : Forces 13 101 8 [1,7,0,0,2,0,4,0,5,0,6,3] [] Required := by
  refine advance 0 2 ?_ step26002
  decide +kernel

theorem step11774 : Forces 13 101 8 [1,0,7,0,2,0,4,0,5,0,6,3] [] Required := by
  refine priced 10000 [(312,p 0x32629264c41c992628f1c83162882),(313,p 0x32629254a41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step11775 : Forces 13 101 8 [1,0,0,7,2,0,4,0,5,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11776 : Forces 13 101 8 [1,0,0,0,2,7,4,0,5,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11777 : Forces 13 101 8 [1,0,0,0,2,0,4,7,5,0,6,3] [] Required := by
  refine priced 10005 [(104,p 0x326292314818a39930c52699e3882),(209,p 0x326292314818a39324c51e5962882),(416,p 0x19314918a41320c51e5962882),(209,p 0x19314918a41320c5165962882)] ?_
  decide +kernel

theorem step11778 : Forces 13 101 8 [1,0,0,0,2,0,4,0,5,7,6,3] [] Required := by
  refine priced 10003 [(93,p 0xc94839320c51e5962882),(463,p 0xc92839320c51e5962882),(92,p 0xa92838f1cc51e5962882),(278,p 0x992838f1cc51e58e1882),(926,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step4989 : Forces 13 101 7 [1,0,0,0,2,0,4,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step11772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11773⟩, step11774⟩, step11775⟩, True.intro⟩, step11776⟩, True.intro⟩, step11777⟩, True.intro⟩, step11778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1829 : Forces 13 101 6 [1,0,0,0,2,0,4,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step4982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4983⟩, step4984⟩, step4985⟩, True.intro⟩, step4986⟩, True.intro⟩, step4987⟩, True.intro⟩, step4988⟩, step4989⟩, True.intro⟩
  decide +kernel

theorem step1830 : Forces 13 101 6 [1,0,0,0,2,0,4,0,0,5,0,3] [] Required := by
  refine priced 10001 [(278,p 0x19316a32c98839120c51e5962882),(555,p 0x19316a32b94839120c51e5962882),(834,p 0x19316a2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step4990 : Forces 13 101 7 [1,0,0,0,2,0,4,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step57080 : Forces 13 101 10 [1,6,0,0,2,0,4,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109216 : Forces 13 101 11 [1,6,9,0,2,0,4,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step109217 : Forces 13 101 11 [1,6,9,10,2,0,4,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step109218 : Forces 13 101 11 [1,6,9,0,2,10,4,0,0,0,5,3] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step175926 : Forces 13 101 12 [1,6,9,0,2,0,4,10,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175927 : Forces 13 101 12 [1,6,9,11,2,0,4,10,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step175928 : Forces 13 101 12 [1,6,9,0,2,11,4,10,0,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step263883 : Forces 13 101 13 [1,6,9,0,2,0,4,10,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263884 : Forces 13 101 13 [1,6,9,12,2,0,4,10,11,0,5,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step263885 : Forces 13 101 13 [1,6,9,0,2,12,4,10,11,0,5,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step354006 : Forces 13 101 14 [1,6,9,0,2,0,4,10,11,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step354007 : Forces 13 101 14 [1,6,9,13,2,0,4,10,11,12,5,3] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step354008 : Forces 13 101 14 [1,6,9,0,2,13,4,10,11,12,5,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step263886 : Forces 13 101 13 [1,6,9,0,2,0,4,10,11,12,5,3] [] Required := by
  refine splitGap ?_ step354006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354007⟩, True.intro⟩, step354008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175929 : Forces 13 101 12 [1,6,9,0,2,0,4,10,11,0,5,3] [] Required := by
  refine splitGap ?_ step263883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263884⟩, True.intro⟩, step263885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175930 : Forces 13 101 12 [1,6,9,0,2,0,4,10,0,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step109219 : Forces 13 101 11 [1,6,9,0,2,0,4,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step175926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175927⟩, True.intro⟩, step175928⟩, True.intro⟩, True.intro⟩, step175929⟩, step175930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175931 : Forces 13 101 12 [1,6,9,0,2,0,4,0,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175932 : Forces 13 101 12 [1,6,9,11,2,0,4,0,10,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step175933 : Forces 13 101 12 [1,6,9,0,2,11,4,0,10,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step175934 : Forces 13 101 12 [1,6,9,0,2,0,4,11,10,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step175935 : Forces 13 101 12 [1,6,9,0,2,0,4,0,10,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step109220 : Forces 13 101 11 [1,6,9,0,2,0,4,0,10,0,5,3] [] Required := by
  refine splitGap ?_ step175931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175932⟩, True.intro⟩, step175933⟩, True.intro⟩, step175934⟩, True.intro⟩, step175935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109221 : Forces 13 101 11 [1,6,9,0,2,0,4,0,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step57081 : Forces 13 101 10 [1,6,9,0,2,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step109216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109217⟩, True.intro⟩, step109218⟩, True.intro⟩, step109219⟩, step109220⟩, step109221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109222 : Forces 13 101 11 [1,6,0,9,2,0,4,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step109223 : Forces 13 101 11 [1,6,10,9,2,0,4,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step109224 : Forces 13 101 11 [1,6,0,9,2,10,4,0,0,0,5,3] [] Required := by
  refine priced 10002 [(175,p 0x196592d07128309414420834618830c2),(878,p 0xcb2b928388418420a2c518828c2),(526,p 0xba64210)] ?_
  decide +kernel

theorem step109225 : Forces 13 101 11 [1,6,0,9,2,0,4,10,0,0,5,3] [] Required := by
  refine priced 9997 [(357,p 0x1964c4a0624e4c9314418834518828c2),(714,p 0x1964a4a04a4e44831439882c518828c2),(715,p 0x5294)] ?_
  decide +kernel

theorem step109226 : Forces 13 101 11 [1,6,0,9,2,0,4,0,10,0,5,3] [] Required := by
  refine priced 9998 [(115,p 0x19314932620e4c931441883c618830c2),(230,p 0x19314932620e4c9314418834518828c2),(689,p 0x1931492a4a0e44831439882c518828c2),(1035,p 0x5294)] ?_
  decide +kernel

theorem step263887 : Forces 13 101 13 [1,6,0,9,2,0,4,0,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263888 : Forces 13 101 13 [1,6,12,9,2,0,4,0,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step263889 : Forces 13 101 13 [1,6,0,9,2,12,4,0,0,10,5,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step354009 : Forces 13 101 14 [1,6,0,9,2,0,4,12,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step354010 : Forces 13 101 14 [1,6,13,9,2,0,4,12,0,10,5,3] [] Required := by
  refine priced 6 [(1,p 0x6494a04a4e4473143188)] ?_
  decide +kernel

theorem step354011 : Forces 13 101 14 [1,6,0,9,2,13,4,12,0,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step354012 : Forces 13 101 14 [1,6,0,9,2,0,4,12,13,10,5,3] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step263890 : Forces 13 101 13 [1,6,0,9,2,0,4,12,0,10,5,3] [] Required := by
  refine splitGap ?_ step354009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354010⟩, True.intro⟩, True.intro⟩, step354011⟩, True.intro⟩, True.intro⟩, step354012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354013 : Forces 13 101 14 [1,6,0,9,2,0,4,0,12,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step354014 : Forces 13 101 14 [1,6,13,9,2,0,4,0,12,10,5,3] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step354015 : Forces 13 101 14 [1,6,0,9,2,13,4,0,12,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step354016 : Forces 13 101 14 [1,6,0,9,2,0,4,13,12,10,5,3] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step263891 : Forces 13 101 13 [1,6,0,9,2,0,4,0,12,10,5,3] [] Required := by
  refine splitGap ?_ step354013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354014⟩, True.intro⟩, True.intro⟩, step354015⟩, True.intro⟩, step354016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175936 : Forces 13 101 12 [1,6,0,9,2,0,4,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step263887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263888⟩, True.intro⟩, True.intro⟩, step263889⟩, True.intro⟩, step263890⟩, step263891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109227 : Forces 13 101 11 [1,6,0,9,2,0,4,0,0,10,5,3] [] Required := by
  refine advance 3 5 ?_ step175936
  decide +kernel

theorem step57082 : Forces 13 101 10 [1,6,0,9,2,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step109222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109223⟩, True.intro⟩, True.intro⟩, step109224⟩, True.intro⟩, step109225⟩, step109226⟩, step109227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57083 : Forces 13 101 10 [1,6,0,0,2,9,4,0,0,0,5,3] [] Required := by
  refine priced 9999 [(238,p 0x32cb2620e29061482913c718838c2),(238,p 0x32cb2620e29061282913c718838c2),(238,p 0xcaa990838b1c318818c2),(476,p 0xcaa890838b1c318818c2),(239,p 0xca6890838b1c318818c2)] ?_
  decide +kernel

theorem step109228 : Forces 13 101 11 [1,6,0,0,2,0,4,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175937 : Forces 13 101 12 [1,6,10,0,2,0,4,9,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175938 : Forces 13 101 12 [1,6,10,11,2,0,4,9,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175939 : Forces 13 101 12 [1,6,10,0,2,11,4,9,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step263892 : Forces 13 101 13 [1,6,10,0,2,0,4,9,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263893 : Forces 13 101 13 [1,6,10,12,2,0,4,9,11,0,5,3] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step263894 : Forces 13 101 13 [1,6,10,0,2,12,4,9,11,0,5,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step263895 : Forces 13 101 13 [1,6,10,0,2,0,4,9,11,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step175940 : Forces 13 101 12 [1,6,10,0,2,0,4,9,11,0,5,3] [] Required := by
  refine splitGap ?_ step263892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263893⟩, True.intro⟩, step263894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175941 : Forces 13 101 12 [1,6,10,0,2,0,4,9,0,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step109229 : Forces 13 101 11 [1,6,10,0,2,0,4,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step175937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175938⟩, True.intro⟩, step175939⟩, True.intro⟩, True.intro⟩, step175940⟩, step175941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109230 : Forces 13 101 11 [1,6,0,10,2,0,4,9,0,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step109231 : Forces 13 101 11 [1,6,0,0,2,10,4,9,0,0,5,3] [] Required := by
  refine priced 9999 [(182,p 0x1964c4a0624e2d2614929344818840c2),(60,p 0x1964c4a0624e2d2614929334618830c2),(182,p 0x1964c4a0624e292614929334618830c2),(1273,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step175942 : Forces 13 101 12 [1,6,0,0,2,0,4,9,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step263896 : Forces 13 101 13 [1,6,11,0,2,0,4,9,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263897 : Forces 13 101 13 [1,6,11,12,2,0,4,9,10,0,5,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step263898 : Forces 13 101 13 [1,6,11,0,2,12,4,9,10,0,5,3] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step263899 : Forces 13 101 13 [1,6,11,0,2,0,4,9,10,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step175943 : Forces 13 101 12 [1,6,11,0,2,0,4,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step263896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263897⟩, True.intro⟩, step263898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175944 : Forces 13 101 12 [1,6,0,11,2,0,4,9,10,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175945 : Forces 13 101 12 [1,6,0,0,2,11,4,9,10,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step175946 : Forces 13 101 12 [1,6,0,0,2,0,4,9,10,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step109232 : Forces 13 101 11 [1,6,0,0,2,0,4,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step175942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175943⟩, step175944⟩, True.intro⟩, step175945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175947 : Forces 13 101 12 [1,6,0,0,2,0,4,9,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175948 : Forces 13 101 12 [1,6,11,0,2,0,4,9,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step175949 : Forces 13 101 12 [1,6,0,11,2,0,4,9,0,10,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175950 : Forces 13 101 12 [1,6,0,0,2,11,4,9,0,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step175951 : Forces 13 101 12 [1,6,0,0,2,0,4,9,11,10,5,3] [] Required := by
  refine priced 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step109233 : Forces 13 101 11 [1,6,0,0,2,0,4,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step175947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175948⟩, step175949⟩, True.intro⟩, step175950⟩, True.intro⟩, True.intro⟩, step175951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57084 : Forces 13 101 10 [1,6,0,0,2,0,4,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step109228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109229⟩, step109230⟩, True.intro⟩, step109231⟩, True.intro⟩, True.intro⟩, step109232⟩, step109233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109234 : Forces 13 101 11 [1,6,0,0,2,0,4,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175952 : Forces 13 101 12 [1,6,10,0,2,0,4,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175953 : Forces 13 101 12 [1,6,10,11,2,0,4,0,9,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step175954 : Forces 13 101 12 [1,6,10,0,2,11,4,0,9,0,5,3] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step263900 : Forces 13 101 13 [1,6,10,0,2,0,4,11,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263901 : Forces 13 101 13 [1,6,10,12,2,0,4,11,9,0,5,3] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step263902 : Forces 13 101 13 [1,6,10,0,2,12,4,11,9,0,5,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step263903 : Forces 13 101 13 [1,6,10,0,2,0,4,11,9,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step175955 : Forces 13 101 12 [1,6,10,0,2,0,4,11,9,0,5,3] [] Required := by
  refine splitGap ?_ step263900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263901⟩, True.intro⟩, step263902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175956 : Forces 13 101 12 [1,6,10,0,2,0,4,0,9,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step109235 : Forces 13 101 11 [1,6,10,0,2,0,4,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step175952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175953⟩, True.intro⟩, step175954⟩, True.intro⟩, step175955⟩, True.intro⟩, step175956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175957 : Forces 13 101 12 [1,6,0,10,2,0,4,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step175958 : Forces 13 101 12 [1,6,11,10,2,0,4,0,9,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step175959 : Forces 13 101 12 [1,6,0,10,2,11,4,0,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step175960 : Forces 13 101 12 [1,6,0,10,2,0,4,11,9,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(263,p 0xc98a48c520528e44831439882c518828c2),(264,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step354017 : Forces 13 101 14 [1,6,0,10,2,0,4,0,9,11,5,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step354018 : Forces 13 101 14 [1,6,13,10,2,0,4,0,9,11,5,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step354019 : Forces 13 101 14 [1,6,0,10,2,13,4,0,9,11,5,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step354020 : Forces 13 101 14 [1,6,0,10,2,0,4,13,9,11,5,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step263904 : Forces 13 101 13 [1,6,0,10,2,0,4,0,9,11,5,3] [] Required := by
  refine splitGap ?_ step354017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354018⟩, True.intro⟩, True.intro⟩, step354019⟩, True.intro⟩, step354020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175961 : Forces 13 101 12 [1,6,0,10,2,0,4,0,9,11,5,3] [] Required := by
  refine advance 3 5 ?_ step263904
  decide +kernel

theorem step109236 : Forces 13 101 11 [1,6,0,10,2,0,4,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step175957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175958⟩, True.intro⟩, True.intro⟩, step175959⟩, True.intro⟩, step175960⟩, True.intro⟩, step175961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175962 : Forces 13 101 12 [1,6,0,0,2,10,4,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step175963 : Forces 13 101 12 [1,6,11,0,2,10,4,0,9,0,5,3] [] Required := by
  refine priced 2 [(1,p 0x5a9444841c2908)] ?_
  decide +kernel

theorem step175964 : Forces 13 101 12 [1,6,0,11,2,10,4,0,9,0,5,3] [] Required := by
  refine priced 1 [(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step175965 : Forces 13 101 12 [1,6,0,0,2,10,4,11,9,0,5,3] [] Required := by
  refine priced 10003 [(417,p 0x326292314814a39134618830c2),(833,p 0xc94a48d1c318818c2),(833,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step175966 : Forces 13 101 12 [1,6,0,0,2,10,4,0,9,11,5,3] [] Required := by
  refine collision 4 7 9 11 16 ?_
  decide +kernel

theorem step109237 : Forces 13 101 11 [1,6,0,0,2,10,4,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step175962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175963⟩, step175964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175965⟩, True.intro⟩, step175966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175967 : Forces 13 101 12 [1,6,0,0,2,0,4,10,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step263905 : Forces 13 101 13 [1,6,11,0,2,0,4,10,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263906 : Forces 13 101 13 [1,6,11,12,2,0,4,10,9,0,5,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step263907 : Forces 13 101 13 [1,6,11,0,2,12,4,10,9,0,5,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step263908 : Forces 13 101 13 [1,6,11,0,2,0,4,10,9,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step175968 : Forces 13 101 12 [1,6,11,0,2,0,4,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step263905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263906⟩, True.intro⟩, step263907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175969 : Forces 13 101 12 [1,6,0,11,2,0,4,10,9,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(263,p 0xc98a48c520528e44831439882c518828c2),(264,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step175970 : Forces 13 101 12 [1,6,0,0,2,11,4,10,9,0,5,3] [] Required := by
  refine priced 10003 [(417,p 0x326292314814a39134618830c2),(833,p 0xc94a48d1c318818c2),(833,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step175971 : Forces 13 101 12 [1,6,0,0,2,0,4,10,9,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step109238 : Forces 13 101 11 [1,6,0,0,2,0,4,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step175967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175968⟩, step175969⟩, True.intro⟩, step175970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175972 : Forces 13 101 12 [1,6,0,0,2,0,4,0,9,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175973 : Forces 13 101 12 [1,6,11,0,2,0,4,0,9,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step263909 : Forces 13 101 13 [1,6,0,11,2,0,4,0,9,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263910 : Forces 13 101 13 [1,6,12,11,2,0,4,0,9,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step263911 : Forces 13 101 13 [1,6,0,11,2,12,4,0,9,10,5,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step263912 : Forces 13 101 13 [1,6,0,11,2,0,4,12,9,10,5,3] [] Required := by
  refine priced 9997 [(241,p 0x4c8314418834518828c2),(602,p 0x44831441882c518828c2),(241,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step175974 : Forces 13 101 12 [1,6,0,11,2,0,4,0,9,10,5,3] [] Required := by
  refine splitGap ?_ step263909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263910⟩, True.intro⟩, True.intro⟩, step263911⟩, True.intro⟩, step263912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175975 : Forces 13 101 12 [1,6,0,0,2,11,4,0,9,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step175976 : Forces 13 101 12 [1,6,0,0,2,0,4,11,9,10,5,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step109239 : Forces 13 101 11 [1,6,0,0,2,0,4,0,9,10,5,3] [] Required := by
  refine splitGap ?_ step175972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175973⟩, step175974⟩, True.intro⟩, step175975⟩, True.intro⟩, step175976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57085 : Forces 13 101 10 [1,6,0,0,2,0,4,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step109234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109235⟩, step109236⟩, True.intro⟩, step109237⟩, True.intro⟩, step109238⟩, True.intro⟩, step109239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109240 : Forces 13 101 11 [1,6,0,0,2,0,4,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109241 : Forces 13 101 11 [1,6,10,0,2,0,4,0,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step175977 : Forces 13 101 12 [1,6,0,10,2,0,4,0,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step175978 : Forces 13 101 12 [1,6,11,10,2,0,4,0,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step175979 : Forces 13 101 12 [1,6,0,10,2,11,4,0,0,9,5,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step354021 : Forces 13 101 14 [1,6,0,10,2,0,4,11,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step354022 : Forces 13 101 14 [1,6,13,10,2,0,4,11,0,9,5,3] [] Required := by
  refine priced 8 [(1,p 0x64a4a04a4e4483143988)] ?_
  decide +kernel

theorem step354023 : Forces 13 101 14 [1,6,0,10,2,13,4,11,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step354024 : Forces 13 101 14 [1,6,0,10,2,0,4,11,13,9,5,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step263913 : Forces 13 101 13 [1,6,0,10,2,0,4,11,0,9,5,3] [] Required := by
  refine splitGap ?_ step354021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354022⟩, True.intro⟩, True.intro⟩, step354023⟩, True.intro⟩, True.intro⟩, step354024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175980 : Forces 13 101 12 [1,6,0,10,2,0,4,11,0,9,5,3] [] Required := by
  refine advance 3 5 ?_ step263913
  decide +kernel

theorem step354025 : Forces 13 101 14 [1,6,0,10,2,0,4,0,11,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step354026 : Forces 13 101 14 [1,6,13,10,2,0,4,0,11,9,5,3] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step354027 : Forces 13 101 14 [1,6,0,10,2,13,4,0,11,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step354028 : Forces 13 101 14 [1,6,0,10,2,0,4,13,11,9,5,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step263914 : Forces 13 101 13 [1,6,0,10,2,0,4,0,11,9,5,3] [] Required := by
  refine splitGap ?_ step354025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354026⟩, True.intro⟩, True.intro⟩, step354027⟩, True.intro⟩, step354028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175981 : Forces 13 101 12 [1,6,0,10,2,0,4,0,11,9,5,3] [] Required := by
  refine advance 3 5 ?_ step263914
  decide +kernel

theorem step109242 : Forces 13 101 11 [1,6,0,10,2,0,4,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step175977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175978⟩, True.intro⟩, True.intro⟩, step175979⟩, True.intro⟩, step175980⟩, step175981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109243 : Forces 13 101 11 [1,6,0,0,2,10,4,0,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step109244 : Forces 13 101 11 [1,6,0,0,2,0,4,10,0,9,5,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step175982 : Forces 13 101 12 [1,6,0,0,2,0,4,0,10,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175983 : Forces 13 101 12 [1,6,11,0,2,0,4,0,10,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step263915 : Forces 13 101 13 [1,6,0,11,2,0,4,0,10,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263916 : Forces 13 101 13 [1,6,12,11,2,0,4,0,10,9,5,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step263917 : Forces 13 101 13 [1,6,0,11,2,12,4,0,10,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step263918 : Forces 13 101 13 [1,6,0,11,2,0,4,12,10,9,5,3] [] Required := by
  refine priced 9997 [(241,p 0x4c8314418834518828c2),(602,p 0x44831441882c518828c2),(241,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step175984 : Forces 13 101 12 [1,6,0,11,2,0,4,0,10,9,5,3] [] Required := by
  refine splitGap ?_ step263915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263916⟩, True.intro⟩, True.intro⟩, step263917⟩, True.intro⟩, step263918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175985 : Forces 13 101 12 [1,6,0,0,2,11,4,0,10,9,5,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step175986 : Forces 13 101 12 [1,6,0,0,2,0,4,11,10,9,5,3] [] Required := by
  refine priced 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step109245 : Forces 13 101 11 [1,6,0,0,2,0,4,0,10,9,5,3] [] Required := by
  refine splitGap ?_ step175982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175983⟩, step175984⟩, True.intro⟩, step175985⟩, True.intro⟩, step175986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57086 : Forces 13 101 10 [1,6,0,0,2,0,4,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step109240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109241⟩, step109242⟩, True.intro⟩, step109243⟩, True.intro⟩, step109244⟩, step109245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26003 : Forces 13 101 9 [1,6,0,0,2,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step57080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57081⟩, step57082⟩, True.intro⟩, step57083⟩, True.intro⟩, step57084⟩, step57085⟩, step57086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11779 : Forces 13 101 8 [1,6,0,0,2,0,4,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step26003
  decide +kernel

theorem step4991 : Forces 13 101 7 [1,6,0,0,2,0,4,0,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step11779
  decide +kernel

end Pure13L101
