import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4045 : Forces 15 137 11 [1,3,0,0,0,0,7,0,5,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step4046 : Forces 15 137 11 [1,3,10,0,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step9034 : Forces 15 137 12 [1,3,0,10,0,0,7,0,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9035 : Forces 15 137 12 [1,3,11,10,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step9036 : Forces 15 137 12 [1,3,0,10,11,0,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 10003 [(208,p 0xeba72d435692e520e549314398834518828c2),(417,p 0xeba72d431692e520e4c8314398834518828c2),(417,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17928 : Forces 15 137 13 [1,3,0,10,0,11,7,0,5,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17929 : Forces 15 137 13 [1,3,12,10,0,11,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 9999 [(83,p 0x75d396a1cb4972d0716831524a40e51872883942),(417,p 0x75d396a1cb49729071483111ca40c51862883142),(750,p 0x7592d6a16b49325071a2948),(333,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step17930 : Forces 15 137 13 [1,3,0,10,12,11,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step17931 : Forces 15 137 13 [1,3,0,10,0,11,7,12,5,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step17932 : Forces 15 137 13 [1,3,0,10,0,11,7,0,5,9,12,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x74e62c731439892e5a0e29062239483c618830c2),(80,p 0x74e62c731439892e5a0e290622394824418820c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step17933 : Forces 15 137 13 [1,3,0,10,0,11,7,0,5,9,0,12,6,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step9037 : Forces 15 137 12 [1,3,0,10,0,11,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step17928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17929⟩, True.intro⟩, step17930⟩, True.intro⟩, True.intro⟩, step17931⟩, True.intro⟩, True.intro⟩, step17932⟩, step17933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9038 : Forces 15 137 12 [1,3,0,10,0,0,7,11,5,9,0,0,6,2] [] Required := by
  refine priced 10004 [(227,p 0xeba72d4396918b40b59caaa49483c618830c2),(368,p 0xeba72d4396916b40b59caa639482c518828c2),(340,p 0x1d64b5a879a294824418820c2),(425,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step9039 : Forces 15 137 12 [1,3,0,10,0,0,7,0,5,9,11,0,6,2] [] Required := by
  refine priced 49 [(1,p 0xe9cc58e628731264b41cba641483c718838c2),(2,p 0xe9cc58e62873125cb41caa2394834518828c2),(1,p 0xe9cc58e62873125ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step17934 : Forces 15 137 13 [1,3,0,10,0,0,7,0,5,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17935 : Forces 15 137 13 [1,3,12,10,0,0,7,0,5,9,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0x325ad44c841c79a2948)] ?_
  decide +kernel

theorem step17936 : Forces 15 137 13 [1,3,0,10,12,0,7,0,5,9,0,11,6,2] [] Required := by
  refine priced 10000 [(106,p 0x3a72d439692e5a0e54931441883c618830c2),(213,p 0x3a72d435692e520e54931439882c518828c2),(248,p 0x3a72d431692a520e4c731439882c518828c2),(497,p 0x3a62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17937 : Forces 15 137 13 [1,3,0,10,0,12,7,0,5,9,0,11,6,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step17938 : Forces 15 137 13 [1,3,0,10,0,0,7,12,5,9,0,11,6,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step17939 : Forces 15 137 13 [1,3,0,10,0,0,7,0,5,9,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9040 : Forces 15 137 12 [1,3,0,10,0,0,7,0,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step17934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17935⟩, True.intro⟩, step17936⟩, step17937⟩, True.intro⟩, step17938⟩, True.intro⟩, True.intro⟩, step17939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4047 : Forces 15 137 11 [1,3,0,10,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step9034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9035⟩, True.intro⟩, step9036⟩, step9037⟩, True.intro⟩, step9038⟩, True.intro⟩, True.intro⟩, step9039⟩, step9040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9041 : Forces 15 137 12 [1,3,0,0,10,0,7,0,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9042 : Forces 15 137 12 [1,3,11,0,10,0,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step9043 : Forces 15 137 12 [1,3,0,11,10,0,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 10003 [(208,p 0xeba72d435692e520e549314398834518828c2),(417,p 0xeba72d431692e520e4c8314398834518828c2),(417,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step9044 : Forces 15 137 12 [1,3,0,0,10,11,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 10004 [(155,p 0xeba72d439692e5a0e29061282913c718838c2),(388,p 0xeba72d439692e5a0e290612828f34618830c2),(155,p 0xeba72d439692e520e290612828f34618830c2),(310,p 0x74b5ac99083891c318818c2),(77,p 0x3a5ad61c318818c2)] ?_
  decide +kernel

theorem step9045 : Forces 15 137 12 [1,3,0,0,10,0,7,11,5,9,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xeba72d4396918b40b59ca92629134618830c2),(1,p 0x1d2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step9046 : Forces 15 137 12 [1,3,0,0,10,0,7,0,5,9,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc58e628731264b41c992628f34618830c2)] ?_
  decide +kernel

theorem step17940 : Forces 15 137 13 [1,3,0,0,10,0,7,0,5,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17941 : Forces 15 137 13 [1,3,12,0,10,0,7,0,5,9,0,11,6,2] [] Required := by
  refine priced 10001 [(220,p 0x3a72d439692e520e4c831478a41852082902),(659,p 0x3a62d42d692a520e44731458a41852082902),(330,p 0xb5ac99083873182108),(1868,p 0x2d6b1084073182108),(330,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step17942 : Forces 15 137 13 [1,3,0,12,10,0,7,0,5,9,0,11,6,2] [] Required := by
  refine priced 10000 [(106,p 0x3a72d439692e5a0e54931441883c618830c2),(213,p 0x3a72d435692e520e54931439882c518828c2),(248,p 0x3a72d431692a520e4c731439882c518828c2),(497,p 0x3a62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17943 : Forces 15 137 13 [1,3,0,0,10,12,7,0,5,9,0,11,6,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step17944 : Forces 15 137 13 [1,3,0,0,10,0,7,12,5,9,0,11,6,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step17945 : Forces 15 137 13 [1,3,0,0,10,0,7,0,5,9,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9047 : Forces 15 137 12 [1,3,0,0,10,0,7,0,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step17940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17941⟩, step17942⟩, True.intro⟩, step17943⟩, True.intro⟩, step17944⟩, True.intro⟩, True.intro⟩, step17945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4048 : Forces 15 137 11 [1,3,0,0,10,0,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step9041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9042⟩, step9043⟩, True.intro⟩, step9044⟩, True.intro⟩, step9045⟩, True.intro⟩, True.intro⟩, step9046⟩, step9047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4049 : Forces 15 137 11 [1,3,0,0,0,10,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 73 [(4,p 0x1d74e5a872d25cb41c520c4cf3c618830c2),(2,p 0x1d74c5a85ad254a41c4a0c3cd24418820c2),(2,p 0x74b5ac4a102c91c318818c2),(1,p 0x74b5ac42102c91c318818c2),(2,p 0xc6302108)] ?_
  decide +kernel

theorem step4050 : Forces 15 137 11 [1,3,0,0,0,0,7,10,5,9,0,0,6,2] [] Required := by
  refine priced 1000001 [(11905,p 0xeba72d4396916b4154cf34618830c2),(23809,p 0xeba72d4396916b4154cf34518828c2),(11905,p 0xeba72d4396916b4134cf34518828c2),(47619,p 0x75d2d6a16b4913cd2c418820c2),(11905,p 0x75d2d6a16b4913cb2c418820c2),(11905,p 0xe96b58f34b24318818c2),(11904,p 0xe96b58f3491c318818c2)] ?_
  decide +kernel

theorem step4051 : Forces 15 137 11 [1,3,0,0,0,0,7,0,5,9,10,0,6,2] [] Required := by
  refine priced 9995 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(312,p 0x1d398b1cc50c624b94839344f2c518828c2),(625,p 0x631818c6)] ?_
  decide +kernel

theorem step9048 : Forces 15 137 12 [1,3,0,0,0,0,7,0,5,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b94839344f34518828c2),(2,p 0xe96b50b5a4a9283913cd24418820c2),(2,p 0xb5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step9049 : Forces 15 137 12 [1,3,11,0,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step17946 : Forces 15 137 13 [1,3,0,11,0,0,7,0,5,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17947 : Forces 15 137 13 [1,3,12,11,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17948 : Forces 15 137 13 [1,3,0,11,12,0,7,0,5,9,0,10,6,2] [] Required := by
  refine priced 10004 [(217,p 0x3a72d439692e520e549314398834618830c2),(218,p 0x3a72d439692e520e549314398834518828c2),(435,p 0x3a6ad431692a520e4c731439882c518828c2),(434,p 0x5ad64c841c398c1c318818c2)] ?_
  decide +kernel

theorem step28787 : Forces 15 137 14 [1,3,0,11,0,12,7,0,5,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28788 : Forces 15 137 14 [1,3,13,11,0,12,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28789 : Forces 15 137 14 [1,3,0,11,13,12,7,0,5,9,0,10,6,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step28790 : Forces 15 137 14 [1,3,0,11,0,12,7,13,5,9,0,10,6,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step28791 : Forces 15 137 14 [1,3,0,11,0,12,7,0,5,9,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17949 : Forces 15 137 13 [1,3,0,11,0,12,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step28787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28788⟩, True.intro⟩, step28789⟩, True.intro⟩, True.intro⟩, step28790⟩, True.intro⟩, True.intro⟩, step28791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17950 : Forces 15 137 13 [1,3,0,11,0,0,7,12,5,9,0,10,6,2] [] Required := by
  refine priced 9999 [(567,p 0x3a72d4396916b40b59caa641482c518828c2),(426,p 0x64b5a879a294824418820c2),(355,p 0xb5ac79a29481c318818c2),(425,p 0xb5ac79629481c318818c2)] ?_
  decide +kernel

theorem step17951 : Forces 15 137 13 [1,3,0,11,0,0,7,0,5,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9050 : Forces 15 137 12 [1,3,0,11,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step17946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17947⟩, True.intro⟩, step17948⟩, step17949⟩, True.intro⟩, step17950⟩, True.intro⟩, True.intro⟩, step17951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17952 : Forces 15 137 13 [1,3,0,0,11,0,7,0,5,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17953 : Forces 15 137 13 [1,3,12,0,11,0,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17954 : Forces 15 137 13 [1,3,0,12,11,0,7,0,5,9,0,10,6,2] [] Required := by
  refine priced 10004 [(217,p 0x3a72d439692e520e549314398834618830c2),(218,p 0x3a72d439692e520e549314398834518828c2),(435,p 0x3a6ad431692a520e4c731439882c518828c2),(434,p 0x5ad64c841c398c1c318818c2)] ?_
  decide +kernel

theorem step17955 : Forces 15 137 13 [1,3,0,0,11,12,7,0,5,9,0,10,6,2] [] Required := by
  refine priced 10004 [(556,p 0x3a72d439692e520e290612828f3c618830c2),(185,p 0x3a72d439692e520e290612828f2c518828c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step17956 : Forces 15 137 13 [1,3,0,0,11,0,7,12,5,9,0,10,6,2] [] Required := by
  refine priced 10005 [(112,p 0x3a72d4396918b40b59ca94629134518828c2),(447,p 0x3a72d4396918b40b59c990628d2c518828c2),(1620,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step17957 : Forces 15 137 13 [1,3,0,0,11,0,7,0,5,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9051 : Forces 15 137 12 [1,3,0,0,11,0,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step17952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17953⟩, step17954⟩, True.intro⟩, step17955⟩, True.intro⟩, step17956⟩, True.intro⟩, True.intro⟩, step17957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9052 : Forces 15 137 12 [1,3,0,0,0,11,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step9053 : Forces 15 137 12 [1,3,0,0,0,0,7,11,5,9,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step9054 : Forces 15 137 12 [1,3,0,0,0,0,7,0,5,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step4052 : Forces 15 137 11 [1,3,0,0,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step9048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9049⟩, step9050⟩, step9051⟩, step9052⟩, True.intro⟩, step9053⟩, True.intro⟩, True.intro⟩, step9054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2013 : Forces 15 137 10 [1,3,0,0,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step4045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4046⟩, step4047⟩, step4048⟩, step4049⟩, True.intro⟩, step4050⟩, True.intro⟩, True.intro⟩, step4051⟩, step4052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4053 : Forces 15 137 11 [1,3,0,0,0,0,7,0,5,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524b94839344f34518828c2),(2,p 0x3a73165cb524a9283913cd24418820c2),(2,p 0x731854a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step4054 : Forces 15 137 11 [1,3,10,0,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 9999 [(367,p 0x1d398b3a72925cb41caa678e41862083102),(92,p 0x1d398b325a9254941c89e58a41842082102),(183,p 0x1d398b2e5a9254941c89e58a41842082102),(459,p 0x1d398b2e5a9254941c89e58841842082102),(92,p 0x1d398b2e5a924c941c89e58841842082102),(91,p 0x1d398b2e5a924c941c79e58841842082102)] ?_
  decide +kernel

theorem step4055 : Forces 15 137 11 [1,3,0,10,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925ca41c9a2394834518828c2),(1,p 0x1d398b2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step9055 : Forces 15 137 12 [1,3,0,0,10,0,7,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9056 : Forces 15 137 12 [1,3,11,0,10,0,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0xe9cc59d39492e5a0e54931478c41862083102),(416,p 0xe9cc5972d492a4a0e44731458a41842082102),(417,p 0xe9cc5972d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step9057 : Forces 15 137 12 [1,3,0,11,10,0,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e4c8314398834518828c2),(1,p 0xe9cc5972d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step9058 : Forces 15 137 12 [1,3,0,0,10,11,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0xe9cc59d39492e5a0e290612828f34618830c2),(416,p 0x74e62cb96a495250710830d24418820c2),(417,p 0x74e62cb96a493250710830b24418820c2)] ?_
  decide +kernel

theorem step9059 : Forces 15 137 12 [1,3,0,0,10,0,7,11,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(492,p 0xe9cc59d314916a40a51c992628f2c518828c2),(328,p 0xe9cc5992d4916a40a51c992628d2c518828c2),(164,p 0x74e62cb96a48a52088e628b2c418820c2),(164,p 0x74e62cb96a48a52088e628b24418820c2),(163,p 0x3a6b1654a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step9060 : Forces 15 137 12 [1,3,0,0,10,0,7,0,5,11,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc58e628731264b41c992628f34618830c2)] ?_
  decide +kernel

theorem step9061 : Forces 15 137 12 [1,3,0,0,10,0,7,0,5,0,9,11,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4056 : Forces 15 137 11 [1,3,0,0,10,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step9055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9056⟩, step9057⟩, True.intro⟩, step9058⟩, True.intro⟩, step9059⟩, True.intro⟩, step9060⟩, True.intro⟩, step9061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4057 : Forces 15 137 11 [1,3,0,0,0,10,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1d398b3a72925cb41c520c4cf34618830c2),(416,p 0x1d398b2e5a9254941c420c3cd24418820c2),(417,p 0x1d398b2e5a924c941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step4058 : Forces 15 137 11 [1,3,0,0,0,0,7,10,5,0,9,0,6,2] [] Required := by
  refine priced 10001 [(385,p 0x1d398b3a62922d4816a3934cf2c518828c2),(128,p 0x1d398b2e5a922d4814a39344f2c518828c2),(384,p 0xe9cc5972d4914a4113cd24418820c2),(513,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step4059 : Forces 15 137 11 [1,3,0,0,0,0,7,0,5,10,9,0,6,2] [] Required := by
  refine priced 9995 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(312,p 0x1d398b1cc50c624b94839344f2c518828c2),(625,p 0x631818c6)] ?_
  decide +kernel

theorem step4060 : Forces 15 137 11 [1,3,0,0,0,0,7,0,5,0,9,10,6,2] [] Required := by
  refine priced 10000 [(476,p 0x74d524a92839344f2c518828c2),(476,p 0x64b52499283913cd24418820c2),(953,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2014 : Forces 15 137 10 [1,3,0,0,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step4053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4054⟩, step4055⟩, step4056⟩, step4057⟩, True.intro⟩, step4058⟩, True.intro⟩, step4059⟩, True.intro⟩, step4060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4061 : Forces 15 137 11 [1,3,0,0,0,0,7,0,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step4062 : Forces 15 137 11 [1,3,10,0,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084206962108)] ?_
  decide +kernel

theorem step9062 : Forces 15 137 12 [1,3,0,10,0,0,7,0,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9063 : Forces 15 137 12 [1,3,11,10,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step9064 : Forces 15 137 12 [1,3,0,10,11,0,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 61 [(4,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2),(1,p 0x7592d492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step17958 : Forces 15 137 13 [1,3,0,10,0,11,7,0,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17959 : Forces 15 137 13 [1,3,12,10,0,11,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17960 : Forces 15 137 13 [1,3,0,10,12,11,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1d6cc524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step17961 : Forces 15 137 13 [1,3,0,10,0,11,7,12,5,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17962 : Forces 15 137 13 [1,3,0,10,0,11,7,0,5,12,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step17963 : Forces 15 137 13 [1,3,0,10,0,11,7,0,5,0,12,9,6,2] [] Required := by
  refine priced 25 [(1,p 0x1d31492a520e25061e39482c418820c2),(1,p 0x192d492a4a0e21061e314824418820c2),(1,p 0x172d492a4a0e21061e314824418820c2),(1,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9065 : Forces 15 137 12 [1,3,0,10,0,11,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step17958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17959⟩, True.intro⟩, step17960⟩, True.intro⟩, True.intro⟩, step17961⟩, True.intro⟩, step17962⟩, step17963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9066 : Forces 15 137 12 [1,3,0,10,0,0,7,11,5,0,0,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x75b314914a40a51c9a239482c518828c2),(1,p 0x7592d4914a40a51c99e31482c418820c2)] ?_
  decide +kernel

theorem step17964 : Forces 15 137 13 [1,3,0,10,0,0,7,0,5,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17965 : Forces 15 137 13 [1,3,12,10,0,0,7,0,5,11,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17966 : Forces 15 137 13 [1,3,0,10,12,0,7,0,5,11,0,9,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step28792 : Forces 15 137 14 [1,3,0,10,0,12,7,0,5,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28793 : Forces 15 137 14 [1,3,13,10,0,12,7,0,5,11,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28794 : Forces 15 137 14 [1,3,0,10,13,12,7,0,5,11,0,9,6,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step28795 : Forces 15 137 14 [1,3,0,10,0,12,7,13,5,11,0,9,6,2] [] Required := by
  refine priced 10000 [(133,p 0xe9cb50e5a462d02d672a49483c618830c2),(267,p 0x3a5ad42d691e39482c418820c2),(1067,p 0x3a5ad42d691e314824418820c2),(400,p 0x294a)] ?_
  decide +kernel

theorem step28796 : Forces 15 137 14 [1,3,0,10,0,12,7,0,5,11,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17967 : Forces 15 137 13 [1,3,0,10,0,12,7,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step28792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28793⟩, True.intro⟩, step28794⟩, True.intro⟩, True.intro⟩, step28795⟩, True.intro⟩, True.intro⟩, step28796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17968 : Forces 15 137 13 [1,3,0,10,0,0,7,12,5,11,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17969 : Forces 15 137 13 [1,3,0,10,0,0,7,0,5,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9067 : Forces 15 137 12 [1,3,0,10,0,0,7,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step17964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17965⟩, True.intro⟩, step17966⟩, step17967⟩, True.intro⟩, step17968⟩, True.intro⟩, True.intro⟩, step17969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9068 : Forces 15 137 12 [1,3,0,10,0,0,7,0,5,0,11,9,6,2] [] Required := by
  refine priced 10002 [(408,p 0x3a6a925ca41c9a239482c518828c2),(204,p 0x325a9254941c89e39482c418820c2),(612,p 0x2e5a9254941c89e314824418820c2),(205,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step4063 : Forces 15 137 11 [1,3,0,10,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step9062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9063⟩, True.intro⟩, step9064⟩, step9065⟩, True.intro⟩, step9066⟩, True.intro⟩, step9067⟩, step9068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9069 : Forces 15 137 12 [1,3,0,0,10,0,7,0,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9070 : Forces 15 137 12 [1,3,11,0,10,0,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step9071 : Forces 15 137 12 [1,3,0,11,10,0,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 61 [(4,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2),(1,p 0x7592d492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step17970 : Forces 15 137 13 [1,3,0,0,10,11,7,0,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step17971 : Forces 15 137 13 [1,3,12,0,10,11,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17972 : Forces 15 137 13 [1,3,0,12,10,11,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1d6cc524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step17973 : Forces 15 137 13 [1,3,0,0,10,11,7,12,5,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17974 : Forces 15 137 13 [1,3,0,0,10,11,7,0,5,12,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step17975 : Forces 15 137 13 [1,3,0,0,10,11,7,0,5,0,12,9,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step9072 : Forces 15 137 12 [1,3,0,0,10,11,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step17970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17971⟩, step17972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17973⟩, True.intro⟩, step17974⟩, step17975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9073 : Forces 15 137 12 [1,3,0,0,10,0,7,11,5,0,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c990628f2c518828c2),(1333,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step17976 : Forces 15 137 13 [1,3,0,0,10,0,7,0,5,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17977 : Forces 15 137 13 [1,3,12,0,10,0,7,0,5,11,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17978 : Forces 15 137 13 [1,3,0,12,10,0,7,0,5,11,0,9,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step17979 : Forces 15 137 13 [1,3,0,0,10,12,7,0,5,11,0,9,6,2] [] Required := by
  refine priced 10004 [(556,p 0x3a72d439692e520e290612828f3c618830c2),(185,p 0x3a72d439692e520e290612828f2c518828c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step17980 : Forces 15 137 13 [1,3,0,0,10,0,7,12,5,11,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17981 : Forces 15 137 13 [1,3,0,0,10,0,7,0,5,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9074 : Forces 15 137 12 [1,3,0,0,10,0,7,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step17976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17977⟩, step17978⟩, True.intro⟩, step17979⟩, True.intro⟩, step17980⟩, True.intro⟩, True.intro⟩, step17981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9075 : Forces 15 137 12 [1,3,0,0,10,0,7,0,5,0,11,9,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4064 : Forces 15 137 11 [1,3,0,0,10,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step9069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9070⟩, step9071⟩, True.intro⟩, step9072⟩, True.intro⟩, step9073⟩, True.intro⟩, step9074⟩, step9075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4065 : Forces 15 137 11 [1,3,0,0,0,10,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step4066 : Forces 15 137 11 [1,3,0,0,0,0,7,10,5,0,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step4067 : Forces 15 137 11 [1,3,0,0,0,0,7,0,5,10,0,9,6,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step4068 : Forces 15 137 11 [1,3,0,0,0,0,7,0,5,0,10,9,6,2] [] Required := by
  refine priced 10000 [(476,p 0x74d524a92839344f2c518828c2),(476,p 0x64b52499283913cd24418820c2),(953,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2015 : Forces 15 137 10 [1,3,0,0,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step4061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4062⟩, step4063⟩, step4064⟩, step4065⟩, True.intro⟩, step4066⟩, True.intro⟩, step4067⟩, step4068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
