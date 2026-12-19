import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10453 : Forces 13 101 8 [1,2,0,0,0,0,6,0,4,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10454 : Forces 13 101 8 [1,2,7,0,0,0,6,0,4,0,0,5] [] Required := by
  refine priced 100 [(6,p 0xcb2629254a41c9a268a41852082902),(9,p 0xcb25a924c941c79e58841842082102),(1,p 0xcae52924c841c7962108),(4,p 0x32529421081e294a),(3,p 0x62d621081e294a),(2,p 0xb5ac294a)] ?_
  decide +kernel

theorem step10455 : Forces 13 101 8 [1,2,0,7,0,0,6,0,4,0,0,5] [] Required := by
  refine priced 9 [(1,p 0xcb262925ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step22298 : Forces 13 101 9 [1,2,0,0,7,0,6,0,4,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22299 : Forces 13 101 9 [1,2,8,0,7,0,6,0,4,0,0,5] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step22300 : Forces 13 101 9 [1,2,0,8,7,0,6,0,4,0,0,5] [] Required := by
  refine priced 9997 [(145,p 0x6593149325a0e54931441883c718838c2),(652,p 0x6593149324a0e4c831439882c518828c2),(217,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step22301 : Forces 13 101 9 [1,2,0,0,7,8,6,0,4,0,0,5] [] Required := by
  refine priced 10002 [(222,p 0x65931492e520e250612828f2c518828c2),(667,p 0x65931492a520e250610828f2c518828c2),(444,p 0x1964b524990838b1c318818c2),(223,p 0x65529491084091c318818c2)] ?_
  decide +kernel

theorem step22302 : Forces 13 101 9 [1,2,0,0,7,0,6,8,4,0,0,5] [] Required := by
  refine priced 10 [(1,p 0x659314916a40a51c992628f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step22303 : Forces 13 101 9 [1,2,0,0,7,0,6,0,4,8,0,5] [] Required := by
  refine priced 10001 [(833,p 0x64c5a862d25ca41c890628f2c518828c2),(834,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step50237 : Forces 13 101 10 [1,2,0,0,7,0,6,0,4,0,8,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100885 : Forces 13 101 11 [1,2,9,0,7,0,6,0,4,0,8,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step100886 : Forces 13 101 11 [1,2,9,10,7,0,6,0,4,0,8,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step404017 : Forces 13 101 15 [1,2,9,0,7,10,6,0,4,0,8,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404018 : Forces 13 101 15 [1,2,9,14,7,10,6,0,4,0,8,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step404019 : Forces 13 101 15 [1,2,9,0,7,10,6,14,4,0,8,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0x54a5242108)] ?_
  decide +kernel

theorem step432231 : Forces 13 101 16 [1,2,9,0,7,10,6,0,4,14,8,5] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step432232 : Forces 13 101 16 [1,2,9,15,7,10,6,0,4,14,8,5] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step432233 : Forces 13 101 16 [1,2,9,0,7,10,6,15,4,14,8,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step404020 : Forces 13 101 15 [1,2,9,0,7,10,6,0,4,14,8,5] [] Required := by
  refine splitGap ?_ step432231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349147 : Forces 13 101 14 [1,2,9,0,7,10,6,0,4,0,8,5] [] Required := by
  refine splitGap ?_ step404017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404019⟩, True.intro⟩, step404020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253272 : Forces 13 101 13 [1,2,9,0,7,10,6,0,4,0,8,5] [] Required := by
  refine advance 10 12 ?_ step349147
  decide +kernel

theorem step165919 : Forces 13 101 12 [1,2,9,0,7,10,6,0,4,0,8,5] [] Required := by
  refine advance 0 3 ?_ step253272
  decide +kernel

theorem step100887 : Forces 13 101 11 [1,2,9,0,7,10,6,0,4,0,8,5] [] Required := by
  refine advance 1 3 ?_ step165919
  decide +kernel

theorem step100888 : Forces 13 101 11 [1,2,9,0,7,0,6,10,4,0,8,5] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c931478a41852082902),(527,p 0xc98a48a520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step100889 : Forces 13 101 11 [1,2,9,0,7,0,6,0,4,10,8,5] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(833,p 0x264a0e3c73142908)] ?_
  decide +kernel

theorem step50238 : Forces 13 101 10 [1,2,9,0,7,0,6,0,4,0,8,5] [] Required := by
  refine splitGap ?_ step100885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100886⟩, True.intro⟩, step100887⟩, True.intro⟩, step100888⟩, True.intro⟩, step100889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50239 : Forces 13 101 10 [1,2,0,9,7,0,6,0,4,0,8,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100890 : Forces 13 101 11 [1,2,0,0,7,9,6,0,4,0,8,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100891 : Forces 13 101 11 [1,2,10,0,7,9,6,0,4,0,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100892 : Forces 13 101 11 [1,2,0,10,7,9,6,0,4,0,8,5] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step100893 : Forces 13 101 11 [1,2,0,0,7,9,6,10,4,0,8,5] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step100894 : Forces 13 101 11 [1,2,0,0,7,9,6,0,4,10,8,5] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step50240 : Forces 13 101 10 [1,2,0,0,7,9,6,0,4,0,8,5] [] Required := by
  refine splitGap ?_ step100890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100891⟩, step100892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100893⟩, True.intro⟩, step100894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50241 : Forces 13 101 10 [1,2,0,0,7,0,6,9,4,0,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step50242 : Forces 13 101 10 [1,2,0,0,7,0,6,0,4,9,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22304 : Forces 13 101 9 [1,2,0,0,7,0,6,0,4,0,8,5] [] Required := by
  refine splitGap ?_ step50237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50238⟩, step50239⟩, True.intro⟩, step50240⟩, True.intro⟩, step50241⟩, True.intro⟩, step50242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10456 : Forces 13 101 8 [1,2,0,0,7,0,6,0,4,0,0,5] [] Required := by
  refine splitGap ?_ step22298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22299⟩, step22300⟩, True.intro⟩, step22301⟩, True.intro⟩, step22302⟩, True.intro⟩, step22303⟩, step22304⟩, True.intro⟩
  decide +kernel

theorem step22305 : Forces 13 101 9 [1,2,0,0,0,7,6,0,4,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step22306 : Forces 13 101 9 [1,2,8,0,0,7,6,0,4,0,0,5] [] Required := by
  refine priced 10000 [(345,p 0x6593149325a0e29062678c41862083102),(689,p 0x6593149264a0e21061e68841842082102),(345,p 0xcaa529225081a2108),(1035,p 0x3252942108162108)] ?_
  decide +kernel

theorem step22307 : Forces 13 101 9 [1,2,0,8,0,7,6,0,4,0,0,5] [] Required := by
  refine priced 40 [(1,p 0x659314932620e31062a49483c718838c2),(4,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22308 : Forces 13 101 9 [1,2,0,0,8,7,6,0,4,0,0,5] [] Required := by
  refine priced 41 [(2,p 0x6593149325a0e290612828f3c618830c2),(2,p 0x32c98a495250710830d24418820c2),(1,p 0x65729491084091c318818c2)] ?_
  decide +kernel

theorem step22309 : Forces 13 101 9 [1,2,0,0,0,7,6,8,4,0,0,5] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step22310 : Forces 13 101 9 [1,2,0,0,0,7,6,0,4,8,0,5] [] Required := by
  refine priced 10004 [(167,p 0x64c5a862d264c41c5a0c5513c718838c2),(1000,p 0x64c5a862d254941c420c3cd24418820c2),(166,p 0x64c5a862d24c941c420c3cd24418820c2),(167,p 0x64c5a842103c91c318818c2),(500,p 0xb5ac294a)] ?_
  decide +kernel

theorem step22311 : Forces 13 101 9 [1,2,0,0,0,7,6,0,4,0,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step10457 : Forces 13 101 8 [1,2,0,0,0,7,6,0,4,0,0,5] [] Required := by
  refine splitGap ?_ step22305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22306⟩, step22307⟩, step22308⟩, True.intro⟩, True.intro⟩, step22309⟩, True.intro⟩, step22310⟩, step22311⟩, True.intro⟩
  decide +kernel

theorem step10458 : Forces 13 101 8 [1,2,0,0,0,0,6,7,4,0,0,5] [] Required := by
  refine priced 10001 [(286,p 0xcb26292314816a3954cf2c518828c2),(571,p 0x659314918a41344f2c518828c2),(286,p 0x659294914a4133cb24418820c2)] ?_
  decide +kernel

theorem step10459 : Forces 13 101 8 [1,2,0,0,0,0,6,0,4,7,0,5] [] Required := by
  refine priced 10000 [(115,p 0xc98b50c5a4b94839344f2c518828c2),(230,p 0xc98b50c5a4a94839344f2c518828c2),(115,p 0xc98b50c5a4a9483913cd2c518828c2),(115,p 0xc98b50c5a4a9483913cd24418820c2),(345,p 0xc98b50c5a4a9283913cd24418820c2),(344,p 0xc98b50c5a499283913cd24418820c2),(345,p 0xc98b50c5a4992838f3cb1c318818c2),(230,p 0xb5ac294a)] ?_
  decide +kernel

theorem step22312 : Forces 13 101 9 [1,2,0,0,0,0,6,0,4,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22313 : Forces 13 101 9 [1,2,8,0,0,0,6,0,4,0,7,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79e58841842082102),(1666,p 0x84206962108),(1667,p 0x21081a294a)] ?_
  decide +kernel

theorem step22314 : Forces 13 101 9 [1,2,0,8,0,0,6,0,4,0,7,5] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step50243 : Forces 13 101 10 [1,2,0,0,8,0,6,0,4,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50244 : Forces 13 101 10 [1,2,9,0,8,0,6,0,4,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50245 : Forces 13 101 10 [1,2,0,9,8,0,6,0,4,0,7,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100895 : Forces 13 101 11 [1,2,0,0,8,9,6,0,4,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100896 : Forces 13 101 11 [1,2,10,0,8,9,6,0,4,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100897 : Forces 13 101 11 [1,2,0,10,8,9,6,0,4,0,7,5] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step100898 : Forces 13 101 11 [1,2,0,0,8,9,6,10,4,0,7,5] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100899 : Forces 13 101 11 [1,2,0,0,8,9,6,0,4,10,7,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step50246 : Forces 13 101 10 [1,2,0,0,8,9,6,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step100895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100896⟩, step100897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100898⟩, True.intro⟩, step100899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50247 : Forces 13 101 10 [1,2,0,0,8,0,6,9,4,0,7,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step50248 : Forces 13 101 10 [1,2,0,0,8,0,6,0,4,9,7,5] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22315 : Forces 13 101 9 [1,2,0,0,8,0,6,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step50243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50244⟩, step50245⟩, True.intro⟩, step50246⟩, True.intro⟩, step50247⟩, True.intro⟩, step50248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50249 : Forces 13 101 10 [1,2,0,0,0,8,6,0,4,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step50250 : Forces 13 101 10 [1,2,9,0,0,8,6,0,4,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50251 : Forces 13 101 10 [1,2,0,9,0,8,6,0,4,0,7,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100900 : Forces 13 101 11 [1,2,0,0,9,8,6,0,4,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100901 : Forces 13 101 11 [1,2,10,0,9,8,6,0,4,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100902 : Forces 13 101 11 [1,2,0,10,9,8,6,0,4,0,7,5] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step100903 : Forces 13 101 11 [1,2,0,0,9,8,6,10,4,0,7,5] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step100904 : Forces 13 101 11 [1,2,0,0,9,8,6,0,4,10,7,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step50252 : Forces 13 101 10 [1,2,0,0,9,8,6,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step100900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100901⟩, step100902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100903⟩, True.intro⟩, step100904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50253 : Forces 13 101 10 [1,2,0,0,0,8,6,9,4,0,7,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50254 : Forces 13 101 10 [1,2,0,0,0,8,6,0,4,9,7,5] [] Required := by
  refine priced 10002 [(476,p 0x54941c420c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(476,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step22316 : Forces 13 101 9 [1,2,0,0,0,8,6,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step50249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50250⟩, step50251⟩, step50252⟩, True.intro⟩, True.intro⟩, step50253⟩, True.intro⟩, step50254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22317 : Forces 13 101 9 [1,2,0,0,0,0,6,8,4,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step22318 : Forces 13 101 9 [1,2,0,0,0,0,6,0,4,8,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step10460 : Forces 13 101 8 [1,2,0,0,0,0,6,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step22312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22313⟩, step22314⟩, step22315⟩, step22316⟩, True.intro⟩, step22317⟩, True.intro⟩, step22318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4181 : Forces 13 101 7 [1,2,0,0,0,0,6,0,4,0,0,5] [] Required := by
  refine splitGap ?_ step10453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10454⟩, step10455⟩, step10456⟩, step10457⟩, True.intro⟩, step10458⟩, True.intro⟩, step10459⟩, step10460⟩, True.intro⟩
  decide +kernel

theorem step4182 : Forces 13 101 7 [1,2,0,0,0,0,0,6,4,0,0,5] [] Required := by
  refine priced 51 [(1,p 0x1964c52462905d54cf34618830c2),(1,p 0x1964c524629055344f2c518828c2),(2,p 0x1964c524629055344d2c518828c2),(1,p 0x1964c52462904d344d2c518828c2),(1,p 0xc5ac88c63091c318818c2)] ?_
  decide +kernel

theorem step4183 : Forces 13 101 7 [1,2,0,0,0,0,0,0,4,6,0,5] [] Required := by
  refine priced 10003 [(256,p 0x19316a18b4995d54cf34618830c2),(129,p 0x19316a18b4995d54cf2c518828c2),(769,p 0x19316a18b4954cf3cd24418820c2),(384,p 0x19316a16b4933cf34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
