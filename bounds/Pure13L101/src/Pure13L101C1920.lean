import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46305 : Forces 13 101 9 [3,1,0,0,0,5,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step46306 : Forces 13 101 9 [3,1,8,0,0,5,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step95009 : Forces 13 101 10 [3,1,0,8,0,5,7,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95010 : Forces 13 101 10 [3,1,9,8,0,5,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95011 : Forces 13 101 10 [3,1,0,8,9,5,7,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step95012 : Forces 13 101 10 [3,1,0,8,0,5,7,6,9,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step95013 : Forces 13 101 10 [3,1,0,8,0,5,7,6,0,9,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d45ca4a04a4e252622394824418820c2),(834,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step159362 : Forces 13 101 11 [3,1,0,8,0,5,7,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step159363 : Forces 13 101 11 [3,1,10,8,0,5,7,6,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159364 : Forces 13 101 11 [3,1,0,8,10,5,7,6,0,0,9,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step159365 : Forces 13 101 11 [3,1,0,8,0,5,7,6,10,0,9,2] [] Required := by
  refine priced 9999 [(741,p 0x326292294822394824418820c2),(370,p 0x326292294822314824418820c2),(370,p 0x192d491e314824418820c2),(371,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step430099 : Forces 13 101 15 [3,1,0,8,0,5,7,6,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430100 : Forces 13 101 15 [3,1,14,8,0,5,7,6,0,10,9,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step430101 : Forces 13 101 15 [3,1,0,8,14,5,7,6,0,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step430102 : Forces 13 101 15 [3,1,0,8,0,5,7,6,14,10,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step398609 : Forces 13 101 14 [3,1,0,8,0,5,7,6,0,10,9,2] [] Required := by
  refine splitGap ?_ step430099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430100⟩, True.intro⟩, step430101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339222 : Forces 13 101 13 [3,1,0,8,0,5,7,6,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step398609
  decide +kernel

theorem step243325 : Forces 13 101 12 [3,1,0,8,0,5,7,6,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step339222
  decide +kernel

theorem step159366 : Forces 13 101 11 [3,1,0,8,0,5,7,6,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step243325
  decide +kernel

theorem step95014 : Forces 13 101 10 [3,1,0,8,0,5,7,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step159362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159363⟩, True.intro⟩, step159364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159365⟩, step159366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46307 : Forces 13 101 9 [3,1,0,8,0,5,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step95009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95010⟩, True.intro⟩, step95011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95012⟩, step95013⟩, step95014⟩, True.intro⟩
  decide +kernel

theorem step46308 : Forces 13 101 9 [3,1,0,0,8,5,7,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step46309 : Forces 13 101 9 [3,1,0,0,0,5,7,6,8,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step95015 : Forces 13 101 10 [3,1,0,0,0,5,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95016 : Forces 13 101 10 [3,1,9,0,0,5,7,6,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step159367 : Forces 13 101 11 [3,1,0,9,0,5,7,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159368 : Forces 13 101 11 [3,1,10,9,0,5,7,6,0,8,0,2] [] Required := by
  refine priced 10002 [(57,p 0x19316a326250312718931524a41051882884142),(852,p 0x3262d454a4a0524e25261e3148),(1477,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step159369 : Forces 13 101 11 [3,1,0,9,10,5,7,6,0,8,0,2] [] Required := by
  refine priced 9999 [(86,p 0x19316a326250312718930c4944a4844818840c2),(29,p 0x19316a32625031271893094944a4844818840c2),(86,p 0xc98b519312818938c4984a4a3c718838c2),(891,p 0x3262d46494a04a4e24418820c2),(431,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step159370 : Forces 13 101 11 [3,1,0,9,0,5,7,6,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step159371 : Forces 13 101 11 [3,1,0,9,0,5,7,6,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95017 : Forces 13 101 10 [3,1,0,9,0,5,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step159367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159368⟩, True.intro⟩, step159369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159370⟩, True.intro⟩, step159371⟩, True.intro⟩
  decide +kernel

theorem step95018 : Forces 13 101 10 [3,1,0,0,9,5,7,6,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95019 : Forces 13 101 10 [3,1,0,0,0,5,7,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step159372 : Forces 13 101 11 [3,1,0,0,0,5,7,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step159373 : Forces 13 101 11 [3,1,10,0,0,5,7,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step430103 : Forces 13 101 15 [3,1,0,10,0,5,7,6,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430104 : Forces 13 101 15 [3,1,14,10,0,5,7,6,0,8,9,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step430105 : Forces 13 101 15 [3,1,0,10,14,5,7,6,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step430106 : Forces 13 101 15 [3,1,0,10,0,5,7,6,14,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398610 : Forces 13 101 14 [3,1,0,10,0,5,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step430103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430104⟩, True.intro⟩, step430105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339223 : Forces 13 101 13 [3,1,0,10,0,5,7,6,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step398610
  decide +kernel

theorem step243326 : Forces 13 101 12 [3,1,0,10,0,5,7,6,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step339223
  decide +kernel

theorem step159374 : Forces 13 101 11 [3,1,0,10,0,5,7,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step243326
  decide +kernel

theorem step159375 : Forces 13 101 11 [3,1,0,0,10,5,7,6,0,8,9,2] [] Required := by
  refine priced 9999 [(256,p 0x326250292714930f24418820c2),(1282,p 0xa92940b1c318818c2),(1539,p 0x1494891c318818c2),(4102,p 0x2108)] ?_
  decide +kernel

theorem step159376 : Forces 13 101 11 [3,1,0,0,0,5,7,6,10,8,9,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step95020 : Forces 13 101 10 [3,1,0,0,0,5,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step159372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159373⟩, step159374⟩, step159375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46310 : Forces 13 101 9 [3,1,0,0,0,5,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step95015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95016⟩, step95017⟩, step95018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95019⟩, True.intro⟩, step95020⟩, True.intro⟩
  decide +kernel

theorem step95021 : Forces 13 101 10 [3,1,0,0,0,5,7,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step95022 : Forces 13 101 10 [3,1,9,0,0,5,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step243327 : Forces 13 101 12 [3,1,0,9,0,5,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243328 : Forces 13 101 12 [3,1,11,9,0,5,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step243329 : Forces 13 101 12 [3,1,0,9,11,5,7,6,0,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x659312818938a4984a4a3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step243330 : Forces 13 101 12 [3,1,0,9,0,5,7,6,11,0,8,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x32629229481e394824418820c2),(556,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step430107 : Forces 13 101 15 [3,1,0,9,0,5,7,6,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430108 : Forces 13 101 15 [3,1,14,9,0,5,7,6,0,11,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step430109 : Forces 13 101 15 [3,1,0,9,14,5,7,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step430110 : Forces 13 101 15 [3,1,0,9,0,5,7,6,14,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step398611 : Forces 13 101 14 [3,1,0,9,0,5,7,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step430107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430108⟩, True.intro⟩, step430109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339224 : Forces 13 101 13 [3,1,0,9,0,5,7,6,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step398611
  decide +kernel

theorem step243331 : Forces 13 101 12 [3,1,0,9,0,5,7,6,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step339224
  decide +kernel

theorem step159377 : Forces 13 101 11 [3,1,0,9,0,5,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step243327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243328⟩, True.intro⟩, step243329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243330⟩, step243331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95023 : Forces 13 101 10 [3,1,0,9,0,5,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159377
  decide +kernel

theorem step95024 : Forces 13 101 10 [3,1,0,0,9,5,7,6,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x655252812938d1c318818c2),(1666,p 0x2e992940d1c318818c2)] ?_
  decide +kernel

theorem step95025 : Forces 13 101 10 [3,1,0,0,0,5,7,6,9,0,8,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524529044f24418820c2),(715,p 0x3262923cd24418820c2),(714,p 0x294a1a48e18c4)] ?_
  decide +kernel

theorem step95026 : Forces 13 101 10 [3,1,0,0,0,5,7,6,0,9,8,2] [] Required := by
  refine priced 10004 [(556,p 0xc96940a49c4a4c44f24418820c2),(2222,p 0x264a503491c318818c2),(1666,p 0x162108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step46311 : Forces 13 101 9 [3,1,0,0,0,5,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step95021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95022⟩, step95023⟩, step95024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95025⟩, step95026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20319 : Forces 13 101 8 [3,1,0,0,0,5,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step46305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46306⟩, step46307⟩, step46308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46309⟩, step46310⟩, step46311⟩, True.intro⟩
  decide +kernel

theorem step46312 : Forces 13 101 9 [3,1,0,0,0,5,0,6,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46313 : Forces 13 101 9 [3,1,8,0,0,5,0,6,7,0,0,2] [] Required := by
  refine priced 10003 [(492,p 0x659314918a41528e62668c41862083102),(164,p 0x659314916a41324e61e68841842082102),(82,p 0x659314914a41324e61e58841842082102),(82,p 0x659294914a41324e61e58841842082102),(82,p 0x659294914a41320e61a58841842082102),(1885,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step46314 : Forces 13 101 9 [3,1,0,8,0,5,0,6,7,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step46315 : Forces 13 101 9 [3,1,0,0,8,5,0,6,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step46316 : Forces 13 101 9 [3,1,0,0,0,5,8,6,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step46317 : Forces 13 101 9 [3,1,0,0,0,5,0,6,7,8,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95027 : Forces 13 101 10 [3,1,0,0,0,5,0,6,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95028 : Forces 13 101 10 [3,1,9,0,0,5,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step243332 : Forces 13 101 12 [3,1,0,9,0,5,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step430111 : Forces 13 101 15 [3,1,11,9,0,5,0,6,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step430112 : Forces 13 101 15 [3,1,11,9,14,5,0,6,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step430113 : Forces 13 101 15 [3,1,11,9,0,5,14,6,7,0,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step430114 : Forces 13 101 15 [3,1,11,9,0,5,0,6,7,14,8,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step398612 : Forces 13 101 14 [3,1,11,9,0,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step430111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430112⟩, True.intro⟩, step430113⟩, True.intro⟩, True.intro⟩, step430114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339225 : Forces 13 101 13 [3,1,11,9,0,5,0,6,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step398612
  decide +kernel

theorem step243333 : Forces 13 101 12 [3,1,11,9,0,5,0,6,7,0,8,2] [] Required := by
  refine advance 1 3 ?_ step339225
  decide +kernel

theorem step243334 : Forces 13 101 12 [3,1,0,9,11,5,0,6,7,0,8,2] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520a94730939441c834618830c2),(257,p 0xc98a48c520a92730839439c834618828c2),(513,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step243335 : Forces 13 101 12 [3,1,0,9,0,5,11,6,7,0,8,2] [] Required := by
  refine priced 9996 [(79,p 0xc98a48c520628e314626494834618830c2),(238,p 0xc98a48c520528e294626414834618830c2),(1032,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step243336 : Forces 13 101 12 [3,1,0,9,0,5,0,6,7,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159378 : Forces 13 101 11 [3,1,0,9,0,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step243332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243333⟩, True.intro⟩, step243334⟩, True.intro⟩, step243335⟩, True.intro⟩, True.intro⟩, step243336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95029 : Forces 13 101 10 [3,1,0,9,0,5,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159378
  decide +kernel

theorem step243337 : Forces 13 101 12 [3,1,0,0,9,5,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243338 : Forces 13 101 12 [3,1,11,0,9,5,0,6,7,0,8,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step243339 : Forces 13 101 12 [3,1,0,11,9,5,0,6,7,0,8,2] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520a94730939441c834618830c2),(257,p 0xc98a48c520a92730839439c834618828c2),(513,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step243340 : Forces 13 101 12 [3,1,0,0,9,5,11,6,7,0,8,2] [] Required := by
  refine priced 9998 [(238,p 0x326292314814a38f34618828c2),(714,p 0x326292314814a38f2c518828c2),(477,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step243341 : Forces 13 101 12 [3,1,0,0,9,5,0,6,7,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step159379 : Forces 13 101 11 [3,1,0,0,9,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step243337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243338⟩, step243339⟩, True.intro⟩, True.intro⟩, step243340⟩, True.intro⟩, True.intro⟩, step243341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95030 : Forces 13 101 10 [3,1,0,0,9,5,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159379
  decide +kernel

theorem step95031 : Forces 13 101 10 [3,1,0,0,0,5,9,6,7,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95032 : Forces 13 101 10 [3,1,0,0,0,5,0,6,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46318 : Forces 13 101 9 [3,1,0,0,0,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step95027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95028⟩, step95029⟩, step95030⟩, True.intro⟩, step95031⟩, True.intro⟩, True.intro⟩, step95032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20320 : Forces 13 101 8 [3,1,0,0,0,5,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step46312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46313⟩, step46314⟩, step46315⟩, True.intro⟩, step46316⟩, True.intro⟩, True.intro⟩, step46317⟩, step46318⟩, True.intro⟩
  decide +kernel

theorem step46319 : Forces 13 101 9 [3,1,0,0,0,5,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step159380 : Forces 13 101 11 [3,1,8,0,0,5,0,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step159381 : Forces 13 101 11 [3,1,8,10,0,5,0,6,0,7,0,2] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step243342 : Forces 13 101 12 [3,1,8,0,10,5,0,6,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step243343 : Forces 13 101 12 [3,1,8,11,10,5,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step243344 : Forces 13 101 12 [3,1,8,0,10,5,11,6,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a326250292714930949478c41862083102),(893,p 0x3262d45494a058841842082102),(893,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step243345 : Forces 13 101 12 [3,1,8,0,10,5,0,6,11,7,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step430115 : Forces 13 101 15 [3,1,8,0,10,5,0,6,0,7,11,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step430116 : Forces 13 101 15 [3,1,8,14,10,5,0,6,0,7,11,2] [] Required := by
  refine priced 4 [(1,p 0x1525282241cc)] ?_
  decide +kernel

theorem step430117 : Forces 13 101 15 [3,1,8,0,10,5,14,6,0,7,11,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step430118 : Forces 13 101 15 [3,1,8,0,10,5,0,6,14,7,11,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step398613 : Forces 13 101 14 [3,1,8,0,10,5,0,6,0,7,11,2] [] Required := by
  refine splitGap ?_ step430115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430116⟩, True.intro⟩, True.intro⟩, step430117⟩, True.intro⟩, step430118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339226 : Forces 13 101 13 [3,1,8,0,10,5,0,6,0,7,11,2] [] Required := by
  refine advance 10 12 ?_ step398613
  decide +kernel

theorem step243346 : Forces 13 101 12 [3,1,8,0,10,5,0,6,0,7,11,2] [] Required := by
  refine advance 0 3 ?_ step339226
  decide +kernel

theorem step159382 : Forces 13 101 11 [3,1,8,0,10,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step243342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step243343⟩, True.intro⟩, True.intro⟩, step243344⟩, True.intro⟩, step243345⟩, True.intro⟩, step243346⟩, True.intro⟩
  decide +kernel

theorem step159383 : Forces 13 101 11 [3,1,8,0,0,5,10,6,0,7,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0x64c5a8a92940f24420c2104)] ?_
  decide +kernel

theorem step159384 : Forces 13 101 11 [3,1,8,0,0,5,0,6,10,7,0,2] [] Required := by
  refine priced 10000 [(208,p 0x3262d4316918b41528e62678c41862083102),(417,p 0x3262d4316918b41524e62268c41862082902),(208,p 0x64c5a888e730d24420c2104),(1042,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step159385 : Forces 13 101 11 [3,1,8,0,0,5,0,6,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step95033 : Forces 13 101 10 [3,1,8,0,0,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step159380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159381⟩, step159382⟩, True.intro⟩, step159383⟩, True.intro⟩, step159384⟩, True.intro⟩, step159385⟩, True.intro⟩
  decide +kernel

theorem step46320 : Forces 13 101 9 [3,1,8,0,0,5,0,6,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step95033
  decide +kernel

theorem step95034 : Forces 13 101 10 [3,1,0,8,0,5,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95035 : Forces 13 101 10 [3,1,9,8,0,5,0,6,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step95036 : Forces 13 101 10 [3,1,0,8,9,5,0,6,0,7,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step159386 : Forces 13 101 11 [3,1,0,8,0,5,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159387 : Forces 13 101 11 [3,1,10,8,0,5,9,6,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step159388 : Forces 13 101 11 [3,1,0,8,10,5,9,6,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159389 : Forces 13 101 11 [3,1,0,8,0,5,9,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step243347 : Forces 13 101 12 [3,1,0,8,0,5,9,6,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step243348 : Forces 13 101 12 [3,1,11,8,0,5,9,6,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step243349 : Forces 13 101 12 [3,1,0,8,11,5,9,6,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step243350 : Forces 13 101 12 [3,1,0,8,0,5,9,6,11,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159390 : Forces 13 101 11 [3,1,0,8,0,5,9,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step243347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243348⟩, True.intro⟩, step243349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95037 : Forces 13 101 10 [3,1,0,8,0,5,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step159386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159387⟩, True.intro⟩, step159388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159389⟩, True.intro⟩, step159390⟩, True.intro⟩
  decide +kernel

theorem step95038 : Forces 13 101 10 [3,1,0,8,0,5,0,6,9,7,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step159391 : Forces 13 101 11 [3,1,0,8,0,5,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159392 : Forces 13 101 11 [3,1,10,8,0,5,0,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159393 : Forces 13 101 11 [3,1,0,8,10,5,0,6,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step159394 : Forces 13 101 11 [3,1,0,8,0,5,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step159395 : Forces 13 101 11 [3,1,0,8,0,5,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step95039 : Forces 13 101 10 [3,1,0,8,0,5,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step159391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159392⟩, True.intro⟩, step159393⟩, True.intro⟩, step159394⟩, True.intro⟩, step159395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46321 : Forces 13 101 9 [3,1,0,8,0,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step95034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95035⟩, True.intro⟩, step95036⟩, True.intro⟩, step95037⟩, True.intro⟩, step95038⟩, True.intro⟩, step95039⟩, True.intro⟩
  decide +kernel

theorem step95040 : Forces 13 101 10 [3,1,0,0,8,5,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step95041 : Forces 13 101 10 [3,1,9,0,8,5,0,6,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step95042 : Forces 13 101 10 [3,1,0,9,8,5,0,6,0,7,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step95043 : Forces 13 101 10 [3,1,0,0,8,5,9,6,0,7,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95044 : Forces 13 101 10 [3,1,0,0,8,5,0,6,9,7,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step159396 : Forces 13 101 11 [3,1,0,0,8,5,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step159397 : Forces 13 101 11 [3,1,10,0,8,5,0,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159398 : Forces 13 101 11 [3,1,0,10,8,5,0,6,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step159399 : Forces 13 101 11 [3,1,0,0,8,5,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step159400 : Forces 13 101 11 [3,1,0,0,8,5,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step95045 : Forces 13 101 10 [3,1,0,0,8,5,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step159396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159397⟩, step159398⟩, True.intro⟩, True.intro⟩, step159399⟩, True.intro⟩, step159400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46322 : Forces 13 101 9 [3,1,0,0,8,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step95040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95041⟩, step95042⟩, True.intro⟩, True.intro⟩, step95043⟩, True.intro⟩, step95044⟩, True.intro⟩, step95045⟩, True.intro⟩
  decide +kernel

theorem step95046 : Forces 13 101 10 [3,1,0,0,0,5,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95047 : Forces 13 101 10 [3,1,9,0,0,5,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step159401 : Forces 13 101 11 [3,1,0,9,0,5,8,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159402 : Forces 13 101 11 [3,1,10,9,0,5,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step159403 : Forces 13 101 11 [3,1,0,9,10,5,8,6,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step159404 : Forces 13 101 11 [3,1,0,9,0,5,8,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159405 : Forces 13 101 11 [3,1,0,9,0,5,8,6,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step95048 : Forces 13 101 10 [3,1,0,9,0,5,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step159401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159402⟩, True.intro⟩, step159403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159404⟩, True.intro⟩, step159405⟩, True.intro⟩
  decide +kernel

theorem step95049 : Forces 13 101 10 [3,1,0,0,9,5,8,6,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step95050 : Forces 13 101 10 [3,1,0,0,0,5,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step159406 : Forces 13 101 11 [3,1,0,0,0,5,8,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step159407 : Forces 13 101 11 [3,1,10,0,0,5,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step339227 : Forces 13 101 13 [3,1,0,10,0,5,8,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339228 : Forces 13 101 13 [3,1,12,10,0,5,8,6,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step443588 : Forces 13 101 16 [3,1,0,10,12,5,8,6,0,7,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443589 : Forces 13 101 16 [3,1,15,10,12,5,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step443590 : Forces 13 101 16 [3,1,0,10,12,5,8,6,15,7,9,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step430119 : Forces 13 101 15 [3,1,0,10,12,5,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step443588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398614 : Forces 13 101 14 [3,1,0,10,12,5,8,6,0,7,9,2] [] Required := by
  refine advance 6 8 ?_ step430119
  decide +kernel

theorem step339229 : Forces 13 101 13 [3,1,0,10,12,5,8,6,0,7,9,2] [] Required := by
  refine advance 5 7 ?_ step398614
  decide +kernel

theorem step339230 : Forces 13 101 13 [3,1,0,10,0,5,8,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step243351 : Forces 13 101 12 [3,1,0,10,0,5,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step339227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339228⟩, True.intro⟩, step339229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159408 : Forces 13 101 11 [3,1,0,10,0,5,8,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step243351
  decide +kernel

theorem step159409 : Forces 13 101 11 [3,1,0,0,10,5,8,6,0,7,9,2] [] Required := by
  refine priced 9999 [(256,p 0x326250292714930f24418820c2),(1282,p 0xa92940b1c318818c2),(1539,p 0x1494891c318818c2),(4102,p 0x2108)] ?_
  decide +kernel

theorem step159410 : Forces 13 101 11 [3,1,0,0,0,5,8,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step95051 : Forces 13 101 10 [3,1,0,0,0,5,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step159406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159407⟩, step159408⟩, step159409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46323 : Forces 13 101 9 [3,1,0,0,0,5,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step95046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95047⟩, step95048⟩, step95049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95050⟩, True.intro⟩, step95051⟩, True.intro⟩
  decide +kernel

theorem step46324 : Forces 13 101 9 [3,1,0,0,0,5,0,6,8,7,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95052 : Forces 13 101 10 [3,1,0,0,0,5,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95053 : Forces 13 101 10 [3,1,9,0,0,5,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step243352 : Forces 13 101 12 [3,1,0,9,0,5,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243353 : Forces 13 101 12 [3,1,11,9,0,5,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step339231 : Forces 13 101 13 [3,1,0,9,11,5,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339232 : Forces 13 101 13 [3,1,12,9,11,5,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339233 : Forces 13 101 13 [3,1,0,9,11,5,12,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step339234 : Forces 13 101 13 [3,1,0,9,11,5,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step243354 : Forces 13 101 12 [3,1,0,9,11,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step339231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339233⟩, True.intro⟩, step339234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243355 : Forces 13 101 12 [3,1,0,9,0,5,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step243356 : Forces 13 101 12 [3,1,0,9,0,5,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step159411 : Forces 13 101 11 [3,1,0,9,0,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step243352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243353⟩, True.intro⟩, step243354⟩, True.intro⟩, step243355⟩, True.intro⟩, step243356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95054 : Forces 13 101 10 [3,1,0,9,0,5,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159411
  decide +kernel

theorem step243357 : Forces 13 101 12 [3,1,0,0,9,5,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step243358 : Forces 13 101 12 [3,1,11,0,9,5,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step339235 : Forces 13 101 13 [3,1,0,11,9,5,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339236 : Forces 13 101 13 [3,1,12,11,9,5,0,6,0,7,8,2] [] Required := by
  refine priced 9999 [(1111,p 0x3262504c839841ca),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step339237 : Forces 13 101 13 [3,1,0,11,9,5,12,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step339238 : Forces 13 101 13 [3,1,0,11,9,5,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step243359 : Forces 13 101 12 [3,1,0,11,9,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step339235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339237⟩, True.intro⟩, step339238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243360 : Forces 13 101 12 [3,1,0,0,9,5,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step243361 : Forces 13 101 12 [3,1,0,0,9,5,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step159412 : Forces 13 101 11 [3,1,0,0,9,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step243357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243358⟩, step243359⟩, True.intro⟩, True.intro⟩, step243360⟩, True.intro⟩, step243361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95055 : Forces 13 101 10 [3,1,0,0,9,5,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159412
  decide +kernel

theorem step95056 : Forces 13 101 10 [3,1,0,0,0,5,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step95057 : Forces 13 101 10 [3,1,0,0,0,5,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step46325 : Forces 13 101 9 [3,1,0,0,0,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step95052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95053⟩, step95054⟩, step95055⟩, True.intro⟩, step95056⟩, True.intro⟩, step95057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20321 : Forces 13 101 8 [3,1,0,0,0,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step46319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46320⟩, step46321⟩, step46322⟩, True.intro⟩, step46323⟩, True.intro⟩, step46324⟩, True.intro⟩, step46325⟩, True.intro⟩
  decide +kernel

end Pure13L101
