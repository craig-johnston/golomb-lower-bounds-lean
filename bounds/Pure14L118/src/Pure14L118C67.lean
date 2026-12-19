import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12948 : Forces 14 118 10 [1,3,0,0,0,0,8,6,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step12949 : Forces 14 118 10 [1,3,9,0,0,0,8,6,0,0,0,2,5] [] Required := by
  refine priced 9998 [(476,p 0xdb6a94940a49c9a268a41852082902),(714,p 0xdb6a94940949c89e68841842082102),(239,p 0x6554c94a07962108),(1190,p 0x6554c94a06962108),(238,p 0x1525291a294a)] ?_
  decide +kernel

theorem step24295 : Forces 14 118 11 [1,3,0,9,0,0,8,6,0,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step24296 : Forces 14 118 11 [1,3,10,9,0,0,8,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step24297 : Forces 14 118 11 [1,3,0,9,10,0,8,6,0,0,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x6db64a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step24298 : Forces 14 118 11 [1,3,0,9,0,10,8,6,0,0,0,2,5] [] Required := by
  refine priced 10000 [(174,p 0x6db6cd4a05a4e292626494834618830c2),(87,p 0x6db54a4a04a4e25262239482c418820c2),(435,p 0x6db54a4a04a4e252622314824418820c2),(347,p 0x36daa525025271e314824418820c2),(435,p 0x36caa525025271e314824418820c2)] ?_
  decide +kernel

theorem step24299 : Forces 14 118 11 [1,3,0,9,0,0,8,6,10,0,0,2,5] [] Required := by
  refine priced 80 [(2,p 0x6db354918a40a51c9a6414834518828c2),(3,p 0x6db354918a40a51c9a241482c518828c2),(2,p 0x36c94a48a52089e314824418820c2),(3,p 0x1b5ca52489a294824418820c2),(1,p 0x6ca52879629481c318818c2)] ?_
  decide +kernel

theorem step24300 : Forces 14 118 11 [1,3,0,9,0,0,8,6,0,10,0,2,5] [] Required := by
  refine priced 10002 [(57,p 0x6cd5a8d9a940b49caa6414834518828c2),(85,p 0x6cd5a8d9a940b49c9a239482c518828c2),(425,p 0x6cd5a8b96940a49c9a239482c518828c2),(85,p 0x6cd5a8b96940a49c8a231482c518828c2),(679,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step24301 : Forces 14 118 11 [1,3,0,9,0,0,8,6,0,0,10,2,5] [] Required := by
  refine priced 9999 [(392,p 0x36d98940a49c9a241482c518828c2),(784,p 0x36a94940949c89e314824418820c2),(589,p 0x154c94a079629481c318818c2),(196,p 0x25291a294a)] ?_
  decide +kernel

theorem step12950 : Forces 14 118 10 [1,3,0,9,0,0,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step24295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24296⟩, True.intro⟩, step24297⟩, step24298⟩, True.intro⟩, True.intro⟩, step24299⟩, step24300⟩, step24301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24302 : Forces 14 118 11 [1,3,0,0,9,0,8,6,0,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step24303 : Forces 14 118 11 [1,3,10,0,9,0,8,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step24304 : Forces 14 118 11 [1,3,0,10,9,0,8,6,0,0,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x6db64a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step24305 : Forces 14 118 11 [1,3,0,0,9,10,8,6,0,0,0,2,5] [] Required := by
  refine priced 9996 [(444,p 0x6db6cc4a0524e292612929134618830c2),(519,p 0x1b6d5292812938d24418820c2),(148,p 0xdb6a92940b1c318818c2),(370,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step24306 : Forces 14 118 11 [1,3,0,0,9,0,8,6,10,0,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0x6db354916a40a51c992628f2c518828c2),(318,p 0x6db354914a40a51c990628f2c518828c2),(317,p 0x6db314914a40a51c990628d2c518828c2),(318,p 0x6ca52878c628b1c318818c2),(159,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step24307 : Forces 14 118 11 [1,3,0,0,9,0,8,6,0,10,0,2,5] [] Required := by
  refine priced 9999 [(222,p 0x6cd5a8d98940a49c990628f2c518828c2),(445,p 0x6cd5a8c94940a49c990628d2c518828c2),(444,p 0x6cd5a8a94940949c890628d24418820c2),(222,p 0x6cd5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step45080 : Forces 14 118 12 [1,3,0,0,9,0,8,6,0,0,10,2,5] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step45081 : Forces 14 118 12 [1,3,11,0,9,0,8,6,0,0,10,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step131240 : Forces 14 118 14 [1,3,0,11,9,0,8,6,0,0,10,2,5] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step131241 : Forces 14 118 14 [1,3,13,11,9,0,8,6,0,0,10,2,5] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step131242 : Forces 14 118 14 [1,3,0,11,9,13,8,6,0,0,10,2,5] [] Required := by
  refine priced 5002 [(278,p 0x36d98940a49c4a4c2c518828c2),(833,p 0xba64a501c318818c2)] ?_
  decide +kernel

theorem step131243 : Forces 14 118 14 [1,3,0,11,9,0,8,6,13,0,10,2,5] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48b520528e4c831439882c518828c2),(1539,p 0x529418c60e18c4),(1538,p 0x318c)] ?_
  decide +kernel

theorem step131244 : Forces 14 118 14 [1,3,0,11,9,0,8,6,0,13,10,2,5] [] Required := by
  refine priced 9999 [(482,p 0x6cc4a0524e4c831441882c518828c2),(602,p 0x54a4a04a4e44831431882c418820c2),(241,p 0x2a5250252722318a24418820c2)] ?_
  decide +kernel

theorem step83651 : Forces 14 118 13 [1,3,0,11,9,0,8,6,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step131240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131241⟩, True.intro⟩, True.intro⟩, step131242⟩, True.intro⟩, True.intro⟩, step131243⟩, step131244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45082 : Forces 14 118 12 [1,3,0,11,9,0,8,6,0,0,10,2,5] [] Required := by
  refine advance 10 12 ?_ step83651
  decide +kernel

theorem step45083 : Forces 14 118 12 [1,3,0,0,9,11,8,6,0,0,10,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x6d5292812938d24418820c2),(1428,p 0x55325281218c6)] ?_
  decide +kernel

theorem step45084 : Forces 14 118 12 [1,3,0,0,9,0,8,6,11,0,10,2,5] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45085 : Forces 14 118 12 [1,3,0,0,9,0,8,6,0,11,10,2,5] [] Required := by
  refine priced 9999 [(370,p 0xd98940a49c990628f2c518828c2),(556,p 0xc94940949c890628d2c518828c2),(555,p 0x5494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step24308 : Forces 14 118 11 [1,3,0,0,9,0,8,6,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step45080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45081⟩, step45082⟩, True.intro⟩, step45083⟩, True.intro⟩, True.intro⟩, step45084⟩, step45085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12951 : Forces 14 118 10 [1,3,0,0,9,0,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step24302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24303⟩, step24304⟩, True.intro⟩, step24305⟩, True.intro⟩, True.intro⟩, step24306⟩, step24307⟩, step24308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12952 : Forces 14 118 10 [1,3,0,0,0,9,8,6,0,0,0,2,5] [] Required := by
  refine priced 99 [(2,p 0xdb6c94940949c4a4c44f24418820c2),(5,p 0xdb6a94940949c4a4c44d24418820c2),(3,p 0xdb2a94940949c4a4c44d24418820c2),(5,p 0x6d954a4a04a4e3cd24418820c2),(2,p 0x6d95494a04a4e3cd1c318818c2),(1,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step12953 : Forces 14 118 10 [1,3,0,0,0,0,8,6,9,0,0,2,5] [] Required := by
  refine priced 9998 [(513,p 0xdb66a92314814a39344f2c518828c2),(256,p 0xdb66292294814a39344f2c518828c2),(769,p 0x36a94a49134b24318818c2)] ?_
  decide +kernel

theorem step12954 : Forces 14 118 10 [1,3,0,0,0,0,8,6,0,9,0,2,5] [] Required := by
  refine priced 10002 [(357,p 0xd9ab519292814939344f2c518828c2),(357,p 0xd9ab519292814939344d2c418820c2),(357,p 0xd9ab51529281293913cd24418820c2),(358,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step12955 : Forces 14 118 10 [1,3,0,0,0,0,8,6,0,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step6127 : Forces 14 118 9 [1,3,0,0,0,0,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12949⟩, step12950⟩, step12951⟩, step12952⟩, True.intro⟩, True.intro⟩, step12953⟩, step12954⟩, step12955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12956 : Forces 14 118 10 [1,3,0,0,0,0,0,6,8,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step12957 : Forces 14 118 10 [1,3,9,0,0,0,0,6,8,0,0,2,5] [] Required := by
  refine priced 9998 [(294,p 0xdb66a9235482aaa688c41862083102),(294,p 0xdb66a9235482a9a668c41862083102),(294,p 0xdae529229482689a58841842082102),(883,p 0x19294a226962108)] ?_
  decide +kernel

theorem step24309 : Forces 14 118 11 [1,3,0,9,0,0,0,6,8,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step24310 : Forces 14 118 11 [1,3,10,9,0,0,0,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step24311 : Forces 14 118 11 [1,3,0,9,10,0,0,6,8,0,0,2,5] [] Required := by
  refine priced 9997 [(208,p 0x6db35491aa4154c9314418834618830c2),(625,p 0x6db354916a4154c8314398834518828c2),(417,p 0x6ca52889a318a1c318818c2)] ?_
  decide +kernel

theorem step24312 : Forces 14 118 11 [1,3,0,9,0,10,0,6,8,0,0,2,5] [] Required := by
  refine priced 10004 [(417,p 0x6db35491aa41528e626414834618830c2),(833,p 0x6d9294914a41320e61a314824418820c2),(417,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step24313 : Forces 14 118 11 [1,3,0,9,0,0,10,6,8,0,0,2,5] [] Required := by
  refine priced 10002 [(462,p 0x6db354918a40a51c9a6414834518828c2),(174,p 0x6db354918a40a51c9a239482c518828c2),(231,p 0x36c94a48a52089a314824418820c2),(405,p 0x1b5ca52489a294824418820c2),(115,p 0x316b1a294a)] ?_
  decide +kernel

theorem step24314 : Forces 14 118 11 [1,3,0,9,0,0,0,6,8,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a9a2394834518828c2),(1,p 0x1b356a2689e314824418820c2)] ?_
  decide +kernel

theorem step24315 : Forces 14 118 11 [1,3,0,9,0,0,0,6,8,0,10,2,5] [] Required := by
  refine priced 10003 [(741,p 0x366a9231482a9a239482c518828c2),(1111,p 0x294a2269629481c318818c2),(370,p 0x79a294a)] ?_
  decide +kernel

theorem step12958 : Forces 14 118 10 [1,3,0,9,0,0,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step24309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24310⟩, True.intro⟩, step24311⟩, step24312⟩, step24313⟩, True.intro⟩, True.intro⟩, step24314⟩, step24315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12959 : Forces 14 118 10 [1,3,0,0,9,0,0,6,8,0,0,2,5] [] Required := by
  refine priced 10002 [(216,p 0xdb66a9235482a992629134618830c2),(541,p 0xdb66a9231482a992628f34518828c2),(108,p 0x6d529492678c628b24318818c2),(54,p 0x1b294a2278c628b24318818c2),(54,p 0x1b294a2268c628b24318818c2),(54,p 0x1b294a2268c62891c318818c2),(324,p 0x64a52888c63091c318818c2)] ?_
  decide +kernel

theorem step24316 : Forces 14 118 11 [1,3,0,0,0,9,0,6,8,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step24317 : Forces 14 118 11 [1,3,10,0,0,9,0,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step45086 : Forces 14 118 12 [1,3,0,10,0,9,0,6,8,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45087 : Forces 14 118 12 [1,3,11,10,0,9,0,6,8,0,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step45088 : Forces 14 118 12 [1,3,0,10,11,9,0,6,8,0,0,2,5] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step45089 : Forces 14 118 12 [1,3,0,10,0,9,11,6,8,0,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0x1b6cd5246290294726414834618830c2),(1000,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step45090 : Forces 14 118 12 [1,3,0,10,0,9,0,6,8,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83652 : Forces 14 118 13 [1,3,0,10,0,9,0,6,8,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83653 : Forces 14 118 13 [1,3,12,10,0,9,0,6,8,0,11,2,5] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step83654 : Forces 14 118 13 [1,3,0,10,12,9,0,6,8,0,11,2,5] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83655 : Forces 14 118 13 [1,3,0,10,0,9,12,6,8,0,11,2,5] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step83656 : Forces 14 118 13 [1,3,0,10,0,9,0,6,8,12,11,2,5] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45091 : Forces 14 118 12 [1,3,0,10,0,9,0,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step83652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83653⟩, True.intro⟩, step83654⟩, True.intro⟩, step83655⟩, True.intro⟩, True.intro⟩, step83656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24318 : Forces 14 118 11 [1,3,0,10,0,9,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step45086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45087⟩, True.intro⟩, step45088⟩, True.intro⟩, step45089⟩, True.intro⟩, True.intro⟩, step45090⟩, step45091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24319 : Forces 14 118 11 [1,3,0,0,10,9,0,6,8,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step24320 : Forces 14 118 11 [1,3,0,0,0,9,10,6,8,0,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa40b51c528c4d134618830c2),(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b64a52452903cd24418820c2),(1,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step24321 : Forces 14 118 11 [1,3,0,0,0,9,0,6,8,10,0,2,5] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(263,p 0x366ad431692649cc3cd24418820c2),(264,p 0x1b356a2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step24322 : Forces 14 118 11 [1,3,0,0,0,9,0,6,8,0,10,2,5] [] Required := by
  refine priced 9999 [(714,p 0x366a9235482a49cc44f34518828c2),(715,p 0xa52841ce2c91c318818c2),(714,p 0x739c59218c6),(714,p 0x1ce7162108)] ?_
  decide +kernel

theorem step12960 : Forces 14 118 10 [1,3,0,0,0,9,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step24316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24317⟩, step24318⟩, step24319⟩, True.intro⟩, step24320⟩, True.intro⟩, True.intro⟩, step24321⟩, step24322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12961 : Forces 14 118 10 [1,3,0,0,0,0,9,6,8,0,0,2,5] [] Required := by
  refine priced 9998 [(513,p 0xdb66a92314814a39344f2c518828c2),(256,p 0xdb66292294814a39344f2c518828c2),(769,p 0x36a94a49134b24318818c2)] ?_
  decide +kernel

theorem step12962 : Forces 14 118 10 [1,3,0,0,0,0,0,6,8,9,0,2,5] [] Required := by
  refine priced 10005 [(385,p 0xd9ab50d5a462d055544f34518828c2),(192,p 0xd9ab50d5a45ad055344f34518828c2),(385,p 0xd9ab50d5a45ad055344d2c518828c2),(192,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step12963 : Forces 14 118 10 [1,3,0,0,0,0,0,6,8,0,9,2,5] [] Required := by
  refine priced 10003 [(351,p 0x6cd5246a905534cf2c518828c2),(351,p 0x6cd52462905533cd2c518828c2),(1228,p 0x52943cd2c91c318818c2),(2105,p 0x1e6962108)] ?_
  decide +kernel

theorem step6128 : Forces 14 118 9 [1,3,0,0,0,0,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step12956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12957⟩, step12958⟩, step12959⟩, step12960⟩, step12961⟩, True.intro⟩, True.intro⟩, step12962⟩, step12963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12964 : Forces 14 118 10 [1,3,0,0,0,0,0,6,0,8,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step12965 : Forces 14 118 10 [1,3,9,0,0,0,0,6,0,8,0,2,5] [] Required := by
  refine priced 20 [(1,p 0xd9ab51929282689e68a41852082902),(1,p 0xd9ab51529282689e68841842082102),(1,p 0xd9ab51529282289a58841842082102),(4,p 0x94a479a294a)] ?_
  decide +kernel

theorem step12966 : Forces 14 118 10 [1,3,0,9,0,0,0,6,0,8,0,2,5] [] Required := by
  refine priced 9999 [(152,p 0xd9ab51b35282aaa6414834618830c2),(272,p 0xd9ab51b35282a9a2414834518828c2),(91,p 0xd9ab51529282a8a231482c518828c2),(273,p 0xd9ab51529282689e31482c418820c2),(182,p 0xd9ab51529282689e314824418820c2),(272,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step24323 : Forces 14 118 11 [1,3,0,0,9,0,0,6,0,8,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step24324 : Forces 14 118 11 [1,3,10,0,9,0,0,6,0,8,0,2,5] [] Required := by
  refine priced 9999 [(222,p 0x6cd5a8d9894154c831468a41852082902),(445,p 0x6cd5a8c9494154c831468a41852082902),(333,p 0x6cd5a8a94941344731468a41842082102),(333,p 0x6cd5a8a94941344731458841842082102)] ?_
  decide +kernel

theorem step24325 : Forces 14 118 11 [1,3,0,10,9,0,0,6,0,8,0,2,5] [] Required := by
  refine priced 49 [(1,p 0x6cd5a8d9a9417549314418834618830c2),(1,p 0x6cd5a8d9a94154c831441882c518828c2),(4,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step45092 : Forces 14 118 12 [1,3,0,0,9,10,0,6,0,8,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83657 : Forces 14 118 13 [1,3,11,0,9,10,0,6,0,8,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83658 : Forces 14 118 13 [1,3,11,12,9,10,0,6,0,8,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83659 : Forces 14 118 13 [1,3,11,0,9,10,12,6,0,8,0,2,5] [] Required := by
  refine priced 10002 [(714,p 0xd9ab519292814938949868a41852082902),(715,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83660 : Forces 14 118 13 [1,3,11,0,9,10,0,6,12,8,0,2,5] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83661 : Forces 14 118 13 [1,3,11,0,9,10,0,6,0,8,12,2,5] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step45093 : Forces 14 118 12 [1,3,11,0,9,10,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step83657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83658⟩, True.intro⟩, True.intro⟩, step83659⟩, True.intro⟩, step83660⟩, True.intro⟩, step83661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45094 : Forces 14 118 12 [1,3,0,11,9,10,0,6,0,8,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step45095 : Forces 14 118 12 [1,3,0,0,9,10,11,6,0,8,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0x366ad46cd4a0524e292612929134618830c2),(334,p 0xd9ab515292812938d24418820c2),(666,p 0xd9ab515292812938b24418820c2)] ?_
  decide +kernel

theorem step45096 : Forces 14 118 12 [1,3,0,0,9,10,0,6,11,8,0,2,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step45097 : Forces 14 118 12 [1,3,0,0,9,10,0,6,0,8,11,2,5] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step24326 : Forces 14 118 11 [1,3,0,0,9,10,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step45092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45093⟩, step45094⟩, True.intro⟩, True.intro⟩, step45095⟩, True.intro⟩, step45096⟩, True.intro⟩, step45097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24327 : Forces 14 118 11 [1,3,0,0,9,0,10,6,0,8,0,2,5] [] Required := by
  refine priced 9999 [(222,p 0x6cd5a8d98940a49c990628f2c518828c2),(445,p 0x6cd5a8c94940a49c990628d2c518828c2),(444,p 0x6cd5a8a94940949c890628d24418820c2),(222,p 0x6cd5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step24328 : Forces 14 118 11 [1,3,0,0,9,0,0,6,10,8,0,2,5] [] Required := by
  refine priced 10004 [(323,p 0x6cd5a86ad235682aa92628f34618830c2),(242,p 0x6cd5a86ad235682a990628d2c518828c2),(403,p 0x366ad431692a990628d2c518828c2),(322,p 0x3c631818c6)] ?_
  decide +kernel

theorem step24329 : Forces 14 118 11 [1,3,0,0,9,0,0,6,0,8,10,2,5] [] Required := by
  refine priced 10004 [(286,p 0x1b35282a990628f34518828c2),(857,p 0x17292826890628d2c418820c2),(286,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step12967 : Forces 14 118 10 [1,3,0,0,9,0,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step24323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24324⟩, step24325⟩, True.intro⟩, step24326⟩, step24327⟩, True.intro⟩, step24328⟩, True.intro⟩, step24329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12968 : Forces 14 118 10 [1,3,0,0,0,9,0,6,0,8,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b35282a51cc4cf34618830c2),(667,p 0xd9ab51529282641cc3cd24418820c2),(333,p 0xd9ab51529282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step12969 : Forces 14 118 10 [1,3,0,0,0,0,9,6,0,8,0,2,5] [] Required := by
  refine priced 10002 [(357,p 0xd9ab519292814939344f2c518828c2),(357,p 0xd9ab519292814939344d2c418820c2),(357,p 0xd9ab51529281293913cd24418820c2),(358,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step12970 : Forces 14 118 10 [1,3,0,0,0,0,0,6,9,8,0,2,5] [] Required := by
  refine priced 10005 [(385,p 0xd9ab50d5a462d055544f34518828c2),(192,p 0xd9ab50d5a45ad055344f34518828c2),(385,p 0xd9ab50d5a45ad055344d2c518828c2),(192,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step12971 : Forces 14 118 10 [1,3,0,0,0,0,0,6,0,8,9,2,5] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f34518828c2),(2,p 0x2a52504d13cd24418820c2),(2,p 0x264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step6129 : Forces 14 118 9 [1,3,0,0,0,0,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step12964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12965⟩, step12966⟩, step12967⟩, step12968⟩, step12969⟩, True.intro⟩, step12970⟩, True.intro⟩, step12971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6130 : Forces 14 118 9 [1,3,0,0,0,0,0,6,0,0,8,2,5] [] Required := by
  refine priced 9999 [(370,p 0xdb662504d344f2c518828c2),(371,p 0xdae52504d13cd24418820c2),(370,p 0xdaa52504d13cd24418820c2),(370,p 0xba64a5044f34b1c318818c2),(371,p 0xaa64a5044d34b1c318818c2),(370,p 0x25291e6962108)] ?_
  decide +kernel

theorem step6131 : Forces 14 118 9 [1,3,0,0,0,0,0,0,6,0,0,2,5] [8] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f34518828c2),(2,p 0x36d94a4954d13cd24418820c2),(2,p 0xd94a51344f3491c318818c2)] ?_
  decide +kernel

theorem step6132 : Forces 14 118 9 [1,3,8,0,0,0,0,0,6,0,0,2,5] [] Required := by
  refine priced 10002 [(741,p 0x1b6cd524aa699e68a41852082902),(740,p 0x1b54a5249a279a48841842082102),(371,p 0x6ca5289a279a2108),(1481,p 0x294a2279a294a)] ?_
  decide +kernel

end Pure14L118
