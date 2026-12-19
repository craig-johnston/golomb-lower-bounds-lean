import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35412 : Forces 13 101 9 [1,0,0,3,0,0,0,7,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step135269 : Forces 13 101 11 [1,8,0,3,0,0,0,7,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step135270 : Forces 13 101 11 [1,8,10,3,0,0,0,7,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924d13462902946),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step135271 : Forces 13 101 11 [1,8,0,3,10,0,0,7,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step211888 : Forces 13 101 12 [1,8,0,3,0,10,0,7,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211889 : Forces 13 101 12 [1,8,11,3,0,10,0,7,5,0,4,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f1ca40c51852882942),(1,p 0x32629229482649cc3462902946)] ?_
  decide +kernel

theorem step211890 : Forces 13 101 12 [1,8,0,3,11,10,0,7,5,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730839441c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step377583 : Forces 13 101 14 [1,8,0,3,0,10,11,7,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377584 : Forces 13 101 14 [1,8,13,3,0,10,11,7,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step377585 : Forces 13 101 14 [1,8,0,3,13,10,11,7,5,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step377586 : Forces 13 101 14 [1,8,0,3,0,10,11,7,5,13,4,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step304488 : Forces 13 101 13 [1,8,0,3,0,10,11,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step377583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377584⟩, True.intro⟩, step377585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211891 : Forces 13 101 12 [1,8,0,3,0,10,11,7,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step304488
  decide +kernel

theorem step211892 : Forces 13 101 12 [1,8,0,3,0,10,0,7,5,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135272 : Forces 13 101 11 [1,8,0,3,0,10,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step211888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211889⟩, True.intro⟩, step211890⟩, True.intro⟩, step211891⟩, True.intro⟩, True.intro⟩, step211892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211893 : Forces 13 101 12 [1,8,0,3,0,0,10,7,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211894 : Forces 13 101 12 [1,8,11,3,0,0,10,7,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step211895 : Forces 13 101 12 [1,8,0,3,11,0,10,7,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step377587 : Forces 13 101 14 [1,8,0,3,0,11,10,7,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377588 : Forces 13 101 14 [1,8,13,3,0,11,10,7,5,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step377589 : Forces 13 101 14 [1,8,0,3,13,11,10,7,5,0,4,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step377590 : Forces 13 101 14 [1,8,0,3,0,11,10,7,5,13,4,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step304489 : Forces 13 101 13 [1,8,0,3,0,11,10,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step377587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377588⟩, True.intro⟩, step377589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211896 : Forces 13 101 12 [1,8,0,3,0,11,10,7,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step304489
  decide +kernel

theorem step211897 : Forces 13 101 12 [1,8,0,3,0,0,10,7,5,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step135273 : Forces 13 101 11 [1,8,0,3,0,0,10,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step211893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211894⟩, True.intro⟩, step211895⟩, step211896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135274 : Forces 13 101 11 [1,8,0,3,0,0,0,7,5,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step75363 : Forces 13 101 10 [1,8,0,3,0,0,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step135269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135270⟩, True.intro⟩, step135271⟩, step135272⟩, step135273⟩, True.intro⟩, True.intro⟩, step135274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35413 : Forces 13 101 9 [1,8,0,3,0,0,0,7,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75363
  decide +kernel

theorem step35414 : Forces 13 101 9 [1,0,8,3,0,0,0,7,5,0,4,2] [] Required := by
  refine priced 9998 [(227,p 0x32629231482a9a2394818a3162882),(228,p 0x32629231482699e394818a3162882),(454,p 0x32629231482699e314818a3162882),(227,p 0x32629229482699a314814a3122082),(682,p 0x1118c60a1082)] ?_
  decide +kernel

theorem step35415 : Forces 13 101 9 [1,0,0,3,8,0,0,7,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step75364 : Forces 13 101 10 [1,0,0,3,0,8,0,7,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step211898 : Forces 13 101 12 [1,9,0,3,0,8,0,7,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211899 : Forces 13 101 12 [1,9,11,3,0,8,0,7,5,0,4,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f1ca40c51852882942),(1,p 0x32629229482649cc3462902946)] ?_
  decide +kernel

theorem step211900 : Forces 13 101 12 [1,9,0,3,11,8,0,7,5,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730839441c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step377591 : Forces 13 101 14 [1,9,0,3,0,8,11,7,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377592 : Forces 13 101 14 [1,9,13,3,0,8,11,7,5,0,4,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step377593 : Forces 13 101 14 [1,9,0,3,13,8,11,7,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step377594 : Forces 13 101 14 [1,9,0,3,0,8,11,7,5,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step304490 : Forces 13 101 13 [1,9,0,3,0,8,11,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step377591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377592⟩, True.intro⟩, step377593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211901 : Forces 13 101 12 [1,9,0,3,0,8,11,7,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step304490
  decide +kernel

theorem step211902 : Forces 13 101 12 [1,9,0,3,0,8,0,7,5,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135275 : Forces 13 101 11 [1,9,0,3,0,8,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step211898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211899⟩, True.intro⟩, step211900⟩, True.intro⟩, step211901⟩, True.intro⟩, True.intro⟩, step211902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75365 : Forces 13 101 10 [1,9,0,3,0,8,0,7,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135275
  decide +kernel

theorem step75366 : Forces 13 101 10 [1,0,9,3,0,8,0,7,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step75367 : Forces 13 101 10 [1,0,0,3,9,8,0,7,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 12 ?_
  decide +kernel

theorem step75368 : Forces 13 101 10 [1,0,0,3,0,8,9,7,5,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75369 : Forces 13 101 10 [1,0,0,3,0,8,0,7,5,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step35416 : Forces 13 101 9 [1,0,0,3,0,8,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step75364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75365⟩, step75366⟩, True.intro⟩, step75367⟩, True.intro⟩, step75368⟩, True.intro⟩, True.intro⟩, step75369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75370 : Forces 13 101 10 [1,0,0,3,0,0,8,7,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step211903 : Forces 13 101 12 [1,9,0,3,0,0,8,7,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211904 : Forces 13 101 12 [1,9,11,3,0,0,8,7,5,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step211905 : Forces 13 101 12 [1,9,0,3,11,0,8,7,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step211906 : Forces 13 101 12 [1,9,0,3,0,11,8,7,5,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314722414834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step211907 : Forces 13 101 12 [1,9,0,3,0,0,8,7,5,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135276 : Forces 13 101 11 [1,9,0,3,0,0,8,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step211903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211904⟩, True.intro⟩, step211905⟩, step211906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75371 : Forces 13 101 10 [1,9,0,3,0,0,8,7,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135276
  decide +kernel

theorem step75372 : Forces 13 101 10 [1,0,9,3,0,0,8,7,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step75373 : Forces 13 101 10 [1,0,0,3,9,0,8,7,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 12 ?_
  decide +kernel

theorem step75374 : Forces 13 101 10 [1,0,0,3,0,9,8,7,5,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75375 : Forces 13 101 10 [1,0,0,3,0,0,8,7,5,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step35417 : Forces 13 101 9 [1,0,0,3,0,0,8,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step75370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75371⟩, step75372⟩, True.intro⟩, step75373⟩, step75374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35418 : Forces 13 101 9 [1,0,0,3,0,0,0,7,5,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step15822 : Forces 13 101 8 [1,0,0,3,0,0,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step35412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35413⟩, step35414⟩, True.intro⟩, step35415⟩, step35416⟩, step35417⟩, True.intro⟩, True.intro⟩, step35418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15823 : Forces 13 101 8 [1,0,0,3,0,0,0,0,5,7,4,2] [] Required := by
  refine priced 10000 [(714,p 0x194d13c72906922082),(1429,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step15824 : Forces 13 101 8 [1,0,0,3,0,0,0,0,0,5,4,2] [7] Required := by
  refine priced 18 [(1,p 0x6594d34472905962882),(1,p 0x6534d13c62904922082),(1,p 0x4d344f34529038e1882)] ?_
  decide +kernel

theorem step15825 : Forces 13 101 8 [1,7,0,3,0,0,0,0,0,5,4,2] [] Required := by
  refine priced 10 [(1,p 0x32aa289a31482c418820c2),(2,p 0x4d13cd2c529018c6),(1,p 0x1344f34529418c6),(1,p 0x2689e318c),(1,p 0x89e318c),(1,p 0x39ce)] ?_
  decide +kernel

theorem step15826 : Forces 13 101 8 [1,0,7,3,0,0,0,0,0,5,4,2] [] Required := by
  refine priced 10002 [(714,p 0x32ca689e314818a3162882),(715,p 0x329a289a314814a3122082),(1428,p 0x89e318c)] ?_
  decide +kernel

theorem step15827 : Forces 13 101 8 [1,0,0,3,7,0,0,0,0,5,4,2] [] Required := by
  refine priced 9998 [(204,p 0x32caa89062883106962882),(102,p 0x32caa89062873106962882),(306,p 0x32caa89062873105962882),(204,p 0x32ba689062873105962882),(102,p 0x329a289062873105962882),(204,p 0x329a288e62873105922082),(715,p 0x1344f18c60a1082)] ?_
  decide +kernel

theorem step35419 : Forces 13 101 9 [1,0,0,3,0,7,0,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step35420 : Forces 13 101 9 [1,8,0,3,0,7,0,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step35421 : Forces 13 101 9 [1,0,8,3,0,7,0,0,0,5,4,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step35422 : Forces 13 101 9 [1,0,0,3,8,7,0,0,0,5,4,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step135277 : Forces 13 101 11 [1,0,0,3,0,7,8,0,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step135278 : Forces 13 101 11 [1,10,0,3,0,7,8,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step135279 : Forces 13 101 11 [1,0,10,3,0,7,8,0,0,5,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step135280 : Forces 13 101 11 [1,0,0,3,10,7,8,0,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x54842048a1082)] ?_
  decide +kernel

theorem step135281 : Forces 13 101 11 [1,0,0,3,0,7,8,10,0,5,4,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a04a4e3c72905922082),(1818,p 0x4a522c529048a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step135282 : Forces 13 101 11 [1,0,0,3,0,7,8,0,10,5,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step75376 : Forces 13 101 10 [1,0,0,3,0,7,8,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step135277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135278⟩, step135279⟩, True.intro⟩, step135280⟩, True.intro⟩, True.intro⟩, step135281⟩, step135282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35423 : Forces 13 101 9 [1,0,0,3,0,7,8,0,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step75376
  decide +kernel

theorem step135283 : Forces 13 101 11 [1,0,0,3,0,7,0,8,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step135284 : Forces 13 101 11 [1,10,0,3,0,7,0,8,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step135285 : Forces 13 101 11 [1,0,10,3,0,7,0,8,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0xc98941320e61e394818a3122082),(417,p 0xc94941120e61a314814a3122082),(1250,p 0x41ce14a50a1082)] ?_
  decide +kernel

theorem step135286 : Forces 13 101 11 [1,0,0,3,10,7,0,8,0,5,4,2] [] Required := by
  refine priced 9998 [(161,p 0xc98941320e610728839079a3082),(645,p 0xc98941320e61072873906922082),(484,p 0x525244739848a1082),(1775,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step304491 : Forces 13 101 13 [1,0,0,3,0,7,10,8,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step418531 : Forces 13 101 15 [1,12,0,3,0,7,10,8,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418532 : Forces 13 101 15 [1,12,14,3,0,7,10,8,0,5,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step418533 : Forces 13 101 15 [1,12,0,3,14,7,10,8,0,5,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step418534 : Forces 13 101 15 [1,12,0,3,0,7,10,8,14,5,4,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step377595 : Forces 13 101 14 [1,12,0,3,0,7,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step418531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418532⟩, True.intro⟩, step418533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304492 : Forces 13 101 13 [1,12,0,3,0,7,10,8,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step377595
  decide +kernel

theorem step377596 : Forces 13 101 14 [1,0,12,3,0,7,10,8,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step377597 : Forces 13 101 14 [1,13,12,3,0,7,10,8,0,5,4,2] [] Required := by
  refine collision 1 3 5 8 25 ?_
  decide +kernel

theorem step377598 : Forces 13 101 14 [1,0,12,3,13,7,10,8,0,5,4,2] [] Required := by
  refine priced 9 [(1,p 0x3262502527162882)] ?_
  decide +kernel

theorem step377599 : Forces 13 101 14 [1,0,12,3,0,7,10,8,13,5,4,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step304493 : Forces 13 101 13 [1,0,12,3,0,7,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step377596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step377597⟩, True.intro⟩, True.intro⟩, step377598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304494 : Forces 13 101 13 [1,0,0,3,12,7,10,8,0,5,4,2] [] Required := by
  refine priced 10004 [(667,p 0x19312818938a49879a3082),(666,p 0x94a448a1082)] ?_
  decide +kernel

theorem step304495 : Forces 13 101 13 [1,0,0,3,0,7,10,8,12,5,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step211908 : Forces 13 101 12 [1,0,0,3,0,7,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step304491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step304492⟩, step304493⟩, True.intro⟩, step304494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135287 : Forces 13 101 11 [1,0,0,3,0,7,10,8,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step211908
  decide +kernel

theorem step135288 : Forces 13 101 11 [1,0,0,3,0,7,0,8,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step75377 : Forces 13 101 10 [1,0,0,3,0,7,0,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step135283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135284⟩, step135285⟩, True.intro⟩, step135286⟩, True.intro⟩, step135287⟩, True.intro⟩, step135288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35424 : Forces 13 101 9 [1,0,0,3,0,7,0,8,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step75377
  decide +kernel

theorem step35425 : Forces 13 101 9 [1,0,0,3,0,7,0,0,8,5,4,2] [] Required := by
  refine priced 10002 [(952,p 0xba649cc3c72905922082),(477,p 0xaa239cc3c62904922082),(238,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step15828 : Forces 13 101 8 [1,0,0,3,0,7,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step35419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35420⟩, step35421⟩, True.intro⟩, step35422⟩, True.intro⟩, step35423⟩, step35424⟩, step35425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15829 : Forces 13 101 8 [1,0,0,3,0,0,7,0,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step35426 : Forces 13 101 9 [1,0,0,3,0,0,0,7,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step35427 : Forces 13 101 9 [1,8,0,3,0,0,0,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step35428 : Forces 13 101 9 [1,0,8,3,0,0,0,7,0,5,4,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step35429 : Forces 13 101 9 [1,0,0,3,8,0,0,7,0,5,4,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step135289 : Forces 13 101 11 [1,0,0,3,0,8,0,7,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step135290 : Forces 13 101 11 [1,10,0,3,0,8,0,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step135291 : Forces 13 101 11 [1,0,10,3,0,8,0,7,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0xc98941320e61e394818a3122082),(417,p 0xc94941120e61a314814a3122082),(1250,p 0x41ce14a50a1082)] ?_
  decide +kernel

theorem step135292 : Forces 13 101 11 [1,0,0,3,10,8,0,7,0,5,4,2] [] Required := by
  refine priced 9998 [(161,p 0xc98941320e610728839079a3082),(645,p 0xc98941320e61072873906922082),(484,p 0x525244739848a1082),(1775,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step304496 : Forces 13 101 13 [1,0,0,3,0,8,10,7,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step418535 : Forces 13 101 15 [1,12,0,3,0,8,10,7,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418536 : Forces 13 101 15 [1,12,14,3,0,8,10,7,0,5,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step418537 : Forces 13 101 15 [1,12,0,3,14,8,10,7,0,5,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step418538 : Forces 13 101 15 [1,12,0,3,0,8,10,7,14,5,4,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step377600 : Forces 13 101 14 [1,12,0,3,0,8,10,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step418535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418536⟩, True.intro⟩, step418537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304497 : Forces 13 101 13 [1,12,0,3,0,8,10,7,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step377600
  decide +kernel

theorem step304498 : Forces 13 101 13 [1,0,12,3,0,8,10,7,0,5,4,2] [] Required := by
  refine priced 11 [(1,p 0x32625025271e394814a3122082),(2,p 0x12948b14a40a1082)] ?_
  decide +kernel

theorem step304499 : Forces 13 101 13 [1,0,0,3,12,8,10,7,0,5,4,2] [] Required := by
  refine priced 10004 [(667,p 0x19312818938a49879a3082),(666,p 0x94a448a1082)] ?_
  decide +kernel

theorem step304500 : Forces 13 101 13 [1,0,0,3,0,8,10,7,12,5,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step211909 : Forces 13 101 12 [1,0,0,3,0,8,10,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step304496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step304497⟩, step304498⟩, True.intro⟩, step304499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135293 : Forces 13 101 11 [1,0,0,3,0,8,10,7,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step211909
  decide +kernel

theorem step135294 : Forces 13 101 11 [1,0,0,3,0,8,0,7,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step75378 : Forces 13 101 10 [1,0,0,3,0,8,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step135289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135290⟩, step135291⟩, True.intro⟩, step135292⟩, True.intro⟩, step135293⟩, True.intro⟩, step135294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35430 : Forces 13 101 9 [1,0,0,3,0,8,0,7,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step75378
  decide +kernel

theorem step35431 : Forces 13 101 9 [1,0,0,3,0,0,8,7,0,5,4,2] [] Required := by
  refine priced 9998 [(833,p 0x1931281493913c72905922082),(1667,p 0x12948f2c529048a1082),(833,p 0x34529438a1082)] ?_
  decide +kernel

theorem step35432 : Forces 13 101 9 [1,0,0,3,0,0,0,7,8,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step15830 : Forces 13 101 8 [1,0,0,3,0,0,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step35426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35427⟩, step35428⟩, True.intro⟩, step35429⟩, step35430⟩, step35431⟩, True.intro⟩, step35432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15831 : Forces 13 101 8 [1,0,0,3,0,0,0,0,7,5,4,2] [] Required := by
  refine priced 10000 [(714,p 0x194d13c72906922082),(1429,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step7284 : Forces 13 101 7 [1,0,0,3,0,0,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step15824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15825⟩, step15826⟩, True.intro⟩, step15827⟩, step15828⟩, step15829⟩, step15830⟩, step15831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2914 : Forces 13 101 6 [1,0,0,3,0,0,0,0,0,5,4,2] [] Required := by
  refine advance 10 12 ?_ step7284
  decide +kernel

theorem step929 : Forces 13 101 5 [1,0,0,0,3,0,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594d320c51e5962882),(1,p 0x6596534d11cc51a4922082),(1,p 0x6594d344f18c51638e1882)] ?_
  decide +kernel

theorem step7285 : Forces 13 101 7 [1,4,0,0,3,0,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
