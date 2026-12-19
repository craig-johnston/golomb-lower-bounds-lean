import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35383 : Forces 13 101 9 [1,0,0,3,0,0,0,5,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step135206 : Forces 13 101 11 [1,8,0,3,0,0,0,5,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step135207 : Forces 13 101 11 [1,8,10,3,0,0,0,5,7,0,4,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a4134d11ca40c51852882942),(889,p 0x19314918a4134cf18a40a51852882942),(222,p 0x226962948),(1334,p 0x1e318c)] ?_
  decide +kernel

theorem step135208 : Forces 13 101 11 [1,8,0,3,10,0,0,5,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step211764 : Forces 13 101 12 [1,8,0,3,0,10,0,5,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step377515 : Forces 13 101 14 [1,8,11,3,0,10,0,5,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step377516 : Forces 13 101 14 [1,8,11,3,13,10,0,5,7,0,4,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step377517 : Forces 13 101 14 [1,8,11,3,0,10,13,5,7,0,4,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step377518 : Forces 13 101 14 [1,8,11,3,0,10,0,5,7,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step304317 : Forces 13 101 13 [1,8,11,3,0,10,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step377515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377516⟩, True.intro⟩, step377517⟩, True.intro⟩, True.intro⟩, step377518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211765 : Forces 13 101 12 [1,8,11,3,0,10,0,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step304317
  decide +kernel

theorem step211766 : Forces 13 101 12 [1,8,0,3,11,10,0,5,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step377519 : Forces 13 101 14 [1,8,0,3,0,10,11,5,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377520 : Forces 13 101 14 [1,8,13,3,0,10,11,5,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step377521 : Forces 13 101 14 [1,8,0,3,13,10,11,5,7,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step377522 : Forces 13 101 14 [1,8,0,3,0,10,11,5,7,13,4,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step304318 : Forces 13 101 13 [1,8,0,3,0,10,11,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step377519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377520⟩, True.intro⟩, step377521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211767 : Forces 13 101 12 [1,8,0,3,0,10,11,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step304318
  decide +kernel

theorem step211768 : Forces 13 101 12 [1,8,0,3,0,10,0,5,7,11,4,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step135209 : Forces 13 101 11 [1,8,0,3,0,10,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step211764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211765⟩, True.intro⟩, step211766⟩, True.intro⟩, step211767⟩, True.intro⟩, True.intro⟩, step211768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211769 : Forces 13 101 12 [1,8,0,3,0,0,10,5,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211770 : Forces 13 101 12 [1,8,11,3,0,0,10,5,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step211771 : Forces 13 101 12 [1,8,0,3,11,0,10,5,7,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step377523 : Forces 13 101 14 [1,8,0,3,0,11,10,5,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377524 : Forces 13 101 14 [1,8,13,3,0,11,10,5,7,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step377525 : Forces 13 101 14 [1,8,0,3,13,11,10,5,7,0,4,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step377526 : Forces 13 101 14 [1,8,0,3,0,11,10,5,7,13,4,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step304319 : Forces 13 101 13 [1,8,0,3,0,11,10,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step377523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377524⟩, True.intro⟩, step377525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211772 : Forces 13 101 12 [1,8,0,3,0,11,10,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step304319
  decide +kernel

theorem step211773 : Forces 13 101 12 [1,8,0,3,0,0,10,5,7,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135210 : Forces 13 101 11 [1,8,0,3,0,0,10,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step211769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211770⟩, True.intro⟩, step211771⟩, step211772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135211 : Forces 13 101 11 [1,8,0,3,0,0,0,5,7,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step75322 : Forces 13 101 10 [1,8,0,3,0,0,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step135206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135207⟩, True.intro⟩, step135208⟩, step135209⟩, step135210⟩, True.intro⟩, True.intro⟩, step135211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35384 : Forces 13 101 9 [1,8,0,3,0,0,0,5,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75322
  decide +kernel

theorem step35385 : Forces 13 101 9 [1,0,8,3,0,0,0,5,7,0,4,2] [] Required := by
  refine priced 9998 [(227,p 0x32629231482a9a2394818a3162882),(228,p 0x32629231482699e394818a3162882),(454,p 0x32629231482699e314818a3162882),(227,p 0x32629229482699a314814a3122082),(682,p 0x1118c60a1082)] ?_
  decide +kernel

theorem step35386 : Forces 13 101 9 [1,0,0,3,8,0,0,5,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step75323 : Forces 13 101 10 [1,0,0,3,0,8,0,5,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step211774 : Forces 13 101 12 [1,9,0,3,0,8,0,5,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step377527 : Forces 13 101 14 [1,9,11,3,0,8,0,5,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step377528 : Forces 13 101 14 [1,9,11,3,13,8,0,5,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step377529 : Forces 13 101 14 [1,9,11,3,0,8,13,5,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step377530 : Forces 13 101 14 [1,9,11,3,0,8,0,5,7,13,4,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step304320 : Forces 13 101 13 [1,9,11,3,0,8,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step377527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377528⟩, True.intro⟩, step377529⟩, True.intro⟩, True.intro⟩, step377530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211775 : Forces 13 101 12 [1,9,11,3,0,8,0,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step304320
  decide +kernel

theorem step211776 : Forces 13 101 12 [1,9,0,3,11,8,0,5,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step377531 : Forces 13 101 14 [1,9,0,3,0,8,11,5,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377532 : Forces 13 101 14 [1,9,13,3,0,8,11,5,7,0,4,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step377533 : Forces 13 101 14 [1,9,0,3,13,8,11,5,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step377534 : Forces 13 101 14 [1,9,0,3,0,8,11,5,7,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step304321 : Forces 13 101 13 [1,9,0,3,0,8,11,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step377531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377532⟩, True.intro⟩, step377533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211777 : Forces 13 101 12 [1,9,0,3,0,8,11,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step304321
  decide +kernel

theorem step211778 : Forces 13 101 12 [1,9,0,3,0,8,0,5,7,11,4,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step135212 : Forces 13 101 11 [1,9,0,3,0,8,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step211774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211775⟩, True.intro⟩, step211776⟩, True.intro⟩, step211777⟩, True.intro⟩, True.intro⟩, step211778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75324 : Forces 13 101 10 [1,9,0,3,0,8,0,5,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135212
  decide +kernel

theorem step75325 : Forces 13 101 10 [1,0,9,3,0,8,0,5,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step75326 : Forces 13 101 10 [1,0,0,3,9,8,0,5,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 12 ?_
  decide +kernel

theorem step75327 : Forces 13 101 10 [1,0,0,3,0,8,9,5,7,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75328 : Forces 13 101 10 [1,0,0,3,0,8,0,5,7,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step35387 : Forces 13 101 9 [1,0,0,3,0,8,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step75323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75324⟩, step75325⟩, True.intro⟩, step75326⟩, True.intro⟩, step75327⟩, True.intro⟩, True.intro⟩, step75328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35388 : Forces 13 101 9 [1,0,0,3,0,0,8,5,7,0,4,2] [] Required := by
  refine priced 10000 [(94,p 0x326292314818a3954c82906962882),(189,p 0x326292314818a3934c82906962882),(94,p 0x326292314818a3934482906962882),(189,p 0x326292314818a3934472906962882),(283,p 0x326292314816a3934472906962882),(755,p 0x631848a1082)] ?_
  decide +kernel

theorem step35389 : Forces 13 101 9 [1,0,0,3,0,0,0,5,7,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step15814 : Forces 13 101 8 [1,0,0,3,0,0,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step35383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35384⟩, step35385⟩, True.intro⟩, step35386⟩, step35387⟩, step35388⟩, True.intro⟩, True.intro⟩, step35389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35390 : Forces 13 101 9 [1,0,0,3,0,0,0,5,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step135213 : Forces 13 101 11 [1,8,0,3,0,0,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step135214 : Forces 13 101 11 [1,8,10,3,0,0,0,5,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step135215 : Forces 13 101 11 [1,8,0,3,10,0,0,5,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step304322 : Forces 13 101 13 [1,8,0,3,0,10,0,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step304323 : Forces 13 101 13 [1,8,12,3,0,10,0,5,0,7,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step418487 : Forces 13 101 15 [1,8,0,3,12,10,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418488 : Forces 13 101 15 [1,8,14,3,12,10,0,5,0,7,4,2] [] Required := by
  refine collision 1 3 4 6 22 ?_
  decide +kernel

theorem step446704 : Forces 13 101 17 [1,8,0,3,12,10,14,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446705 : Forces 13 101 17 [1,8,16,3,12,10,14,5,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step446706 : Forces 13 101 17 [1,8,0,3,12,10,14,5,16,7,4,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step438610 : Forces 13 101 16 [1,8,0,3,12,10,14,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step446704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418489 : Forces 13 101 15 [1,8,0,3,12,10,14,5,0,7,4,2] [] Required := by
  refine advance 3 5 ?_ step438610
  decide +kernel

theorem step418490 : Forces 13 101 15 [1,8,0,3,12,10,0,5,14,7,4,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step377535 : Forces 13 101 14 [1,8,0,3,12,10,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step418487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418489⟩, True.intro⟩, step418490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304324 : Forces 13 101 13 [1,8,0,3,12,10,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377535
  decide +kernel

theorem step418491 : Forces 13 101 15 [1,8,0,3,0,10,12,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418492 : Forces 13 101 15 [1,8,14,3,0,10,12,5,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step418493 : Forces 13 101 15 [1,8,0,3,14,10,12,5,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step418494 : Forces 13 101 15 [1,8,0,3,0,10,12,5,14,7,4,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step377536 : Forces 13 101 14 [1,8,0,3,0,10,12,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step418491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418492⟩, True.intro⟩, step418493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304325 : Forces 13 101 13 [1,8,0,3,0,10,12,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377536
  decide +kernel

theorem step304326 : Forces 13 101 13 [1,8,0,3,0,10,0,5,12,7,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step211779 : Forces 13 101 12 [1,8,0,3,0,10,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step304322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304323⟩, True.intro⟩, step304324⟩, True.intro⟩, step304325⟩, True.intro⟩, step304326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135216 : Forces 13 101 11 [1,8,0,3,0,10,0,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step211779
  decide +kernel

theorem step304327 : Forces 13 101 13 [1,8,0,3,0,0,10,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step304328 : Forces 13 101 13 [1,8,12,3,0,0,10,5,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304329 : Forces 13 101 13 [1,8,0,3,12,0,10,5,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step418495 : Forces 13 101 15 [1,8,0,3,0,12,10,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418496 : Forces 13 101 15 [1,8,14,3,0,12,10,5,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step446707 : Forces 13 101 17 [1,8,0,3,14,12,10,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446708 : Forces 13 101 17 [1,8,16,3,14,12,10,5,0,7,4,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step446709 : Forces 13 101 17 [1,8,0,3,14,12,10,5,16,7,4,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step438611 : Forces 13 101 16 [1,8,0,3,14,12,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step446707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418497 : Forces 13 101 15 [1,8,0,3,14,12,10,5,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step438611
  decide +kernel

theorem step418498 : Forces 13 101 15 [1,8,0,3,0,12,10,5,14,7,4,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step377537 : Forces 13 101 14 [1,8,0,3,0,12,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step418495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418496⟩, True.intro⟩, step418497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304330 : Forces 13 101 13 [1,8,0,3,0,12,10,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377537
  decide +kernel

theorem step304331 : Forces 13 101 13 [1,8,0,3,0,0,10,5,12,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step211780 : Forces 13 101 12 [1,8,0,3,0,0,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step304327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304328⟩, True.intro⟩, step304329⟩, step304330⟩, True.intro⟩, True.intro⟩, step304331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135217 : Forces 13 101 11 [1,8,0,3,0,0,10,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step211780
  decide +kernel

theorem step135218 : Forces 13 101 11 [1,8,0,3,0,0,0,5,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step75329 : Forces 13 101 10 [1,8,0,3,0,0,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step135213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135214⟩, True.intro⟩, step135215⟩, step135216⟩, step135217⟩, True.intro⟩, step135218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35391 : Forces 13 101 9 [1,8,0,3,0,0,0,5,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step75329
  decide +kernel

theorem step35392 : Forces 13 101 9 [1,0,8,3,0,0,0,5,0,7,4,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step35393 : Forces 13 101 9 [1,0,0,3,8,0,0,5,0,7,4,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step75330 : Forces 13 101 10 [1,0,0,3,0,8,0,5,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step304332 : Forces 13 101 13 [1,9,0,3,0,8,0,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step304333 : Forces 13 101 13 [1,9,12,3,0,8,0,5,0,7,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step418499 : Forces 13 101 15 [1,9,0,3,12,8,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418500 : Forces 13 101 15 [1,9,14,3,12,8,0,5,0,7,4,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step446710 : Forces 13 101 17 [1,9,0,3,12,8,14,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446711 : Forces 13 101 17 [1,9,16,3,12,8,14,5,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step446712 : Forces 13 101 17 [1,9,0,3,12,8,14,5,16,7,4,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step438612 : Forces 13 101 16 [1,9,0,3,12,8,14,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step446710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418501 : Forces 13 101 15 [1,9,0,3,12,8,14,5,0,7,4,2] [] Required := by
  refine advance 3 5 ?_ step438612
  decide +kernel

theorem step418502 : Forces 13 101 15 [1,9,0,3,12,8,0,5,14,7,4,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step377538 : Forces 13 101 14 [1,9,0,3,12,8,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step418499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418501⟩, True.intro⟩, step418502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304334 : Forces 13 101 13 [1,9,0,3,12,8,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377538
  decide +kernel

theorem step418503 : Forces 13 101 15 [1,9,0,3,0,8,12,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418504 : Forces 13 101 15 [1,9,14,3,0,8,12,5,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step418505 : Forces 13 101 15 [1,9,0,3,14,8,12,5,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step418506 : Forces 13 101 15 [1,9,0,3,0,8,12,5,14,7,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step377539 : Forces 13 101 14 [1,9,0,3,0,8,12,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step418503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418504⟩, True.intro⟩, step418505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304335 : Forces 13 101 13 [1,9,0,3,0,8,12,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377539
  decide +kernel

theorem step304336 : Forces 13 101 13 [1,9,0,3,0,8,0,5,12,7,4,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step211781 : Forces 13 101 12 [1,9,0,3,0,8,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step304332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304333⟩, True.intro⟩, step304334⟩, True.intro⟩, step304335⟩, True.intro⟩, step304336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135219 : Forces 13 101 11 [1,9,0,3,0,8,0,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step211781
  decide +kernel

theorem step75331 : Forces 13 101 10 [1,9,0,3,0,8,0,5,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step135219
  decide +kernel

theorem step135220 : Forces 13 101 11 [1,0,9,3,0,8,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step135221 : Forces 13 101 11 [1,10,9,3,0,8,0,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step135222 : Forces 13 101 11 [1,0,9,3,10,8,0,5,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step135223 : Forces 13 101 11 [1,0,9,3,0,8,10,5,0,7,4,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e25262241481ca3162882),(1923,p 0xa1082)] ?_
  decide +kernel

theorem step135224 : Forces 13 101 11 [1,0,9,3,0,8,0,5,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step75332 : Forces 13 101 10 [1,0,9,3,0,8,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step135220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135221⟩, True.intro⟩, True.intro⟩, step135222⟩, True.intro⟩, step135223⟩, True.intro⟩, step135224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75333 : Forces 13 101 10 [1,0,0,3,9,8,0,5,0,7,4,2] [] Required := by
  refine priced 50 [(3,p 0xc98941524e61072883906962882),(1,p 0xc98941320e61072873906962882),(1,p 0x12948739c48a1082),(7,p 0x12948739c38a1082),(1,p 0x739c38a1082)] ?_
  decide +kernel

theorem step135225 : Forces 13 101 11 [1,0,0,3,0,8,9,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step135226 : Forces 13 101 11 [1,10,0,3,0,8,9,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step135227 : Forces 13 101 11 [1,0,10,3,0,8,9,5,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step135228 : Forces 13 101 11 [1,0,0,3,10,8,9,5,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step135229 : Forces 13 101 11 [1,0,0,3,0,8,9,5,10,7,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step75334 : Forces 13 101 10 [1,0,0,3,0,8,9,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step135225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135226⟩, step135227⟩, True.intro⟩, step135228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75335 : Forces 13 101 10 [1,0,0,3,0,8,0,5,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step35394 : Forces 13 101 9 [1,0,0,3,0,8,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step75330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75331⟩, step75332⟩, True.intro⟩, step75333⟩, True.intro⟩, step75334⟩, True.intro⟩, step75335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35395 : Forces 13 101 9 [1,0,0,3,0,0,8,5,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step35396 : Forces 13 101 9 [1,0,0,3,0,0,0,5,8,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step15815 : Forces 13 101 8 [1,0,0,3,0,0,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step35390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35391⟩, step35392⟩, True.intro⟩, step35393⟩, step35394⟩, step35395⟩, True.intro⟩, step35396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15816 : Forces 13 101 8 [1,0,0,3,0,0,0,0,5,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

end Pure13L101
