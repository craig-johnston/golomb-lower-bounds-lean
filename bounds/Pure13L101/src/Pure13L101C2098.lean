import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9512 : Forces 13 101 7 [2,0,0,1,0,0,0,5,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step98431 : Forces 13 101 10 [2,6,0,1,0,0,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step98432 : Forces 13 101 10 [2,6,9,1,0,0,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step98433 : Forces 13 101 10 [2,6,0,1,9,0,0,5,0,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941344831439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step164403 : Forces 13 101 11 [2,6,0,1,0,9,0,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164404 : Forces 13 101 11 [2,6,10,1,0,9,0,5,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164405 : Forces 13 101 11 [2,6,0,1,10,9,0,5,0,0,4,3] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251464 : Forces 13 101 12 [2,6,0,1,0,9,10,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251465 : Forces 13 101 12 [2,6,11,1,0,9,10,5,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step251466 : Forces 13 101 12 [2,6,0,1,11,9,10,5,0,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step251467 : Forces 13 101 12 [2,6,0,1,0,9,10,5,11,0,4,3] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step251468 : Forces 13 101 12 [2,6,0,1,0,9,10,5,0,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step164406 : Forces 13 101 11 [2,6,0,1,0,9,10,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step251464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251465⟩, True.intro⟩, step251466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251467⟩, step251468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164407 : Forces 13 101 11 [2,6,0,1,0,9,0,5,10,0,4,3] [] Required := by
  refine priced 10002 [(465,p 0x19314918a41724e622414834518828c2),(233,p 0x19314918a41324e61e394834518828c2),(232,p 0x19314916a41324e61a31482c418820c2),(233,p 0xc94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step251469 : Forces 13 101 12 [2,6,0,1,0,9,0,5,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251470 : Forces 13 101 12 [2,6,11,1,0,9,0,5,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step251471 : Forces 13 101 12 [2,6,0,1,11,9,0,5,0,10,4,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step347968 : Forces 13 101 13 [2,6,0,1,0,9,11,5,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347969 : Forces 13 101 13 [2,6,12,1,0,9,11,5,0,10,4,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step347970 : Forces 13 101 13 [2,6,0,1,12,9,11,5,0,10,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step347971 : Forces 13 101 13 [2,6,0,1,0,9,11,5,12,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step251472 : Forces 13 101 12 [2,6,0,1,0,9,11,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step347968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347969⟩, True.intro⟩, step347970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251473 : Forces 13 101 12 [2,6,0,1,0,9,0,5,11,10,4,3] [] Required := by
  refine priced 10001 [(417,p 0x1324e61e394834518828c2),(833,p 0x1324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164408 : Forces 13 101 11 [2,6,0,1,0,9,0,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step251469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251470⟩, True.intro⟩, step251471⟩, True.intro⟩, step251472⟩, True.intro⟩, step251473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98434 : Forces 13 101 10 [2,6,0,1,0,9,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step164403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164404⟩, True.intro⟩, step164405⟩, True.intro⟩, step164406⟩, True.intro⟩, step164407⟩, step164408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164409 : Forces 13 101 11 [2,6,0,1,0,0,9,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164410 : Forces 13 101 11 [2,6,10,1,0,0,9,5,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step164411 : Forces 13 101 11 [2,6,0,1,10,0,9,5,0,0,4,3] [] Required := by
  refine priced 10001 [(536,p 0x1964c4a05a4e4c8314418834618828c2),(357,p 0x1964c4a04a4e44831439882c518828c2),(178,p 0x653252822318a24418818c2)] ?_
  decide +kernel

theorem step251474 : Forces 13 101 12 [2,6,0,1,0,10,9,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251475 : Forces 13 101 12 [2,6,11,1,0,10,9,5,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step251476 : Forces 13 101 12 [2,6,0,1,11,10,9,5,0,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step251477 : Forces 13 101 12 [2,6,0,1,0,10,9,5,11,0,4,3] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step347972 : Forces 13 101 13 [2,6,0,1,0,10,9,5,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347973 : Forces 13 101 13 [2,6,12,1,0,10,9,5,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step347974 : Forces 13 101 13 [2,6,0,1,12,10,9,5,0,11,4,3] [] Required := by
  refine priced 20 [(1,p 0xc98940b49c4a4c34618828c2),(1,p 0x64a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step347975 : Forces 13 101 13 [2,6,0,1,0,10,9,5,12,11,4,3] [] Required := by
  refine priced 10001 [(714,p 0x2241482c518828c2),(715,p 0x1a294824418818c2)] ?_
  decide +kernel

theorem step251478 : Forces 13 101 12 [2,6,0,1,0,10,9,5,0,11,4,3] [] Required := by
  refine splitGap ?_ step347972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347973⟩, True.intro⟩, step347974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164412 : Forces 13 101 11 [2,6,0,1,0,10,9,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step251474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251475⟩, True.intro⟩, step251476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251477⟩, step251478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164413 : Forces 13 101 11 [2,6,0,1,0,0,9,5,10,0,4,3] [] Required := by
  refine priced 10003 [(667,p 0x19314918a40a51c9a2414834518828c2),(333,p 0xc98a48b52099a31482c418820c2),(167,p 0x64a524896294824418820c2)] ?_
  decide +kernel

theorem step164414 : Forces 13 101 11 [2,6,0,1,0,0,9,5,0,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step98435 : Forces 13 101 10 [2,6,0,1,0,0,9,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step164409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164410⟩, True.intro⟩, step164411⟩, step164412⟩, True.intro⟩, True.intro⟩, step164413⟩, step164414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98436 : Forces 13 101 10 [2,6,0,1,0,0,0,5,9,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699e39482c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step164415 : Forces 13 101 11 [2,6,0,1,0,0,0,5,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step164416 : Forces 13 101 11 [2,6,10,1,0,0,0,5,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step164417 : Forces 13 101 11 [2,6,0,1,10,0,0,5,0,9,4,3] [] Required := by
  refine priced 10003 [(526,p 0xc989415447314398834518828c2),(527,p 0xc96941344731439882c518828c2),(526,p 0x25291e318c),(1579,p 0x1e318c)] ?_
  decide +kernel

theorem step251479 : Forces 13 101 12 [2,6,0,1,0,10,0,5,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251480 : Forces 13 101 12 [2,6,11,1,0,10,0,5,0,9,4,3] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992731118a40c51862882942),(65,p 0xc96941320e61a2948),(850,p 0xa92941120e61a2948),(1830,p 0x992940839c314a)] ?_
  decide +kernel

theorem step251481 : Forces 13 101 12 [2,6,0,1,11,10,0,5,0,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step251482 : Forces 13 101 12 [2,6,0,1,0,10,11,5,0,9,4,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step251483 : Forces 13 101 12 [2,6,0,1,0,10,0,5,11,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step164418 : Forces 13 101 11 [2,6,0,1,0,10,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step251479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251480⟩, True.intro⟩, step251481⟩, True.intro⟩, step251482⟩, True.intro⟩, step251483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251484 : Forces 13 101 12 [2,6,0,1,0,0,10,5,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251485 : Forces 13 101 12 [2,6,11,1,0,0,10,5,0,9,4,3] [] Required := by
  refine priced 3 [(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step251486 : Forces 13 101 12 [2,6,0,1,11,0,10,5,0,9,4,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step347976 : Forces 13 101 13 [2,6,0,1,0,11,10,5,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347977 : Forces 13 101 13 [2,6,12,1,0,11,10,5,0,9,4,3] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step347978 : Forces 13 101 13 [2,6,0,1,12,11,10,5,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step347979 : Forces 13 101 13 [2,6,0,1,0,11,10,5,12,9,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step251487 : Forces 13 101 12 [2,6,0,1,0,11,10,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step347976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347977⟩, True.intro⟩, step347978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251488 : Forces 13 101 12 [2,6,0,1,0,0,10,5,11,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step164419 : Forces 13 101 11 [2,6,0,1,0,0,10,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step251484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251485⟩, True.intro⟩, step251486⟩, step251487⟩, True.intro⟩, True.intro⟩, step251488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164420 : Forces 13 101 11 [2,6,0,1,0,0,0,5,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step98437 : Forces 13 101 10 [2,6,0,1,0,0,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step164415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164416⟩, True.intro⟩, step164417⟩, step164418⟩, step164419⟩, True.intro⟩, step164420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48134 : Forces 13 101 9 [2,6,0,1,0,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step98431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98432⟩, True.intro⟩, step98433⟩, step98434⟩, step98435⟩, True.intro⟩, step98436⟩, step98437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21035 : Forces 13 101 8 [2,6,0,1,0,0,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step48134
  decide +kernel

theorem step9513 : Forces 13 101 7 [2,6,0,1,0,0,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21035
  decide +kernel

theorem step9514 : Forces 13 101 7 [2,0,6,1,0,0,0,5,0,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9515 : Forces 13 101 7 [2,0,0,1,6,0,0,5,0,0,4,3] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9516 : Forces 13 101 7 [2,0,0,1,0,6,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(667,p 0x65931282a49cc4482906962082),(666,p 0x65725282241cc3462904922082),(1334,p 0x1084)] ?_
  decide +kernel

theorem step9517 : Forces 13 101 7 [2,0,0,1,0,0,6,5,0,0,4,3] [] Required := by
  refine priced 10003 [(667,p 0x65931281893934482907962882),(666,p 0x3299294112c529048e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step9518 : Forces 13 101 7 [2,0,0,1,0,0,0,5,6,0,4,3] [] Required := by
  refine priced 10000 [(889,p 0x64c52462904d34472905962882),(222,p 0x64c52462904d33462905922082),(222,p 0x631848a1082)] ?_
  decide +kernel

theorem step9519 : Forces 13 101 7 [2,0,0,1,0,0,0,5,0,6,4,3] [] Required := by
  refine priced 10004 [(538,p 0x3262505d34482906962882),(484,p 0x325a504513462905922082),(53,p 0x2a4a504513462904922082),(162,p 0x44f2c529048a1082),(295,p 0x44d2c529048a1082),(162,p 0x1118c60a1082),(618,p 0x18c60a1082)] ?_
  decide +kernel

theorem step3679 : Forces 13 101 6 [2,0,0,1,0,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step9512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9513⟩, step9514⟩, True.intro⟩, step9515⟩, step9516⟩, step9517⟩, True.intro⟩, step9518⟩, step9519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3680 : Forces 13 101 6 [2,0,0,1,0,0,0,0,5,0,4,3] [] Required := by
  refine priced 16 [(1,p 0xc98a4974d33c72905962882),(1,p 0xc98a4974d33c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step3681 : Forces 13 101 6 [2,0,0,1,0,0,0,0,0,5,4,3] [] Required := by
  refine priced 10000 [(185,p 0x6595513c72906962882),(185,p 0x6594d13c72906962082),(186,p 0x6594d13c72905962082),(555,p 0x6574d13c72905922082),(185,p 0x4d144f2c529048a1082),(185,p 0x4d13cf2c529048a1082),(186,p 0x113cf2c529048a1082),(740,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step46 : Forces 13 101 3 [0,2,0,1,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10004 [(455,p 0x1965965955344829058a310b),(227,p 0x196596554d13c729058a3109),(227,p 0x196596554d13c72904883109),(455,p 0x196595d34513462904883109),(1363,p 0xc96b585),(1364,p 0x18c603)] ?_
  decide +kernel

theorem step47 : Forces 13 101 3 [0,0,2,1,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0x196596594d344729029462cb),(1,p 0xcb2cb29a689e3148249),(1,p 0xcb2ca69a279a29481c7),(6,p 0x18c603)] ?_
  decide +kernel

theorem step48 : Forces 13 101 3 [0,0,0,1,2,0,0,0,0,0,0,0] [] Required := by
  refine priced 100 [(1,p 0x196596594d320c510620f3cb),(8,p 0x196596594d320c50e620b2cb),(1,p 0x196596534d120c50e620b2cb),(1,p 0x196596514511cc50c6209249),(46,p 0x18c603)] ?_
  decide +kernel

theorem step49 : Forces 13 101 3 [0,0,0,1,0,2,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(208,p 0x196596595cb398890520d34d),(209,p 0x196596594c9398890520d34d),(833,p 0x196596534c839878c5209249),(139,p 0x1964c5284210145),(278,p 0x64c5ac4210145),(3333,p 0x18c603)] ?_
  decide +kernel

theorem step50 : Forces 13 101 3 [0,0,0,1,0,0,2,0,0,0,0,0] [] Required := by
  refine priced 10000 [(224,p 0x19659659310726890520b2cb),(289,p 0x19659655250722890520b2cb),(833,p 0x1965965325072278c5209249),(64,p 0x196594d121071e58a5209249),(32,p 0xcb2629444841c6962948145),(96,p 0x19316b22420e145),(129,p 0x3262d6145),(3333,p 0x18c603)] ?_
  decide +kernel

theorem step51 : Forces 13 101 3 [0,0,0,1,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 10001 [(268,p 0x1965964c4a0caa890520d2cb),(17,p 0x1965964c4a09a688e520d2cb),(453,p 0x1965964c4a09a688e520b2cb),(17,p 0x1965964c4a08a278c520b2cb),(470,p 0x196595494a08a268c5209249),(25,p 0x1964c52889a58a5209245),(59,p 0x1964c528318c145),(4178,p 0x18c603)] ?_
  decide +kernel

theorem step52 : Forces 13 101 3 [0,0,0,1,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10000 [(667,p 0x196593149329a688e520b2cb),(666,p 0x196593149269a278c5209249),(4000,p 0x18c603)] ?_
  decide +kernel

theorem step53 : Forces 13 101 3 [0,0,0,1,0,0,0,0,0,2,0,0] [] Required := by
  refine priced 10002 [(27,p 0x1964c5a8cb2caa890520d34d),(274,p 0x1964c5a8cb2caa890520d2cb),(28,p 0x1964c5a8cb2baa890520d2cb),(123,p 0x1964c5a8cb2aa278e520b2c9),(164,p 0x1964c5a8caa9a278e520b2c9),(329,p 0x1964c5a8caa8a278e520b2c9),(165,p 0x1964c5a8ca68a278c5209249),(123,p 0x1964c5a8aa28a258a5209249),(329,p 0x32c98b508420318c145),(616,p 0x6318143),(2836,p 0x18c603)] ?_
  decide +kernel

theorem step54 : Forces 13 101 3 [0,0,0,1,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x19318b32cb2ba6890520d2cb),(117,p 0x19318b32cae9a278e520b2c9),(118,p 0x19318b32ca69a278e520b249),(118,p 0x19318b32ca69a278c5209249),(117,p 0x19318b32ca68a278c5209249),(353,p 0x19318b32ba68a268c5209249),(1177,p 0x326316143),(2353,p 0x18c603)] ?_
  decide +kernel

theorem step291 : Forces 13 101 4 [0,0,0,1,0,0,0,0,0,0,0,2] [3] Required := by
  refine priced 18 [(1,p 0xcb2cb29a688e520b2cb),(1,p 0xcb2ca69a278c5209249),(1,p 0xcb29a689e68a52071c7),(6,p 0x3)] ?_
  decide +kernel

theorem step1212 : Forces 13 101 5 [3,0,0,1,0,0,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594d34472905962882),(1,p 0x6596534d13c62904922082),(1,p 0x6594d344f34529038e1882)] ?_
  decide +kernel

theorem step3682 : Forces 13 101 6 [3,4,0,1,0,0,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step3683 : Forces 13 101 6 [3,4,5,1,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x196596534d11ca40a51852882942),(1,p 0x32cb29a689e3148),(1,p 0x32ca69a279a2948)] ?_
  decide +kernel

theorem step3684 : Forces 13 101 6 [3,4,0,1,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(297,p 0x196596534c8314418834518828c2),(446,p 0x196596534c831439882c518828c2),(298,p 0x1965955344831439882c518828c2),(37,p 0x196595533c731439882c518828c2),(112,p 0x65929291e318c)] ?_
  decide +kernel

theorem step9520 : Forces 13 101 7 [3,4,0,1,0,5,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step9521 : Forces 13 101 7 [3,4,6,1,0,5,0,0,0,0,0,2] [] Required := by
  refine collision 0 2 2 4 7 ?_
  decide +kernel

theorem step9522 : Forces 13 101 7 [3,4,0,1,6,5,0,0,0,0,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9523 : Forces 13 101 7 [3,4,0,1,0,5,6,0,0,0,0,2] [] Required := by
  refine priced 10000 [(476,p 0xcb2caa4a0e25062241482c418820c2),(159,p 0xcb2ca64a0e21061e394824418820c2),(794,p 0xcb2ca64a0e21061e314824418820c2),(158,p 0xcb2aa6420e21061e314824418820c2),(318,p 0x64a5284210)] ?_
  decide +kernel

theorem step9524 : Forces 13 101 7 [3,4,0,1,0,5,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c98941528e622414834618830c2),(267,p 0xcb2c98941528e622414834518820c2),(200,p 0xcb2c94941324e61a314824418820c2),(400,p 0xcb2a92941120e61a314824418820c2),(400,p 0x2e5294),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step9525 : Forces 13 101 7 [3,4,0,1,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 9996 [(588,p 0xcb262925d524e61e39482c518828c2),(588,p 0xcb262925d324e61e39482c518820c2),(589,p 0x5ad6)] ?_
  decide +kernel

theorem step9526 : Forces 13 101 7 [3,4,0,1,0,5,0,0,0,6,0,2] [] Required := by
  refine priced 10001 [(117,p 0xc98b51965728e622414834618830c2),(526,p 0xc98b51955320e61e39482c418820c2),(117,p 0xc98b51955320e61e394824418820c2),(527,p 0xc98b51955120e61e394824418820c2),(58,p 0xc98b51755120e61e394824418820c2),(59,p 0xc98b51755120e61a314824418820c2),(58,p 0xc98b5174d120e61a314824418820c2),(1053,p 0xb5ac4210)] ?_
  decide +kernel

theorem step98438 : Forces 13 101 10 [3,4,0,1,0,5,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98439 : Forces 13 101 10 [3,4,9,1,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step98440 : Forces 13 101 10 [3,4,0,1,9,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step164421 : Forces 13 101 11 [3,4,0,1,0,5,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164422 : Forces 13 101 11 [3,4,10,1,0,5,9,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step164423 : Forces 13 101 11 [3,4,0,1,10,5,9,0,0,0,6,2] [] Required := by
  refine priced 10002 [(385,p 0x196572507128308414420834618830c2),(384,p 0x6594c941c420c2c518820c2),(385,p 0x6574c841c420c24418820c2),(2692,p 0xaa64210)] ?_
  decide +kernel

theorem step251489 : Forces 13 101 12 [3,4,0,1,0,5,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251490 : Forces 13 101 12 [3,4,11,1,0,5,9,10,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step251491 : Forces 13 101 12 [3,4,0,1,11,5,9,10,0,0,6,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251492 : Forces 13 101 12 [3,4,0,1,0,5,9,10,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step251493 : Forces 13 101 12 [3,4,0,1,0,5,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step164424 : Forces 13 101 11 [3,4,0,1,0,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step251489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251490⟩, True.intro⟩, step251491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251492⟩, step251493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164425 : Forces 13 101 11 [3,4,0,1,0,5,9,0,10,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step164426 : Forces 13 101 11 [3,4,0,1,0,5,9,0,0,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e394824418820c2),(834,p 0xca6420e21061e394824418820c2)] ?_
  decide +kernel

theorem step98441 : Forces 13 101 10 [3,4,0,1,0,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step164421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164422⟩, True.intro⟩, step164423⟩, True.intro⟩, True.intro⟩, step164424⟩, step164425⟩, step164426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164427 : Forces 13 101 11 [3,4,0,1,0,5,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164428 : Forces 13 101 11 [3,4,10,1,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164429 : Forces 13 101 11 [3,4,0,1,10,5,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251494 : Forces 13 101 12 [3,4,0,1,0,5,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251495 : Forces 13 101 12 [3,4,11,1,0,5,10,9,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step251496 : Forces 13 101 12 [3,4,0,1,11,5,10,9,0,0,6,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251497 : Forces 13 101 12 [3,4,0,1,0,5,10,9,11,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step251498 : Forces 13 101 12 [3,4,0,1,0,5,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step164430 : Forces 13 101 11 [3,4,0,1,0,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step251494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251495⟩, True.intro⟩, step251496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251497⟩, step251498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251499 : Forces 13 101 12 [3,4,0,1,0,5,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251500 : Forces 13 101 12 [3,4,11,1,0,5,0,9,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step251501 : Forces 13 101 12 [3,4,0,1,11,5,0,9,10,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step251502 : Forces 13 101 12 [3,4,0,1,0,5,11,9,10,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step251503 : Forces 13 101 12 [3,4,0,1,0,5,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164431 : Forces 13 101 11 [3,4,0,1,0,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step251499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251500⟩, True.intro⟩, step251501⟩, True.intro⟩, step251502⟩, True.intro⟩, True.intro⟩, step251503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251504 : Forces 13 101 12 [3,4,0,1,0,5,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251505 : Forces 13 101 12 [3,4,11,1,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step251506 : Forces 13 101 12 [3,4,0,1,11,5,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step251507 : Forces 13 101 12 [3,4,0,1,0,5,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step251508 : Forces 13 101 12 [3,4,0,1,0,5,0,9,11,10,6,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164432 : Forces 13 101 11 [3,4,0,1,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step251504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251505⟩, True.intro⟩, step251506⟩, True.intro⟩, step251507⟩, True.intro⟩, step251508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98442 : Forces 13 101 10 [3,4,0,1,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step164427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164428⟩, True.intro⟩, step164429⟩, True.intro⟩, step164430⟩, True.intro⟩, step164431⟩, step164432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98443 : Forces 13 101 10 [3,4,0,1,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x32629265324e61e394834518820c2),(1,p 0x32629255324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164433 : Forces 13 101 11 [3,4,0,1,0,5,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164434 : Forces 13 101 11 [3,4,10,1,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step164435 : Forces 13 101 11 [3,4,0,1,10,5,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step164436 : Forces 13 101 11 [3,4,0,1,0,5,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step251509 : Forces 13 101 12 [3,4,0,1,0,5,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251510 : Forces 13 101 12 [3,4,11,1,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step251511 : Forces 13 101 12 [3,4,0,1,11,5,0,10,0,9,6,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step347980 : Forces 13 101 13 [3,4,0,1,0,5,11,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347981 : Forces 13 101 13 [3,4,12,1,0,5,11,10,0,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step347982 : Forces 13 101 13 [3,4,0,1,12,5,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step347983 : Forces 13 101 13 [3,4,0,1,0,5,11,10,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step251512 : Forces 13 101 12 [3,4,0,1,0,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step347980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347981⟩, True.intro⟩, step347982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251513 : Forces 13 101 12 [3,4,0,1,0,5,0,10,11,9,6,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164437 : Forces 13 101 11 [3,4,0,1,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step251509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251510⟩, True.intro⟩, step251511⟩, True.intro⟩, step251512⟩, True.intro⟩, step251513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164438 : Forces 13 101 11 [3,4,0,1,0,5,0,0,10,9,6,2] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step98444 : Forces 13 101 10 [3,4,0,1,0,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step164433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164434⟩, True.intro⟩, step164435⟩, True.intro⟩, step164436⟩, step164437⟩, step164438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48135 : Forces 13 101 9 [3,4,0,1,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step98438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98439⟩, True.intro⟩, step98440⟩, True.intro⟩, step98441⟩, step98442⟩, step98443⟩, step98444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21036 : Forces 13 101 8 [3,4,0,1,0,5,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48135
  decide +kernel

theorem step9527 : Forces 13 101 7 [3,4,0,1,0,5,0,0,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21036
  decide +kernel

theorem step3685 : Forces 13 101 6 [3,4,0,1,0,5,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9521⟩, True.intro⟩, step9522⟩, True.intro⟩, step9523⟩, step9524⟩, step9525⟩, step9526⟩, step9527⟩, True.intro⟩
  decide +kernel

end Pure13L101
