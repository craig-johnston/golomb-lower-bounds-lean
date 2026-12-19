import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25570 : Forces 14 118 11 [1,6,0,9,0,0,4,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25571 : Forces 14 118 11 [1,6,10,9,0,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step25572 : Forces 14 118 11 [1,6,0,9,10,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 10000 [(847,p 0x6db35492a520e4c831439882c518828c2),(170,p 0x6db31492a4a0e4c831439882c518828c2),(169,p 0xd94a51325071e318a24318818c2),(170,p 0xd5ac890838731818c6)] ?_
  decide +kernel

theorem step47387 : Forces 14 118 12 [1,6,0,9,0,10,4,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step47388 : Forces 14 118 12 [1,6,11,9,0,10,4,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa49529071283111ca40a51852882942),(715,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step47389 : Forces 14 118 12 [1,6,0,9,11,10,4,0,8,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47390 : Forces 14 118 12 [1,6,0,9,0,10,4,11,8,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47391 : Forces 14 118 12 [1,6,0,9,0,10,4,0,8,11,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step85783 : Forces 14 118 13 [1,6,0,9,0,10,4,0,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85784 : Forces 14 118 13 [1,6,12,9,0,10,4,0,8,0,11,2,3] [] Required := by
  refine priced 5 [(1,p 0x1b2949264a0e21061e3148)] ?_
  decide +kernel

theorem step173593 : Forces 14 118 16 [1,6,0,9,12,10,4,0,8,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173594 : Forces 14 118 16 [1,6,15,9,12,10,4,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step184879 : Forces 14 118 18 [1,6,0,9,12,10,4,15,8,0,11,2,3] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184880 : Forces 14 118 18 [1,6,17,9,12,10,4,15,8,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 23 ?_
  decide +kernel

theorem step184881 : Forces 14 118 18 [1,6,0,9,12,10,4,15,8,17,11,2,3] [] Required := by
  refine collision 4 8 8 13 41 ?_
  decide +kernel

theorem step180641 : Forces 14 118 17 [1,6,0,9,12,10,4,15,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step184879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173595 : Forces 14 118 16 [1,6,0,9,12,10,4,15,8,0,11,2,3] [] Required := by
  refine advance 10 13 ?_ step180641
  decide +kernel

theorem step173596 : Forces 14 118 16 [1,6,0,9,12,10,4,0,8,15,11,2,3] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step160481 : Forces 14 118 15 [1,6,0,9,12,10,4,0,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step173593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173595⟩, True.intro⟩, step173596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132461 : Forces 14 118 14 [1,6,0,9,12,10,4,0,8,0,11,2,3] [] Required := by
  refine advance 5 7 ?_ step160481
  decide +kernel

theorem step85785 : Forces 14 118 13 [1,6,0,9,12,10,4,0,8,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132461
  decide +kernel

theorem step85786 : Forces 14 118 13 [1,6,0,9,0,10,4,12,8,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step85787 : Forces 14 118 13 [1,6,0,9,0,10,4,0,8,12,11,2,3] [] Required := by
  refine priced 10000 [(667,p 0x2a4a0e25062239482c418820c2),(666,p 0x264a0e21061e314824418820c2),(1334,p 0x10840529418c6)] ?_
  decide +kernel

theorem step47392 : Forces 14 118 12 [1,6,0,9,0,10,4,0,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step85783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85784⟩, True.intro⟩, step85785⟩, True.intro⟩, True.intro⟩, step85786⟩, True.intro⟩, step85787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25573 : Forces 14 118 11 [1,6,0,9,0,10,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47388⟩, True.intro⟩, step47389⟩, True.intro⟩, True.intro⟩, step47390⟩, True.intro⟩, step47391⟩, step47392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47393 : Forces 14 118 12 [1,6,0,9,0,0,4,10,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47394 : Forces 14 118 12 [1,6,11,9,0,0,4,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step47395 : Forces 14 118 12 [1,6,0,9,11,0,4,10,8,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x36d9aa48a520528e4c831439882c518828c2),(477,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step47396 : Forces 14 118 12 [1,6,0,9,0,11,4,10,8,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47397 : Forces 14 118 12 [1,6,0,9,0,0,4,10,8,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab50d5a49a239482c518828c2),(666,p 0x6cd5a889e314824418820c2)] ?_
  decide +kernel

theorem step47398 : Forces 14 118 12 [1,6,0,9,0,0,4,10,8,0,11,2,3] [] Required := by
  refine priced 9998 [(833,p 0x1b354914a40a51c9a239482c518828c2),(417,p 0x54a524796294824318818c2),(833,p 0x52943c529418c6)] ?_
  decide +kernel

theorem step25574 : Forces 14 118 11 [1,6,0,9,0,0,4,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47394⟩, True.intro⟩, step47395⟩, step47396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47397⟩, step47398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25575 : Forces 14 118 11 [1,6,0,9,0,0,4,0,8,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step47399 : Forces 14 118 12 [1,6,0,9,0,0,4,0,8,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step47400 : Forces 14 118 12 [1,6,11,9,0,0,4,0,8,0,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4d11ca40a51852882942),(715,p 0x3252924c941c89e2948)] ?_
  decide +kernel

theorem step132462 : Forces 14 118 14 [1,6,0,9,11,0,4,0,8,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step132463 : Forces 14 118 14 [1,6,13,9,11,0,4,0,8,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step160482 : Forces 14 118 15 [1,6,0,9,11,13,4,0,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160483 : Forces 14 118 15 [1,6,14,9,11,13,4,0,8,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step180642 : Forces 14 118 17 [1,6,0,9,11,13,4,14,8,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180643 : Forces 14 118 17 [1,6,16,9,11,13,4,14,8,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step180644 : Forces 14 118 17 [1,6,0,9,11,13,4,14,8,16,10,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step173597 : Forces 14 118 16 [1,6,0,9,11,13,4,14,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step180642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160484 : Forces 14 118 15 [1,6,0,9,11,13,4,14,8,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173597
  decide +kernel

theorem step160485 : Forces 14 118 15 [1,6,0,9,11,13,4,0,8,14,10,2,3] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step132464 : Forces 14 118 14 [1,6,0,9,11,13,4,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step160482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160484⟩, True.intro⟩, step160485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160486 : Forces 14 118 15 [1,6,0,9,11,0,4,13,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160487 : Forces 14 118 15 [1,6,14,9,11,0,4,13,8,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step160488 : Forces 14 118 15 [1,6,0,9,11,14,4,13,8,0,10,2,3] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step160489 : Forces 14 118 15 [1,6,0,9,11,0,4,13,8,14,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step132465 : Forces 14 118 14 [1,6,0,9,11,0,4,13,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step160486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160487⟩, True.intro⟩, True.intro⟩, step160488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132466 : Forces 14 118 14 [1,6,0,9,11,0,4,0,8,13,10,2,3] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step85788 : Forces 14 118 13 [1,6,0,9,11,0,4,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step132462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132463⟩, True.intro⟩, True.intro⟩, step132464⟩, True.intro⟩, step132465⟩, True.intro⟩, step132466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47401 : Forces 14 118 12 [1,6,0,9,11,0,4,0,8,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85788
  decide +kernel

theorem step47402 : Forces 14 118 12 [1,6,0,9,0,11,4,0,8,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step47403 : Forces 14 118 12 [1,6,0,9,0,0,4,11,8,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47404 : Forces 14 118 12 [1,6,0,9,0,0,4,0,8,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25576 : Forces 14 118 11 [1,6,0,9,0,0,4,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step47399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47400⟩, True.intro⟩, step47401⟩, step47402⟩, True.intro⟩, step47403⟩, True.intro⟩, step47404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13407 : Forces 14 118 10 [1,6,0,9,0,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25571⟩, True.intro⟩, step25572⟩, step25573⟩, True.intro⟩, step25574⟩, True.intro⟩, step25575⟩, step25576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25577 : Forces 14 118 11 [1,6,0,0,9,0,4,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step47405 : Forces 14 118 12 [1,6,10,0,9,0,4,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47406 : Forces 14 118 12 [1,6,10,11,9,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step85789 : Forces 14 118 13 [1,6,10,0,9,11,4,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step85790 : Forces 14 118 13 [1,6,10,12,9,11,4,0,8,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step85791 : Forces 14 118 13 [1,6,10,0,9,11,4,12,8,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step85792 : Forces 14 118 13 [1,6,10,0,9,11,4,0,8,12,0,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step85793 : Forces 14 118 13 [1,6,10,0,9,11,4,0,8,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47407 : Forces 14 118 12 [1,6,10,0,9,11,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85791⟩, True.intro⟩, step85792⟩, step85793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85794 : Forces 14 118 13 [1,6,10,0,9,0,4,11,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85795 : Forces 14 118 13 [1,6,10,12,9,0,4,11,8,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa48a520528e4c83143988),(715,p 0x6d9294922398a)] ?_
  decide +kernel

theorem step85796 : Forces 14 118 13 [1,6,10,0,9,12,4,11,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85797 : Forces 14 118 13 [1,6,10,0,9,0,4,11,8,12,0,2,3] [] Required := by
  refine priced 10003 [(513,p 0x6cd5a86ad24c931478a41852082902),(513,p 0x6cd5a86ad24c831468a41852082902),(256,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step85798 : Forces 14 118 13 [1,6,10,0,9,0,4,11,8,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47408 : Forces 14 118 12 [1,6,10,0,9,0,4,11,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85795⟩, True.intro⟩, step85796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85797⟩, step85798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47409 : Forces 14 118 12 [1,6,10,0,9,0,4,0,8,11,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e4c831478a41852082902),(477,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step47410 : Forces 14 118 12 [1,6,10,0,9,0,4,0,8,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25578 : Forces 14 118 11 [1,6,10,0,9,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47406⟩, True.intro⟩, step47407⟩, True.intro⟩, step47408⟩, True.intro⟩, step47409⟩, step47410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25579 : Forces 14 118 11 [1,6,0,10,9,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 10000 [(847,p 0x6db35492a520e4c831439882c518828c2),(170,p 0x6db31492a4a0e4c831439882c518828c2),(169,p 0xd94a51325071e318a24318818c2),(170,p 0xd5ac890838731818c6)] ?_
  decide +kernel

theorem step47411 : Forces 14 118 12 [1,6,0,0,9,10,4,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step85799 : Forces 14 118 13 [1,6,11,0,9,10,4,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step85800 : Forces 14 118 13 [1,6,11,12,9,10,4,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step85801 : Forces 14 118 13 [1,6,11,0,9,10,4,12,8,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x6ca5282108),(833,p 0x5294)] ?_
  decide +kernel

theorem step85802 : Forces 14 118 13 [1,6,11,0,9,10,4,0,8,12,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x1b356a1ab495290712830841478a41852082902),(477,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step85803 : Forces 14 118 13 [1,6,11,0,9,10,4,0,8,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47412 : Forces 14 118 12 [1,6,11,0,9,10,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85801⟩, True.intro⟩, step85802⟩, step85803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47413 : Forces 14 118 12 [1,6,0,11,9,10,4,0,8,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47414 : Forces 14 118 12 [1,6,0,0,9,10,4,11,8,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step47415 : Forces 14 118 12 [1,6,0,0,9,10,4,0,8,11,0,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step85804 : Forces 14 118 13 [1,6,0,0,9,10,4,0,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step85805 : Forces 14 118 13 [1,6,12,0,9,10,4,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step85806 : Forces 14 118 13 [1,6,0,12,9,10,4,0,8,0,11,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6cd524a9483894184a0a34518828c2),(339,p 0x6cd524a9483894184a0a2c518828c2),(339,p 0x6cd524a928389418420a2c518828c2),(169,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step85807 : Forces 14 118 13 [1,6,0,0,9,10,4,12,8,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step85808 : Forces 14 118 13 [1,6,0,0,9,10,4,0,8,12,11,2,3] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step47416 : Forces 14 118 12 [1,6,0,0,9,10,4,0,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step85804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85805⟩, step85806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85807⟩, True.intro⟩, step85808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25580 : Forces 14 118 11 [1,6,0,0,9,10,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47412⟩, step47413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47414⟩, True.intro⟩, step47415⟩, step47416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25581 : Forces 14 118 11 [1,6,0,0,9,0,4,10,8,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c990628f2c518828c2),(834,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step25582 : Forces 14 118 11 [1,6,0,0,9,0,4,0,8,10,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad254a41c990628f2c518828c2),(555,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step47417 : Forces 14 118 12 [1,6,0,0,9,0,4,0,8,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step132467 : Forces 14 118 14 [1,6,11,0,9,0,4,0,8,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step132468 : Forces 14 118 14 [1,6,11,13,9,0,4,0,8,0,10,2,3] [] Required := by
  refine priced 11 [(2,p 0xd94a49325071e398a),(1,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step132469 : Forces 14 118 14 [1,6,11,0,9,13,4,0,8,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step132470 : Forces 14 118 14 [1,6,11,0,9,0,4,13,8,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step132471 : Forces 14 118 14 [1,6,11,0,9,0,4,0,8,13,10,2,3] [] Required := by
  refine priced 10000 [(588,p 0x2a4a0e44731458a41852082102),(1177,p 0x1321071e398a2c420c2104),(1176,p 0x89083873182108)] ?_
  decide +kernel

theorem step85809 : Forces 14 118 13 [1,6,11,0,9,0,4,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step132467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132468⟩, True.intro⟩, step132469⟩, True.intro⟩, step132470⟩, True.intro⟩, step132471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47418 : Forces 14 118 12 [1,6,11,0,9,0,4,0,8,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85809
  decide +kernel

theorem step132472 : Forces 14 118 14 [1,6,0,11,9,0,4,0,8,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step132473 : Forces 14 118 14 [1,6,13,11,9,0,4,0,8,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step160490 : Forces 14 118 15 [1,6,0,11,9,13,4,0,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160491 : Forces 14 118 15 [1,6,14,11,9,13,4,0,8,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step160492 : Forces 14 118 15 [1,6,0,11,9,13,4,14,8,0,10,2,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step160493 : Forces 14 118 15 [1,6,0,11,9,13,4,0,8,14,10,2,3] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step132474 : Forces 14 118 14 [1,6,0,11,9,13,4,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step160490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160492⟩, True.intro⟩, step160493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160494 : Forces 14 118 15 [1,6,0,11,9,0,4,13,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160495 : Forces 14 118 15 [1,6,14,11,9,0,4,13,8,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step180645 : Forces 14 118 17 [1,6,0,11,9,14,4,13,8,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180646 : Forces 14 118 17 [1,6,16,11,9,14,4,13,8,0,10,2,3] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step180647 : Forces 14 118 17 [1,6,0,11,9,14,4,13,8,16,10,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step173598 : Forces 14 118 16 [1,6,0,11,9,14,4,13,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step180645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160496 : Forces 14 118 15 [1,6,0,11,9,14,4,13,8,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173598
  decide +kernel

theorem step160497 : Forces 14 118 15 [1,6,0,11,9,0,4,13,8,14,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step132475 : Forces 14 118 14 [1,6,0,11,9,0,4,13,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step160494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160495⟩, True.intro⟩, True.intro⟩, step160496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132476 : Forces 14 118 14 [1,6,0,11,9,0,4,0,8,13,10,2,3] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step85810 : Forces 14 118 13 [1,6,0,11,9,0,4,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step132472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132473⟩, True.intro⟩, True.intro⟩, step132474⟩, True.intro⟩, step132475⟩, True.intro⟩, step132476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47419 : Forces 14 118 12 [1,6,0,11,9,0,4,0,8,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85810
  decide +kernel

theorem step47420 : Forces 14 118 12 [1,6,0,0,9,11,4,0,8,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step47421 : Forces 14 118 12 [1,6,0,0,9,0,4,11,8,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47422 : Forces 14 118 12 [1,6,0,0,9,0,4,0,8,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25583 : Forces 14 118 11 [1,6,0,0,9,0,4,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step47417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47418⟩, step47419⟩, True.intro⟩, step47420⟩, True.intro⟩, step47421⟩, True.intro⟩, step47422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13408 : Forces 14 118 10 [1,6,0,0,9,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25578⟩, step25579⟩, True.intro⟩, step25580⟩, True.intro⟩, step25581⟩, True.intro⟩, step25582⟩, step25583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25584 : Forces 14 118 11 [1,6,0,0,0,9,4,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step47423 : Forces 14 118 12 [1,6,10,0,0,9,4,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step85811 : Forces 14 118 13 [1,6,10,11,0,9,4,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85812 : Forces 14 118 13 [1,6,10,11,12,9,4,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step85813 : Forces 14 118 13 [1,6,10,11,0,9,4,12,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step160498 : Forces 14 118 15 [1,6,10,11,0,9,4,0,8,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160499 : Forces 14 118 15 [1,6,10,11,14,9,4,0,8,12,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step160500 : Forces 14 118 15 [1,6,10,11,0,9,4,14,8,12,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step160501 : Forces 14 118 15 [1,6,10,11,0,9,4,0,8,12,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132477 : Forces 14 118 14 [1,6,10,11,0,9,4,0,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step160498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160499⟩, True.intro⟩, True.intro⟩, step160500⟩, True.intro⟩, True.intro⟩, step160501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85814 : Forces 14 118 13 [1,6,10,11,0,9,4,0,8,12,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132477
  decide +kernel

theorem step85815 : Forces 14 118 13 [1,6,10,11,0,9,4,0,8,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47424 : Forces 14 118 12 [1,6,10,11,0,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85812⟩, True.intro⟩, True.intro⟩, step85813⟩, True.intro⟩, step85814⟩, step85815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85816 : Forces 14 118 13 [1,6,10,0,11,9,4,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step85817 : Forces 14 118 13 [1,6,10,12,11,9,4,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(133,p 0x1b6cd524a94838a4184a0a),(400,p 0x1b6cd524a948389418420a),(134,p 0xdb66a9254941c4a0c),(666,p 0xdb652924c941c4a0c)] ?_
  decide +kernel

theorem step85818 : Forces 14 118 13 [1,6,10,0,11,9,4,12,8,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step85819 : Forces 14 118 13 [1,6,10,0,11,9,4,0,8,12,0,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step85820 : Forces 14 118 13 [1,6,10,0,11,9,4,0,8,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47425 : Forces 14 118 12 [1,6,10,0,11,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85818⟩, True.intro⟩, step85819⟩, step85820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47426 : Forces 14 118 12 [1,6,10,0,0,9,4,11,8,0,0,2,3] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48c520528e29462678e41862083102),(357,p 0xdb2529229481e68841842082102),(1429,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step85821 : Forces 14 118 13 [1,6,10,0,0,9,4,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85822 : Forces 14 118 13 [1,6,10,12,0,9,4,0,8,11,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0x1b356a1ab49529071283111ca40a51852882942),(385,p 0x6cd5a862d254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step160502 : Forces 14 118 15 [1,6,10,0,12,9,4,0,8,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step160503 : Forces 14 118 15 [1,6,10,14,12,9,4,0,8,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step160504 : Forces 14 118 15 [1,6,10,0,12,9,4,14,8,11,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0xd9ab50d5a478c41852082902),(1539,p 0xc5ac2108)] ?_
  decide +kernel

theorem step160505 : Forces 14 118 15 [1,6,10,0,12,9,4,0,8,11,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step132478 : Forces 14 118 14 [1,6,10,0,12,9,4,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step160502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160504⟩, True.intro⟩, True.intro⟩, step160505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85823 : Forces 14 118 13 [1,6,10,0,12,9,4,0,8,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132478
  decide +kernel

theorem step85824 : Forces 14 118 13 [1,6,10,0,0,9,4,12,8,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step85825 : Forces 14 118 13 [1,6,10,0,0,9,4,0,8,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47427 : Forces 14 118 12 [1,6,10,0,0,9,4,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step85821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85822⟩, step85823⟩, True.intro⟩, True.intro⟩, step85824⟩, True.intro⟩, True.intro⟩, step85825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47428 : Forces 14 118 12 [1,6,10,0,0,9,4,0,8,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25585 : Forces 14 118 11 [1,6,10,0,0,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47424⟩, step47425⟩, True.intro⟩, True.intro⟩, step47426⟩, True.intro⟩, step47427⟩, step47428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47429 : Forces 14 118 12 [1,6,0,10,0,9,4,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85826 : Forces 14 118 13 [1,6,11,10,0,9,4,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85827 : Forces 14 118 13 [1,6,11,10,12,9,4,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step85828 : Forces 14 118 13 [1,6,11,10,0,9,4,12,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6d529491a2948)] ?_
  decide +kernel

theorem step85829 : Forces 14 118 13 [1,6,11,10,0,9,4,0,8,12,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0x1b356a1ab49529071283111ca40a51852882942),(385,p 0x6cd5a862d254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step85830 : Forces 14 118 13 [1,6,11,10,0,9,4,0,8,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47430 : Forces 14 118 12 [1,6,11,10,0,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85827⟩, True.intro⟩, True.intro⟩, step85828⟩, True.intro⟩, step85829⟩, step85830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47431 : Forces 14 118 12 [1,6,0,10,11,9,4,0,8,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47432 : Forces 14 118 12 [1,6,0,10,0,9,4,11,8,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47433 : Forces 14 118 12 [1,6,0,10,0,9,4,0,8,11,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step47434 : Forces 14 118 12 [1,6,0,10,0,9,4,0,8,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25586 : Forces 14 118 11 [1,6,0,10,0,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47430⟩, True.intro⟩, step47431⟩, True.intro⟩, True.intro⟩, step47432⟩, True.intro⟩, step47433⟩, step47434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47435 : Forces 14 118 12 [1,6,0,0,10,9,4,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step85831 : Forces 14 118 13 [1,6,11,0,10,9,4,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step85832 : Forces 14 118 13 [1,6,11,12,10,9,4,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step85833 : Forces 14 118 13 [1,6,11,0,10,9,4,12,8,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x6ca5282108),(833,p 0x5294)] ?_
  decide +kernel

theorem step85834 : Forces 14 118 13 [1,6,11,0,10,9,4,0,8,12,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x1b356a1ab495290712830841478a41852082902),(477,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step85835 : Forces 14 118 13 [1,6,11,0,10,9,4,0,8,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47436 : Forces 14 118 12 [1,6,11,0,10,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85833⟩, True.intro⟩, step85834⟩, step85835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47437 : Forces 14 118 12 [1,6,0,11,10,9,4,0,8,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47438 : Forces 14 118 12 [1,6,0,0,10,9,4,11,8,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step47439 : Forces 14 118 12 [1,6,0,0,10,9,4,0,8,11,0,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step47440 : Forces 14 118 12 [1,6,0,0,10,9,4,0,8,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25587 : Forces 14 118 11 [1,6,0,0,10,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47436⟩, step47437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47438⟩, True.intro⟩, step47439⟩, step47440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25588 : Forces 14 118 11 [1,6,0,0,0,9,4,10,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25589 : Forces 14 118 11 [1,6,0,0,0,9,4,0,8,10,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step25590 : Forces 14 118 11 [1,6,0,0,0,9,4,0,8,0,10,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366a9254941c4a0c44f2c418820c2),(357,p 0x366a9254941c4a0c3cd24418820c2),(358,p 0xa52842103491c318818c2),(1428,p 0x842059218c6),(357,p 0x59218c6)] ?_
  decide +kernel

theorem step13409 : Forces 14 118 10 [1,6,0,0,0,9,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25585⟩, step25586⟩, step25587⟩, True.intro⟩, True.intro⟩, step25588⟩, True.intro⟩, step25589⟩, step25590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25591 : Forces 14 118 11 [1,6,0,0,0,0,4,9,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step25592 : Forces 14 118 11 [1,6,10,0,0,0,4,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step47441 : Forces 14 118 12 [1,6,0,10,0,0,4,9,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47442 : Forces 14 118 12 [1,6,11,10,0,0,4,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step47443 : Forces 14 118 12 [1,6,0,10,11,0,4,9,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step47444 : Forces 14 118 12 [1,6,0,10,0,11,4,9,8,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47445 : Forces 14 118 12 [1,6,0,10,0,0,4,9,8,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab50d5a49a239482c518828c2),(666,p 0x6cd5a889e314824418820c2)] ?_
  decide +kernel

theorem step47446 : Forces 14 118 12 [1,6,0,10,0,0,4,9,8,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25593 : Forces 14 118 11 [1,6,0,10,0,0,4,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47442⟩, True.intro⟩, step47443⟩, step47444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47445⟩, step47446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25594 : Forces 14 118 11 [1,6,0,0,10,0,4,9,8,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c990628f2c518828c2),(834,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step25595 : Forces 14 118 11 [1,6,0,0,0,10,4,9,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25596 : Forces 14 118 11 [1,6,0,0,0,0,4,9,8,10,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab49344f2c518828c2),(357,p 0xd98b5113cb24418820c2),(358,p 0xd98b5113cb24318818c2)] ?_
  decide +kernel

theorem step25597 : Forces 14 118 11 [1,6,0,0,0,0,4,9,8,0,10,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366a92354818a39344f2c518828c2),(527,p 0xa94a48f2cb24318818c2),(1052,p 0x294a1e59218c6),(2106,p 0x1a59218c6)] ?_
  decide +kernel

theorem step13410 : Forces 14 118 10 [1,6,0,0,0,0,4,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25592⟩, step25593⟩, step25594⟩, step25595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25596⟩, step25597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13411 : Forces 14 118 10 [1,6,0,0,0,0,4,0,8,9,0,2,3] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a9483954cf2c518828c2),(556,p 0xd9ab50d5a4a94839344f2c518828c2),(370,p 0xd9ab50d5a4a9483933cd2c418820c2),(185,p 0x34529418c6),(185,p 0x631818c6)] ?_
  decide +kernel

end Pure14L118
