import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35340 : Forces 13 101 9 [1,0,0,3,0,0,5,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step135122 : Forces 13 101 11 [1,8,0,3,0,0,5,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step135123 : Forces 13 101 11 [1,8,10,3,0,0,5,7,0,0,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x65525281293913452902946),(1428,p 0x653252812938f2c52902946)] ?_
  decide +kernel

theorem step211551 : Forces 13 101 12 [1,8,0,3,10,0,5,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step211552 : Forces 13 101 12 [1,8,11,3,10,0,5,7,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x195c94a04a4e4473143188),(1,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step418437 : Forces 13 101 15 [1,8,0,3,10,11,5,7,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step418438 : Forces 13 101 15 [1,8,14,3,10,11,5,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step418439 : Forces 13 101 15 [1,8,0,3,10,11,5,7,14,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step438594 : Forces 13 101 16 [1,8,0,3,10,11,5,7,0,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438595 : Forces 13 101 16 [1,8,15,3,10,11,5,7,0,14,4,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step438596 : Forces 13 101 16 [1,8,0,3,10,11,5,7,15,14,4,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step418440 : Forces 13 101 15 [1,8,0,3,10,11,5,7,0,14,4,2] [] Required := by
  refine splitGap ?_ step438594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377439 : Forces 13 101 14 [1,8,0,3,10,11,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step418437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418439⟩, step418440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304123 : Forces 13 101 13 [1,8,0,3,10,11,5,7,0,0,4,2] [] Required := by
  refine advance 3 5 ?_ step377439
  decide +kernel

theorem step211553 : Forces 13 101 12 [1,8,0,3,10,11,5,7,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step304123
  decide +kernel

theorem step211554 : Forces 13 101 12 [1,8,0,3,10,0,5,7,11,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step418441 : Forces 13 101 15 [1,8,0,3,10,0,5,7,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418442 : Forces 13 101 15 [1,8,14,3,10,0,5,7,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step446683 : Forces 13 101 17 [1,8,0,3,10,14,5,7,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446684 : Forces 13 101 17 [1,8,16,3,10,14,5,7,0,11,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step446685 : Forces 13 101 17 [1,8,0,3,10,14,5,7,16,11,4,2] [] Required := by
  refine collision 3 6 8 10 27 ?_
  decide +kernel

theorem step438597 : Forces 13 101 16 [1,8,0,3,10,14,5,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step446683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418443 : Forces 13 101 15 [1,8,0,3,10,14,5,7,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step438597
  decide +kernel

theorem step418444 : Forces 13 101 15 [1,8,0,3,10,0,5,7,14,11,4,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step377440 : Forces 13 101 14 [1,8,0,3,10,0,5,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step418441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418442⟩, True.intro⟩, True.intro⟩, step418443⟩, True.intro⟩, True.intro⟩, step418444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304124 : Forces 13 101 13 [1,8,0,3,10,0,5,7,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step377440
  decide +kernel

theorem step211555 : Forces 13 101 12 [1,8,0,3,10,0,5,7,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step304124
  decide +kernel

theorem step135124 : Forces 13 101 11 [1,8,0,3,10,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step211551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211552⟩, True.intro⟩, True.intro⟩, step211553⟩, True.intro⟩, True.intro⟩, step211554⟩, step211555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211556 : Forces 13 101 12 [1,8,0,3,0,10,5,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211557 : Forces 13 101 12 [1,8,11,3,0,10,5,7,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step377441 : Forces 13 101 14 [1,8,0,3,11,10,5,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step377442 : Forces 13 101 14 [1,8,13,3,11,10,5,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step377443 : Forces 13 101 14 [1,8,0,3,11,10,5,7,13,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step446686 : Forces 13 101 17 [1,8,0,3,11,10,5,7,0,13,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446687 : Forces 13 101 17 [1,8,16,3,11,10,5,7,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step446688 : Forces 13 101 17 [1,8,0,3,11,10,5,7,16,13,4,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step438598 : Forces 13 101 16 [1,8,0,3,11,10,5,7,0,13,4,2] [] Required := by
  refine splitGap ?_ step446686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418445 : Forces 13 101 15 [1,8,0,3,11,10,5,7,0,13,4,2] [] Required := by
  refine advance 5 7 ?_ step438598
  decide +kernel

theorem step377444 : Forces 13 101 14 [1,8,0,3,11,10,5,7,0,13,4,2] [] Required := by
  refine advance 3 5 ?_ step418445
  decide +kernel

theorem step304125 : Forces 13 101 13 [1,8,0,3,11,10,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step377441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377443⟩, step377444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211558 : Forces 13 101 12 [1,8,0,3,11,10,5,7,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step304125
  decide +kernel

theorem step377445 : Forces 13 101 14 [1,8,0,3,0,10,5,7,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377446 : Forces 13 101 14 [1,8,13,3,0,10,5,7,11,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step377447 : Forces 13 101 14 [1,8,0,3,13,10,5,7,11,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step377448 : Forces 13 101 14 [1,8,0,3,0,10,5,7,11,13,4,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step304126 : Forces 13 101 13 [1,8,0,3,0,10,5,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step377445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377446⟩, True.intro⟩, step377447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211559 : Forces 13 101 12 [1,8,0,3,0,10,5,7,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step304126
  decide +kernel

theorem step211560 : Forces 13 101 12 [1,8,0,3,0,10,5,7,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135125 : Forces 13 101 11 [1,8,0,3,0,10,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step211556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211557⟩, True.intro⟩, step211558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211559⟩, step211560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211561 : Forces 13 101 12 [1,8,0,3,0,0,5,7,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211562 : Forces 13 101 12 [1,8,11,3,0,0,5,7,10,0,4,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step211563 : Forces 13 101 12 [1,8,0,3,11,0,5,7,10,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step377449 : Forces 13 101 14 [1,8,0,3,0,11,5,7,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377450 : Forces 13 101 14 [1,8,13,3,0,11,5,7,10,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step377451 : Forces 13 101 14 [1,8,0,3,13,11,5,7,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step377452 : Forces 13 101 14 [1,8,0,3,0,11,5,7,10,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step304127 : Forces 13 101 13 [1,8,0,3,0,11,5,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step377449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377450⟩, True.intro⟩, step377451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211564 : Forces 13 101 12 [1,8,0,3,0,11,5,7,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step304127
  decide +kernel

theorem step211565 : Forces 13 101 12 [1,8,0,3,0,0,5,7,10,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135126 : Forces 13 101 11 [1,8,0,3,0,0,5,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step211561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211562⟩, True.intro⟩, step211563⟩, step211564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211566 : Forces 13 101 12 [1,8,0,3,0,0,5,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step211567 : Forces 13 101 12 [1,8,11,3,0,0,5,7,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211568 : Forces 13 101 12 [1,8,0,3,11,0,5,7,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211569 : Forces 13 101 12 [1,8,0,3,0,11,5,7,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step211570 : Forces 13 101 12 [1,8,0,3,0,0,5,7,11,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step135127 : Forces 13 101 11 [1,8,0,3,0,0,5,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step211566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211567⟩, True.intro⟩, step211568⟩, step211569⟩, True.intro⟩, True.intro⟩, step211570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75244 : Forces 13 101 10 [1,8,0,3,0,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step135122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135123⟩, True.intro⟩, step135124⟩, step135125⟩, True.intro⟩, True.intro⟩, step135126⟩, step135127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35341 : Forces 13 101 9 [1,8,0,3,0,0,5,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75244
  decide +kernel

theorem step35342 : Forces 13 101 9 [1,0,8,3,0,0,5,7,0,0,4,2] [] Required := by
  refine priced 10002 [(588,p 0x32c98940c49c9a241481ca3162882),(294,p 0x32a92940949c89a294814a3122082),(589,p 0xca64a5044b14a4122082)] ?_
  decide +kernel

theorem step35343 : Forces 13 101 9 [1,0,0,3,8,0,5,7,0,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940b49c89062883107962882),(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step75245 : Forces 13 101 10 [1,0,0,3,0,8,5,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step211571 : Forces 13 101 12 [1,9,0,3,0,8,5,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211572 : Forces 13 101 12 [1,9,11,3,0,8,5,7,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step211573 : Forces 13 101 12 [1,9,0,3,11,8,5,7,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x32c98940949c4a4c34518828c2),(834,p 0x194c94a020c6)] ?_
  decide +kernel

theorem step418446 : Forces 13 101 15 [1,9,0,3,0,8,5,7,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step418447 : Forces 13 101 15 [1,9,14,3,0,8,5,7,11,0,4,2] [] Required := by
  refine collision 1 3 6 9 23 ?_
  decide +kernel

theorem step418448 : Forces 13 101 15 [1,9,0,3,14,8,5,7,11,0,4,2] [] Required := by
  refine priced 10003 [(370,p 0x19314918a40c51c5a8c44718838c2),(371,p 0x19314918a40c51c528c3c518828c2)] ?_
  decide +kernel

theorem step418449 : Forces 13 101 15 [1,9,0,3,0,8,5,7,11,14,4,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step377453 : Forces 13 101 14 [1,9,0,3,0,8,5,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step418446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418447⟩, True.intro⟩, step418448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304128 : Forces 13 101 13 [1,9,0,3,0,8,5,7,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step377453
  decide +kernel

theorem step211574 : Forces 13 101 12 [1,9,0,3,0,8,5,7,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step304128
  decide +kernel

theorem step418450 : Forces 13 101 15 [1,9,0,3,0,8,5,7,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418451 : Forces 13 101 15 [1,9,14,3,0,8,5,7,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418452 : Forces 13 101 15 [1,9,0,3,14,8,5,7,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step418453 : Forces 13 101 15 [1,9,0,3,0,8,5,7,14,11,4,2] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step377454 : Forces 13 101 14 [1,9,0,3,0,8,5,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step418450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418451⟩, True.intro⟩, step418452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304129 : Forces 13 101 13 [1,9,0,3,0,8,5,7,0,11,4,2] [] Required := by
  refine advance 5 7 ?_ step377454
  decide +kernel

theorem step211575 : Forces 13 101 12 [1,9,0,3,0,8,5,7,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step304129
  decide +kernel

theorem step135128 : Forces 13 101 11 [1,9,0,3,0,8,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step211571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211572⟩, True.intro⟩, step211573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211574⟩, step211575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75246 : Forces 13 101 10 [1,9,0,3,0,8,5,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135128
  decide +kernel

theorem step75247 : Forces 13 101 10 [1,0,9,3,0,8,5,7,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step75248 : Forces 13 101 10 [1,0,0,3,9,8,5,7,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step75249 : Forces 13 101 10 [1,0,0,3,0,8,5,7,9,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75250 : Forces 13 101 10 [1,0,0,3,0,8,5,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step35344 : Forces 13 101 9 [1,0,0,3,0,8,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step75245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75246⟩, step75247⟩, True.intro⟩, step75248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75249⟩, step75250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75251 : Forces 13 101 10 [1,0,0,3,0,0,5,7,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step211576 : Forces 13 101 12 [1,9,0,3,0,0,5,7,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211577 : Forces 13 101 12 [1,9,11,3,0,0,5,7,8,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step211578 : Forces 13 101 12 [1,9,0,3,11,0,5,7,8,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step211579 : Forces 13 101 12 [1,9,0,3,0,11,5,7,8,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314722414834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step211580 : Forces 13 101 12 [1,9,0,3,0,0,5,7,8,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135129 : Forces 13 101 11 [1,9,0,3,0,0,5,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step211576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211577⟩, True.intro⟩, step211578⟩, step211579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75252 : Forces 13 101 10 [1,9,0,3,0,0,5,7,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135129
  decide +kernel

theorem step75253 : Forces 13 101 10 [1,0,9,3,0,0,5,7,8,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step75254 : Forces 13 101 10 [1,0,0,3,9,0,5,7,8,0,4,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step75255 : Forces 13 101 10 [1,0,0,3,0,9,5,7,8,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75256 : Forces 13 101 10 [1,0,0,3,0,0,5,7,8,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step35345 : Forces 13 101 9 [1,0,0,3,0,0,5,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step75251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75252⟩, step75253⟩, True.intro⟩, step75254⟩, step75255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35346 : Forces 13 101 9 [1,0,0,3,0,0,5,7,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step15805 : Forces 13 101 8 [1,0,0,3,0,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step35340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35341⟩, step35342⟩, True.intro⟩, step35343⟩, step35344⟩, True.intro⟩, True.intro⟩, step35345⟩, step35346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35347 : Forces 13 101 9 [1,0,0,3,0,0,5,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step135130 : Forces 13 101 11 [1,8,0,3,0,0,5,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step211581 : Forces 13 101 12 [1,8,10,3,0,0,5,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step211582 : Forces 13 101 12 [1,8,10,3,11,0,5,0,7,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step304130 : Forces 13 101 13 [1,8,10,3,0,11,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step304131 : Forces 13 101 13 [1,8,10,3,12,11,5,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step304132 : Forces 13 101 13 [1,8,10,3,0,11,5,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step304133 : Forces 13 101 13 [1,8,10,3,0,11,5,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step211583 : Forces 13 101 12 [1,8,10,3,0,11,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step304130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304131⟩, True.intro⟩, True.intro⟩, step304132⟩, True.intro⟩, step304133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211584 : Forces 13 101 12 [1,8,10,3,0,0,5,11,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step211585 : Forces 13 101 12 [1,8,10,3,0,0,5,0,7,11,4,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step135131 : Forces 13 101 11 [1,8,10,3,0,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step211581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211582⟩, step211583⟩, True.intro⟩, step211584⟩, True.intro⟩, step211585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211586 : Forces 13 101 12 [1,8,0,3,10,0,5,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211587 : Forces 13 101 12 [1,8,11,3,10,0,5,0,7,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step304134 : Forces 13 101 13 [1,8,0,3,10,11,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304135 : Forces 13 101 13 [1,8,12,3,10,11,5,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step304136 : Forces 13 101 13 [1,8,0,3,10,11,5,12,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step304137 : Forces 13 101 13 [1,8,0,3,10,11,5,0,7,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211588 : Forces 13 101 12 [1,8,0,3,10,11,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step304134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304136⟩, True.intro⟩, step304137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304138 : Forces 13 101 13 [1,8,0,3,10,0,5,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304139 : Forces 13 101 13 [1,8,12,3,10,0,5,11,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step304140 : Forces 13 101 13 [1,8,0,3,10,12,5,11,7,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step304141 : Forces 13 101 13 [1,8,0,3,10,0,5,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step211589 : Forces 13 101 12 [1,8,0,3,10,0,5,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step304138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304139⟩, True.intro⟩, True.intro⟩, step304140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304142 : Forces 13 101 13 [1,8,0,3,10,0,5,0,7,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304143 : Forces 13 101 13 [1,8,12,3,10,0,5,0,7,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304144 : Forces 13 101 13 [1,8,0,3,10,12,5,0,7,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step304145 : Forces 13 101 13 [1,8,0,3,10,0,5,12,7,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step211590 : Forces 13 101 12 [1,8,0,3,10,0,5,0,7,11,4,2] [] Required := by
  refine splitGap ?_ step304142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304143⟩, True.intro⟩, True.intro⟩, step304144⟩, True.intro⟩, step304145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135132 : Forces 13 101 11 [1,8,0,3,10,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step211586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211587⟩, True.intro⟩, True.intro⟩, step211588⟩, True.intro⟩, step211589⟩, True.intro⟩, step211590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211591 : Forces 13 101 12 [1,8,0,3,0,10,5,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step304146 : Forces 13 101 13 [1,8,11,3,0,10,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step304147 : Forces 13 101 13 [1,8,11,3,12,10,5,0,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step304148 : Forces 13 101 13 [1,8,11,3,0,10,5,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step304149 : Forces 13 101 13 [1,8,11,3,0,10,5,0,7,12,4,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step211592 : Forces 13 101 12 [1,8,11,3,0,10,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step304146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304147⟩, True.intro⟩, True.intro⟩, step304148⟩, True.intro⟩, step304149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304150 : Forces 13 101 13 [1,8,0,3,11,10,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304151 : Forces 13 101 13 [1,8,12,3,11,10,5,0,7,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step304152 : Forces 13 101 13 [1,8,0,3,11,10,5,12,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step377455 : Forces 13 101 14 [1,8,0,3,11,10,5,0,7,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step377456 : Forces 13 101 14 [1,8,13,3,11,10,5,0,7,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step377457 : Forces 13 101 14 [1,8,0,3,11,10,5,13,7,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step304153 : Forces 13 101 13 [1,8,0,3,11,10,5,0,7,12,4,2] [] Required := by
  refine splitGap ?_ step377455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211593 : Forces 13 101 12 [1,8,0,3,11,10,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step304150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304152⟩, True.intro⟩, step304153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304154 : Forces 13 101 13 [1,8,0,3,0,10,5,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304155 : Forces 13 101 13 [1,8,12,3,0,10,5,11,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step304156 : Forces 13 101 13 [1,8,0,3,12,10,5,11,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step304157 : Forces 13 101 13 [1,8,0,3,0,10,5,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step211594 : Forces 13 101 12 [1,8,0,3,0,10,5,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step304154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304155⟩, True.intro⟩, step304156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211595 : Forces 13 101 12 [1,8,0,3,0,10,5,0,7,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135133 : Forces 13 101 11 [1,8,0,3,0,10,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step211591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211592⟩, True.intro⟩, step211593⟩, True.intro⟩, True.intro⟩, step211594⟩, True.intro⟩, step211595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211596 : Forces 13 101 12 [1,8,0,3,0,0,5,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211597 : Forces 13 101 12 [1,8,11,3,0,0,5,10,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step304158 : Forces 13 101 13 [1,8,0,3,11,0,5,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304159 : Forces 13 101 13 [1,8,12,3,11,0,5,10,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304160 : Forces 13 101 13 [1,8,0,3,11,12,5,10,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step304161 : Forces 13 101 13 [1,8,0,3,11,0,5,10,7,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step211598 : Forces 13 101 12 [1,8,0,3,11,0,5,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step304158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304159⟩, True.intro⟩, True.intro⟩, step304160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304162 : Forces 13 101 13 [1,8,0,3,0,11,5,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304163 : Forces 13 101 13 [1,8,12,3,0,11,5,10,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304164 : Forces 13 101 13 [1,8,0,3,12,11,5,10,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step304165 : Forces 13 101 13 [1,8,0,3,0,11,5,10,7,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211599 : Forces 13 101 12 [1,8,0,3,0,11,5,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step304162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304163⟩, True.intro⟩, step304164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211600 : Forces 13 101 12 [1,8,0,3,0,0,5,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135134 : Forces 13 101 11 [1,8,0,3,0,0,5,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step211596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211597⟩, True.intro⟩, step211598⟩, step211599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211601 : Forces 13 101 12 [1,8,0,3,0,0,5,0,7,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step211602 : Forces 13 101 12 [1,8,11,3,0,0,5,0,7,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211603 : Forces 13 101 12 [1,8,0,3,11,0,5,0,7,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211604 : Forces 13 101 12 [1,8,0,3,0,11,5,0,7,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step211605 : Forces 13 101 12 [1,8,0,3,0,0,5,11,7,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step135135 : Forces 13 101 11 [1,8,0,3,0,0,5,0,7,10,4,2] [] Required := by
  refine splitGap ?_ step211601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211602⟩, True.intro⟩, step211603⟩, step211604⟩, True.intro⟩, step211605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75257 : Forces 13 101 10 [1,8,0,3,0,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step135130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135131⟩, True.intro⟩, step135132⟩, step135133⟩, True.intro⟩, step135134⟩, True.intro⟩, step135135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35348 : Forces 13 101 9 [1,8,0,3,0,0,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75257
  decide +kernel

theorem step75258 : Forces 13 101 10 [1,0,8,3,0,0,5,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step75259 : Forces 13 101 10 [1,9,8,3,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913462902946)] ?_
  decide +kernel

theorem step75260 : Forces 13 101 10 [1,0,8,3,9,0,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step75261 : Forces 13 101 10 [1,0,8,3,0,9,5,0,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e394814a3122082)] ?_
  decide +kernel

theorem step75262 : Forces 13 101 10 [1,0,8,3,0,0,5,9,7,0,4,2] [] Required := by
  refine priced 10002 [(357,p 0x19314918a40c51c9a241481ca3162882),(357,p 0x64c52499e314814a3122082),(119,p 0x64c52489a294814a3122082),(596,p 0x64a52489a294814a3122082),(119,p 0x64a524896294814a3122082)] ?_
  decide +kernel

theorem step75263 : Forces 13 101 10 [1,0,8,3,0,0,5,0,7,9,4,2] [] Required := by
  refine priced 10002 [(357,p 0x64c41c99e394814a3122082),(357,p 0x4c941c89e394814a3122082),(357,p 0x4c941c79e314814a3122082),(358,p 0x264a0e3cf18a4122082),(357,p 0x26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step35349 : Forces 13 101 9 [1,0,8,3,0,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step75258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75259⟩, True.intro⟩, True.intro⟩, step75260⟩, step75261⟩, True.intro⟩, step75262⟩, True.intro⟩, step75263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75264 : Forces 13 101 10 [1,0,0,3,8,0,5,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step304166 : Forces 13 101 13 [1,9,0,3,8,0,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304167 : Forces 13 101 13 [1,9,12,3,8,0,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step304168 : Forces 13 101 13 [1,9,0,3,8,12,5,0,7,0,4,2] [] Required := by
  refine priced 41 [(1,p 0xc98a49931071483094144a083c618830c2),(4,p 0x32629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step304169 : Forces 13 101 13 [1,9,0,3,8,0,5,12,7,0,4,2] [] Required := by
  refine priced 5001 [(59,p 0xc98a48c520628e4c931449883c618830c2),(237,p 0xc98a48c520628e4c8314418834518828c2),(207,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step304170 : Forces 13 101 13 [1,9,0,3,8,0,5,0,7,12,4,2] [] Required := by
  refine priced 9999 [(235,p 0x32620e4c8314418834518828c2),(118,p 0x32520e44731439882c518828c2),(941,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step211606 : Forces 13 101 12 [1,9,0,3,8,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step304166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304167⟩, True.intro⟩, True.intro⟩, step304168⟩, True.intro⟩, step304169⟩, True.intro⟩, step304170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135136 : Forces 13 101 11 [1,9,0,3,8,0,5,0,7,0,4,2] [] Required := by
  refine advance 3 5 ?_ step211606
  decide +kernel

theorem step75265 : Forces 13 101 10 [1,9,0,3,8,0,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135136
  decide +kernel

theorem step75266 : Forces 13 101 10 [1,0,9,3,8,0,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step75267 : Forces 13 101 10 [1,0,0,3,8,9,5,0,7,0,4,2] [] Required := by
  refine priced 9998 [(270,p 0x19314932620e290612828941079e3882),(946,p 0x64c52499283884184922082),(135,p 0x64c524992838841848a1082),(406,p 0xa1082)] ?_
  decide +kernel

theorem step75268 : Forces 13 101 10 [1,0,0,3,8,0,5,9,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step75269 : Forces 13 101 10 [1,0,0,3,8,0,5,0,7,9,4,2] [] Required := by
  refine priced 10002 [(460,p 0x64c41c99062883107962882),(689,p 0x54941c78e62873105922082),(58,p 0x44841c78e628731048a1082),(1034,p 0xa1082)] ?_
  decide +kernel

theorem step35350 : Forces 13 101 9 [1,0,0,3,8,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step75264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75265⟩, step75266⟩, True.intro⟩, True.intro⟩, step75267⟩, True.intro⟩, step75268⟩, True.intro⟩, step75269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35351 : Forces 13 101 9 [1,0,0,3,0,8,5,0,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step75270 : Forces 13 101 10 [1,0,0,3,0,0,5,8,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step211607 : Forces 13 101 12 [1,9,0,3,0,0,5,8,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211608 : Forces 13 101 12 [1,9,11,3,0,0,5,8,7,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step211609 : Forces 13 101 12 [1,9,0,3,11,0,5,8,7,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step304171 : Forces 13 101 13 [1,9,0,3,0,11,5,8,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304172 : Forces 13 101 13 [1,9,12,3,0,11,5,8,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304173 : Forces 13 101 13 [1,9,0,3,12,11,5,8,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304174 : Forces 13 101 13 [1,9,0,3,0,11,5,8,7,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211610 : Forces 13 101 12 [1,9,0,3,0,11,5,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step304171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304172⟩, True.intro⟩, step304173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211611 : Forces 13 101 12 [1,9,0,3,0,0,5,8,7,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135137 : Forces 13 101 11 [1,9,0,3,0,0,5,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step211607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211608⟩, True.intro⟩, step211609⟩, step211610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75271 : Forces 13 101 10 [1,9,0,3,0,0,5,8,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135137
  decide +kernel

theorem step75272 : Forces 13 101 10 [1,0,9,3,0,0,5,8,7,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x19314918a40c51c9a241481ca3162882),(555,p 0x64a52489a294814a3122082),(278,p 0x32529244b14a4122082),(278,p 0x18c60a1082)] ?_
  decide +kernel

theorem step75273 : Forces 13 101 10 [1,0,0,3,9,0,5,8,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step75274 : Forces 13 101 10 [1,0,0,3,0,9,5,8,7,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75275 : Forces 13 101 10 [1,0,0,3,0,0,5,8,7,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step35352 : Forces 13 101 9 [1,0,0,3,0,0,5,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step75270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75271⟩, step75272⟩, True.intro⟩, step75273⟩, step75274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35353 : Forces 13 101 9 [1,0,0,3,0,0,5,0,7,8,4,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step15806 : Forces 13 101 8 [1,0,0,3,0,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step35347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35348⟩, step35349⟩, True.intro⟩, step35350⟩, step35351⟩, True.intro⟩, step35352⟩, True.intro⟩, step35353⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
